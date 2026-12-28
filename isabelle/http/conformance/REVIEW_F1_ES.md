# F1 review: fidelity of the Elasticsearch pipeline models

Scope: `Impl/Elasticsearch_Http_Pipeline_Handlers.thy`, `Impl/Elasticsearch_Http_Connection_Machine.thy`, `Requirements/Connection_Trace.thy`.
Reviewer method: read the notes (PLAN, IMPLEMENTATION_NOTES_ES, ASSUMED_FIXES, CONTRACTS), read the theories, ran a script that compares every
`[path:L-L]` + `@{verbatim}` quote with the source lines, read the Java/Netty code each definition models, checked RFC quotes against `files/rfc/*.txt`.
No `.thy` file was edited. This is a read-through review, not a proof; branch-by-branch comparison was done by reading, not by mechanical means.

## 0. Source pin

`~/src/elasticsearch-main` HEAD is `2d53cc055c65`, **not** the pinned `3087140d6f7a` (the pin is an ancestor, 10 commits behind).
`git diff --stat 3087140d6f7a HEAD` over `modules/transport-netty4`, `server/.../http`, `server/.../rest` is empty, so every reviewed file is byte-identical. (Severity: info.
Suggest recording this in the notes or checking out the pin.) Netty quotes were checked against `~/src/netty` (4.1.142.Final).

## 1. Verbatim quote check (mechanical)

27 of 27 file:line quotes in Pipeline_Handlers match the source exactly (incl. line ranges). Not mechanically checked: `HU/../HttpVersion.java` (script skipped the `..` path)
and the unquoted Netty references in the Connection_Machine (checked by eye: `HttpResponseEncoder.encodeInitialLine`, `HttpResponseStatus.encode`, `HttpHeadersEncoder`,
`AbstractNioByteChannel.closeOnRead` at **L100-112 (close at L106)**).

| Finding | Severity |
|---|---|
| Machine comment cites `AbstractNioByteChannel.java:105-107` for close-on-EOF; the actual lines are 100-112 (`close(voidPromise())` is L106). | low (stale line number) |
| IMPLEMENTATION_NOTES_ES quotes `channelRead` as L110-155 and `doWriteFullResponse` as 229-236; the theory quotes (L120-160, L246-253) are right. Notes are stale. | low |
| IMPLEMENTATION_NOTES_ES L210 says the 400-after-decoder-failure connection "is dead" and that the only closers are the client, timeouts, etc.; the same file two bullets earlier (and the model) says the synthetic HTTP/1.0 request makes `shouldCloseConnection` true, i.e. ES closes. The notes contradict themselves; the model follows the code (closes) and is correct. | low (doc) |

## 2. Table of definitions

Verdicts: F = faithful, AD = approximation-documented, DISC = DISCREPANCY, UA = undocumented-approximation.

| Definition (thy) | Java location | Verdict | Details / severity | Suggested fix |
|---|---|---|---|---|
| `es_content_size_handle_request` / `_handle_content` / `_channel_read` / `_reject` (as shipped) | `N4/Netty4HttpContentSizeHandler.java:58-150` | F | Control flow, ignore flags, Expect check before oversize check, `headers().get` (first value), `Expect` removal, 413/417 constants all match. | none |
| AF-13/AF-15 variants (`..._assumed_fix_...`) | same | AD (tagged) | 100 only when chunked or `content_length>0` is a model choice (WebSocket length 8 counted as body); documented in AF-15. Duplicate 413 visible only at handler level (AF-13, documented). | none |
| `es_http_util_get_content_length` | `HttpUtil.java:229-244, 345-351` | F | A `netty_long_parse_long` failure becomes `Es_exception_caught` (close, no response), which equals the exception propagating to `exceptionCaught`. | none |
| `es_empty_chunk_channel_read` | `N4/Netty4EmptyChunkHandler.java:21-49` | F | Switch order; decoder-synthetic Full request treated as request; empty last chunk (even failed) removes chunked. | none |
| `es_pipelining_channel_read` / `read_request` / `read_content` | `N4/Netty4HttpPipeliningHandler.java:120-176` | F with 1 edge | Failed request → `Netty4HttpRequest(readSequence++, …, exception)` with no stream; success creates stream; `LastHttpContent` clears it. Edge: `read_content` with no stream returns `(state, [])`; Java NPEs → `exceptionCaught` → close (assertions off). Unreachable given decoder output (content always follows a request), so low. | tag it as UA-low or add a note in the header text |
| `es_pipelining_write` / `do_write_queued` / `enqueue_response` | `…PipeliningHandler.java:178-214` | F with 1 edge | Model drops a response with sequence < write sequence; Java asserts (and, with assertions off, keeps it in the queue forever). Not reachable once AF-02 guards `sequence < write_sequence`. low. | note in header |
| Batch-close ordering (model writes every response released in one `write`, then closes) | `…PipeliningHandler.java:193-206`, Netty flush loop | UA | In Netty a `CLOSE` listener on an earlier promise runs inline during the flush loop and can fail later already-queued writes of the same batch. The first response (the 400) is unaffected by this, but the "all earlier pipelined responses delivered" claim in the notes is approximate. low for C1, medium for any future pipelining-order requirement. | document as approximation |
| `es_netty4_http_request_protocol_version`, `es_netty_http_version_equals` | `N4/Netty4HttpRequest.java:140-149`, `HttpVersion.equals` | F | Throws for anything but 1.0/1.1 → `None`. | none |
| `es_http_utils_should_close_connection_as_shipped` | `H/HttpUtils.java:29-39`, `H/HttpPreRequest.java:60-66` | F | Synthetic HTTP/1.0 `/bad-request` request has no keep-alive header so it closes (`equalsIgnoreCase(null)` false). `header()` is the first value of `getAll(name)` (case-insensitive). | none |
| `..._assumed_fix_af_12` | same | AD (tagged) | Uses `netty_headers_contains_value` (comma-split, case-insensitive) — definition at `Netty_Decoder_Utilities.thy:1362` checked to match `HttpUtil.containsValue` semantics. | none |
| `es_default_rest_channel_send_response` | `H/DefaultRestChannel.java:95-103, 154, 190-202` | AD | Rendering is status line + optional `connection: close` only (documented). Close decided before write and attached to the write future; finally-close on failure included. AF-11 fix limited to REST responses (documented). | none |
| `es_rest_controller_dispatch_bad_request` | `R/RestController.java:442-470` | AD | 500 `IOException` fallback omitted (documented); the 400 body is not modelled. | none |
| `es_dispatch_request` | `H/AbstractHttpServerTransport.java:521-542` | AD | Always 400. AF-05 (414/501) and AF-17 are **not** represented by a switch, so ES always answers 400 even for rows prescribing 414/501; documented in ASSUMED_FIXES, but C1 for such rows needs a hypothesis. | consider a status-switch if those rows are to be covered |
| `es_handle_incoming_request` / `es_rest_response_ready` | `H/AbstractHttpServerTransport.java:546-623` | F | Trace-only parts (tracker, channel stats) omitted without effect on bytes. | none |
| `es_reject_inflight_request_assumed_fix_af_02` | none (assumed fix) | AD (tagged AF-02) | Re-dispatches 400 under the in-flight request's sequence, drops any held REST response, only closes if already written. Consistent with CONTRACTS (`es_c1_row_exceptions` for body-phase failures). | none |
| AF-14 `es_pp_close_decided` | none (assumed fix) | AD (tagged) | "Discard all later inbound after close decision" is an interpretation of Netty `close()`; stated. | none |
| `es_pipeline_step`, `es_run_*_effects` | `Netty4HttpServerTransport.java:451-505` pipeline order (encoder, ContentSizeHandler, [decompress], EmptyChunk, FlowControl, Pipelining) | AD | Order verified. Netty4HttpFlowControlHandler omitted (documented); it only alters read demand. | none |
| `es_render_response`, reason table | `HttpResponseEncoder`/`HttpResponseStatus.encode` (Netty) | AD | Status line echoes the request's own version text (checked). Reason phrases come from a table; unknown codes use the Netty default phrase format `"<class> (<code>)"` — ensure table covers it. | none |
| `es_machine_step*` | pipeline / Netty read loop | AD | FIN: `allowHalfClosure` is not set anywhere in ES sources (grep over transport-netty4/server/libs), so `closeOnRead` → `close()` (L106) holds. Objects from `decodeLast` after close are dropped: consistent with Netty (channel inactive). | none |
| TCP-level delivery of the 400 (RST on close with unread input) | n/a | UA | IMPLEMENTATION_NOTES open Q6 flags it, but the theories do not carry the caveat. Under real TCP the 400 can be destroyed. **Medium** for the real-world C1 claim; none for the byte model. | add a caveat in `Connection_Trace.thy` / `Elasticsearch_Http_Conformance_C1.thy` intro |
| Overflow of `currentContentLength`, assertions, timing, `ctx.read()`, chunked responses | various | AD | listed in the thy header. | none |

## 3. Connection_Trace (C1/C2/C3) versus PLAN §1

* RFC citation: RFC 9112 §2.2 paragraph **9** (counted from the section heading in `rfc9112.txt`: ¶9 is "When a server listening only for HTTP request messages … SHOULD respond with a 400 (Bad Request) response and close the connection"). **Correct**, and the quote is verbatim. It is a SHOULD (PLAN §1 C1 says "and closes" without the SHOULD; REQUIREMENTS.md A-12 correctly notes this, and non-grammar rows use `Close_extension`).
* `complete_trace`, `client_input_delivered`, `first_response_has_status` (status read from status-line positions 9-11), `server_closed_connection`: sound. Vacuity if the server closes before all input is delivered is acknowledged in the text.
* **First-response concern (checked, no defect):** `stream_malformed` = not well-formed (no complete request prefix) and not incomplete, so a malformed stream never begins with a valid request; the first response on the connection is therefore the response to the malformed request. A stream "valid request + garbage" is `stream_well_formed` and falls outside C1 (scope gap, not a bug: pipelined malformed later requests are not covered by C1).
* **Weaker than PLAN (documented, medium):** PLAN says C1 = prescribed 4xx **and** closes. The predicate demands the close only if `close_obligation closing_origins …` (some violated row with `rq_close ∈ closing_origins`). With `closing_origins = {Close_RFC}` only rows citing the RFC's close text (§2.2-10, §6.1, §6.3) oblige a close; with `{Close_RFC, Close_extension}` (the `closing_default`) nearly all rows do. `Close_none` rows have no obligation. The headline theorem must be stated with `closing_default`, else the claim silently shrinks. Also `prescribed_statuses` is existential over violated rows (any prescribed status accepted).
* C2 (`well_formed_input_not_rejected_by_syntax`, with `rest_layer_contract`) and C3 (`incomplete_input_not_answered`, `sent_bytes = []`) match PLAN. C3 with a read timeout (`http.read_timeout`, off by default) is out of scope by the no-timing approximation.

## 4. As-shipped versus assumed-fixes variants

Reviewed all `*_as_shipped` / `*_assumed_fix_af_NN` pairs: each fixed variant differs from the shipped one only in the tagged AF behaviour
(AF-02, 12, 13, 14, 15, plus AF-01 discard-after-close and AF-11 in rendering). I found no untagged fixes. The only places where the *shipped* model deviates from Java are the
documented/UA edges above (no-stream `read_content`, held-forever stale sequence, batch-close ordering).

## 5. Ranked discrepancies for the C1 end-to-end claim (400 + close)

No DISCREPANCY (model ≠ Java) was found in the 400-and-close path. Ranked residual risks:

1. (medium) TCP-level RST can destroy the 400 after `close()` with unread input; not modelled and not caveated in the theories.
2. (medium) The close half of C1 is conditional on `closing_origins`; ensure the end-to-end theorem uses `closing_default`, otherwise it is weaker than PLAN §1.
3. (medium) `es_dispatch_request` always yields 400; rows prescribing 414/501 (AF-05, AF-17) are covered only by hypothesis.
4. (low) Batch-close ordering: later responses in the same flush batch can be failed by Netty after the close listener fires; the model writes them all.
5. (low) Unreachable-edge behaviours (no-stream `read_content`, stale write sequence) should be tagged in the header text.
6. (low, docs) Stale line numbers (`AbstractNioByteChannel` L105-107 → L100-112; notes' 110-155 / 229-236) and the contradictory "connection is dead" bullet in IMPLEMENTATION_NOTES_ES; Java checkout differs from the pin (identical for the relevant directories).

## 6. Counts

Table rows: 19 → faithful 5 (+3 faithful-with-low-edge), approximation-documented 9, undocumented-approximation 2 (batch-close ordering, TCP RST), DISCREPANCY 0.
Quote check: 27/27 exact.
