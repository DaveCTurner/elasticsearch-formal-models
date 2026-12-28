# Assumed fixes: suspected non-conformances of Elasticsearch's HTTP stack

Plan step A5. Status of every entry: **SUSPECTED** (read from source, never executed). Per the plan, the implementation model encodes the
*fixed* behaviour; each entry says what the model will assume. Entries are marked in the theories so the as-shipped variant can be recovered.
Merged from `IMPLEMENTATION_NOTES_DECODER.md` ("Observations", 28 items) and `IMPLEMENTATION_NOTES_ES.md` (S1-S9, headline answers, open questions).

Conventions:
- Pinned: Netty tag `4.1.142.Final` (`~/src/netty`, `codec-http/src/main/java/io/netty/handler/codec/http/`), Elasticsearch `3087140d6f7a` (`~/src/elasticsearch-main`).
  Abbreviations: **HOD** `HttpObjectDecoder.java`, **HU** `HttpUtil.java`, **N4** `modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/`,
  **H** `server/src/main/java/org/elasticsearch/http/`, **R** `server/src/main/java/org/elasticsearch/rest/`.
- Every cited line was re-read for this file; where the notes' line numbers were off, the corrected ones are used
  (e.g. `Netty4HttpPipeliningHandler.channelRead` is L120-160 and the content branch is L145-150).
- Requirement ids exist in `REQUIREMENTS.md` (checked mechanically). RFC quotes are verbatim from the pinned texts (checked mechanically).
- Severity: **C1** = breaks "malformed implies 4xx and close", **C2** = rejects a well-formed request at the syntax layer, **C3** = premature answer,
  **other** = outside C1-C3 (response ordering, status choice for well-formed requests, connection management).
- Profile P0 (see ES notes section 2.2): plain text, default settings, no security validator, no read timeout.

## Summary

| Id | Title | Rows | Severity |
|---|---|---|---|
| AF-01 | No close after a 400 for a header-phase decoder failure on HTTP/1.1 (zombie connection) | R9112-2.2-10, R9112-6.3-04/05/06, R9112-6.1-13 | **C1** |
| AF-02 | Invalid chunk framing (size, terminator, trailer) is swallowed: no 400, no close | R9112-2.2-10, R9112-7.1-02, R9112-6.3-06 | **C1** |
| AF-03 | Request-target syntax is not validated by the decoder | R9112-3.2-01, R9112-NK-05, R3986-2.1-01 | **C1** |
| AF-04 | Missing, duplicate or invalid `Host` is never rejected | R9112-3.2-06, R9112-NK-11 | **C1** |
| AF-05 | Over-long request line gets 400, not 414 (and 501 for long method) | R9112-3-03, R9112-3-02, R9110-5.4-02 | **C1** (status) |
| AF-06 | HTTP-version leniencies: case-insensitive, any digits, version echoed, 1.x+TE | R9112-NK-02, R9110-6.2-06/07, R9112-6.1-14 | C1 / C2 / other |
| AF-07 | Legacy WebSocket (Hixie-76) 8-byte body when no `Content-Length` | R9112-NK-09, R9112-NK-08 | **C1, C2, C3** (framing) |
| AF-08 | Chunk-extension checker: rejects valid obs-text, accepts invalid names | R9112-7.1.1-01, R9112-7.1-02, R9112-2.2-10 | **C2** and C1 |
| AF-09 | Trailer fields named `Content-Length`/`Transfer-Encoding`/`Trailer` are dropped unvalidated | R9112-7.1.2-01, R9112-2.2-10 | C1 (minor) |
| AF-10 | REST-layer syntax errors do not close; bad percent-escape in a path gives 405 | R3986-2.1-01, R9112-3.2-01, R9112-2.2-10 | C1 |
| AF-11 | 400 (and other ES-initiated closes) carry no `Connection: close` | R9112-9.6-01, R9110-10.1.1-07 | other (SHOULD) |
| AF-12 | `Connection` is matched by whole-value equality on the first header line only | R9112-9.6-03, R9112-9.6-05 | other (and weakens AF-01) |
| AF-13 | Repeated 413 writes for an oversize chunked or lying body | R9112-9.3.2-02, R9112-9.6-06 | other (response trace) |
| AF-14 | 413/417/100 bypass pipelining order; the close can drop earlier responses | R9112-9.3.2-02 | other (response order) |
| AF-15 | `100 Continue` for HTTP/1.0 and for requests without body; `Expect` not ignored for 1.0 | R9110-10.1.1-05, R9110-10.1.1-08 | other |
| AF-16 | Transfer coding not understood before final `chunked` is accepted (no 501) | R9112-6.1-09, R9112-6.3-04 | other (SHOULD) |
| AF-17 | Unknown method gives 405 instead of 501 | R9110-9.1-02, R9112-NK-04 | other (SHOULD) |
| AF-18 | Size limits make the verdict depend on how the bytes are segmented (netty/netty#19194 fixes the CR-at-limit part; the skipLineChars part is moot under AF-20) | R9112-2.2-10, R9112-3-03, R9110-17.5-01 | **C1** (over-limit inputs) |
| AF-19 | Control characters in obs-fold continuation lines are silently dropped | R9110-5.5-04, R9112-5.2-02 | **C1** |
| AF-20 | Leading CR/LF before the request line is skipped (strict policy) | R9112-2.2-07, R9112-2.2-10 | strict-parser (C1 against `no_leniency`) |
| AF-21 | Request line is not exactly `method SP target SP version`: bare CR, runs of white space, leading white space accepted (strict policy) | R9112-2.2-04, R9112-2.2-10 | strict-parser (C1 against `no_leniency`) |
| AF-22 | obs-fold accepted and replaced by SP in headers and trailers (strict policy) | R9112-5.2-02, R9110-5.5-04 | strict-parser (C1 against `no_leniency`) |
| AF-24 | Transfer-Encoding is split at every comma, ignoring quoted strings: `x;p="a,chunked` is accepted as chunked | R9112-6.3-04 | **C1** (smuggling-relevant) |

23 entries (AF-01 to AF-22 and AF-24; AF-23 is reserved), all SUSPECTED. Touching C1: AF-01 to AF-10, AF-18 and AF-19 (12); strict-parser deviations (C1 against `no_leniency`): AF-20 to AF-22 (3); C2: AF-06, AF-07, AF-08 (3); C3: AF-07 (1);
other only (response trace, status choice, connection management): AF-11 to AF-17 (7).

**Policy (PLAN.md section 2): the target is a strict parser, with no leniency.** A leniency that the RFC allows (a MAY, or one of "reject or replace") is still a deviation from the target, because a lenient and a strict
recipient read different requests. Such leniencies are therefore entered as assumed fixes (AF-20 to AF-22, and AF-19) with a decoder variant flag each; the former "deliberate leniency" rows are cross-referenced in the last section.

---

## AF-01 No close after a 400 for a header-phase decoder failure on HTTP/1.1 (zombie connection)

- **Status:** SUSPECTED. Merges decoder obs. 26, ES S2, headline answer 2, open questions 1 and 8.
- **Rows:** R9112-2.2-10, R9112-6.3-06, R9112-6.3-04, R9112-6.3-05, R9112-6.1-13, R9112-6.1-14.
- **RFC:**
  - RFC 9112 §6.3: > If the unrecoverable error is in a request message, the server MUST respond with a 400 (Bad Request) status code and then close the connection.
  - RFC 9112 §6.1: > Regardless, the server MUST close the connection after responding to such a request to avoid the potential attacks.
  - RFC 9112 §2.2: > the server SHOULD respond with a 400 (Bad Request) response and close the connection.
- **Implementation:**
  - Netty never closes. A failure after the request line parsed makes `invalidMessage(message, ...)` return the *partial real* request (`HOD:441-444`, `HOD:739-754`);
    the decoder then discards all later input (`HOD:553-555`, "Keep discarding until disconnection").
  - ES turns that into a 400 (`N4/Netty4HttpPipeliningHandler.java:127-136` builds the `Netty4HttpRequest` with the cause; `R/RestController.java:459` sends `BAD_REQUEST`).
  - ES closes only if `HttpUtils.shouldCloseConnection(request)` (`H/DefaultRestChannel.java:101-102`; `H/HttpUtils.java:30-38`): `Connection` equals `close`, or HTTP/1.0 without `keep-alive`, or the version does not parse.
  - So a failure *before* the request line completes closes (synthetic `HTTP/1.0 GET /bad-request`, `HttpRequestDecoder.java:377-381`), but a failure in the headers or post-header checks
    (bad header name/value, whitespace before colon, obs-text rules, `TooLongHttpHeaderException`, duplicate/invalid `Content-Length`, `Transfer-Encoding` without final `chunked`,
    `Content-Length` plus `Transfer-Encoding` `HOD:884-888`/`989-993`, `Transfer-Encoding` in HTTP/1.0 `HOD:858-863`) on an HTTP/1.1 request with no `Connection: close` parsed before the failure sends `HTTP/1.1 400` and keeps the TCP connection open.
  - The connection is then dead: nothing further is ever parsed or answered, until the peer closes (`http.read_timeout` is 0 under P0).
- **Assumed fix (model):** every decoder failure (including those raised after the request line) yields exactly one 400 response at that request's sequence position, followed by closing the connection,
  independent of version and of any `Connection` header. The decoder-failure path ignores `shouldCloseConnection`.
- **Severity:** **C1** (directly), and R9112-6.1-13 / R9112-6.1-14 (explicit "MUST close").

## AF-02 Invalid chunk framing is swallowed: no 400, no close

- **Status:** SUSPECTED. Merges decoder obs. 23-25 (error side), ES S3, headline answer 2, open question 9.
- **Rows:** R9112-2.2-10, R9112-7.1-02, R9112-6.3-06.
- **RFC:**
  - RFC 9112 §7.1: > chunk          = chunk-size [ chunk-ext ] CRLF chunk-data CRLF
  - RFC 9112 §2.2: > the server SHOULD respond with a 400 (Bad Request) response and close the connection.
- **Implementation:**
  - Failures in `READ_CHUNK_SIZE` (`HOD:503-505`: bad size, bad extension, bare LF, over-long line), `READ_CHUNK_DELIMITER` (`HOD:536`, anything but exact CRLF after chunk data) and `READ_CHUNK_FOOTER` (`HOD:549-551`, bad trailer)
    call `invalidChunk` (`HOD:766-778`): state `BAD_MESSAGE`, input discarded, and a `DefaultLastHttpContent(EMPTY_BUFFER)` carrying `DecoderResult.failure`.
  - `N4/Netty4HttpPipeliningHandler.channelRead` handles non-request objects at `L145-149` by passing them to `currentRequestStream.handleNettyContent` and never looks at `decoderResult()` (the only `decoderResult` checks in
    the Netty4 module are on `HttpRequest`: `N4/Netty4HttpContentSizeHandler.java:101`, `N4/Netty4EmptyChunkHandler.java:27`, `N4/Netty4HttpPipeliningHandler.java:127`, and the validator plugin handler).
  - The failed chunk therefore terminates the body as an ordinary last chunk: the request is dispatched with a silently truncated body and gets whatever the REST handler answers; the connection then becomes a zombie as in AF-01.
- **Assumed fix (model):** a failed `HttpContent` is treated as a failed request: the request's response slot is the 400 (any REST response for that request is discarded), then the connection is closed.
  If that request's response has already been written the model only closes.
  Proved at pipeline level in `Impl/Elasticsearch_Http_Body_Phase_Rejection` (`es_pipelining_receive_failed_content_writes_400_and_closes`, `es_pipelining_failed_content_closes_after_response`). Trace level: provisional T2 only (`es_body_defect_closed`), awaiting the user's review, because of K-EARLY.
- **Severity:** **C1** (malformed chunked body is answered with a normal status and the connection stays open).

## AF-03 Request-target syntax is not validated by the decoder

- **Status:** SUSPECTED. Decoder obs. 8 (and 3, 5 for separators).
- **Rows:** R9112-3.2-01, R9112-NK-05, R3986-2.1-01, R9112-2.2-10 (and R9112-3.2.2-06, which must stay satisfied).
- **RFC:**
  - RFC 9112 §3.2: > request-target = origin-form / absolute-form / authority-form / asterisk-form
  - RFC 9112 §3.2: > Recipients of an invalid request-line SHOULD respond with either a 400 (Bad Request) error or a 301 (Moved Permanently) redirect with the request-target properly encoded.
- **Implementation:** `HttpRequestDecoder.createMessage` (`HttpRequestDecoder.java:217-223`) builds a `DefaultHttpRequest` whose constructor (`DefaultHttpRequest.java:90-98`) calls `HttpUtil.validateRequestLineTokens`;
  for the URI this is `isEncodingSafeStartLineToken` (`HU:105-117`), rejecting only chars `<= 0x20` and `0x7F`.
  `"`, `<`, `>`, `\`, `^`, `` ` ``, `{`, `|`, `}`, `#`, bytes `>= 0x80`, a lone `%` or `%zz`, an empty target and any mixture of the four forms are accepted.
  ES then parses the target leniently (`N4/Netty4HttpRequest.java:74` lazy `QueryStringDecoder`; REST layer, see AF-10).
- **Assumed fix (model):** the decoder model checks the request-target against the ABNF `request-target` (RFC 9112 §3.2 with RFC 3986 `pct-encoded`, `absolute-URI`, `authority`, `"*"`, `origin-form`), and a non-matching target
  is a decoder failure (400 + close as in AF-01). Absolute-form stays accepted.
- **How encoded:** switch `netty_fix_request_target` of `netty_decoder_variant`; `netty_request_decoder_create_message` runs `netty_create_message` and then, under the switch, `netty_check_request_target_assumed_fix_af_03`, which requires the octets of the target to match `request_target`; a mismatch is an `Illegal_argument_exception`.
  As shipped, `/a|b` is accepted; with the fix it is a decoder failure (examples in `Netty_Http_Object_Decoder.thy`). C1 theorem for the request-target row: `es_c1_trace_of_bad_request_target_row_for_all_segmentations`, which assumes the switch.
- **Severity:** **C1**.

## AF-04 Missing, duplicate or invalid `Host` is never rejected

- **Status:** SUSPECTED (negative evidence: a search found no check). Decoder obs. 15.
- **Rows:** R9112-3.2-06, R9112-NK-11 (R9110-7.4-01 concerns scheme-specific checks, not modelled).
- **RFC:** RFC 9112 §3.2: > A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host header field with an invalid field value.
- **Implementation:** the only `Host` occurrences in the decoder are header-name interning (`HttpRequestDecoder.java:229-230`); no check in `HttpObjectDecoder`. In ES, a search of `modules/transport-netty4/src/main`, `server/src/main/java/org/elasticsearch/http`
  and `.../rest` finds `Host` only as `CorsHandler.HOST` (`H/CorsHandler.java:73`), which is not a validity check. Requests like `GET / HTTP/1.1` with no `Host` are therefore handed to the REST layer.
- **Assumed fix (model):** after a successful header parse, an HTTP/1.1 request with zero or more than one `Host` field line, or a `Host` value not matching `uri-host [ ":" port ]` (empty allowed only as the RFC permits), is a failure: 400 + close.
- **Severity:** **C1** if R9112-3.2-06 is in the selection (it is a MUST, so default-on).

## AF-05 Over-long request line gets 400, not 414 (long method: 400, not 501)

- **Status:** SUSPECTED. Decoder obs. 8 (length part), obs. 16, 22; ES section 1.5 catalogue.
- **Rows:** R9112-3-03, R9112-3-02, R9110-5.4-02 (the last allows any "appropriate 4xx", so 400 is acceptable there).
- **RFC:** RFC 9112 §3 (a server that receives a request-target): > longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code
- **Implementation:** the request line is limited as a whole to `http.max_initial_line_length` = 4096 (`HOD:1357-1360`, `1403-1407`: `TooLongHttpLineException`); the failure happens in `READ_INITIAL` so the message is the synthetic
  `HTTP/1.0 GET /bad-request` (`HttpRequestDecoder.java:377-381`) and `R/RestController.java:459` answers `BAD_REQUEST` for every cause. No path produces 414 or 501. (The close is performed, by the HTTP/1.0 rule.)
- **Assumed fix (model):** exceeding the request-line limit while reading a request line is answered 414 (the target is the only element that can exceed it in practice; method-too-long 501 is not modelled),
  then close. Header-section overflow stays 400 (`R9110-5.4-02`).
- **Model representation:** AF-05 is *not* represented by any switch, in `netty_decoder_variant` or in `es_pipeline_variant`. The decoder model only records the failure kind: an over-long request line is a failed message whose decoder result is `Netty_decoder_failure Too_long_http_line_exception` (`Netty_Decoder_Utilities.thy`, datatype `netty_exception`; checked in `Netty_Http_Object_Decoder.thy` by the `testTooLargeInitialLine` example), an over-long header section gives `Too_long_http_header_exception`. The pipeline model does not look at the kind: `es_dispatch_request` (`Elasticsearch_Http_Pipeline_Handlers.thy`) only tests `has_bad_request_cause` and `es_rest_controller_dispatch_bad_request` always sends 400, so the models implement the as-shipped status (400) in all variants and never produce 414 (or 501). Consequence: the 414 row R9112-3-03 can only be met by a layer that is not modelled, so a C1 proof with that row in the selection needs this entry as an explicit hypothesis, or the fix added to the pipeline model as a switch that maps `Too_long_http_line_exception` to 414.
- **Severity:** **C1** (status prescribed by a MUST).

## AF-06 HTTP-version leniencies

- **Status:** SUSPECTED. Merges decoder obs. 9, 10; ES open question 4 and S5-adjacent response-version echo.
- **Rows:** R9112-NK-02, R9110-6.2-06, R9110-6.2-07, R9112-6.1-14.
- **RFC:**
  - RFC 9112 §2.3: > HTTP-version is case-sensitive.
  - RFC 9110 §6.2: > A server can send a 505 (HTTP Version Not Supported) response if it wishes, for any reason, to refuse service of the client's major protocol version.
  - RFC 9110 §6.2: > A recipient that receives a message with a major version number that it implements and a minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version within that major version to which the recipient is conformant.
- **Implementation:**
  - `HttpVersion.valueOf(text, true)` (`HttpVersion.java:64-92`) falls back to `new HttpVersion(text, true, true)` which upper-cases the text (`HttpVersion.java:135`) and accepts any `HTTP/<digit>.<digit>` (`HttpVersion.java:142-147`):
    `http/1.1` (malformed, case-sensitive name), `HTTP/0.9`, `HTTP/2.0`, `HTTP/9.9` pass the decoder. Non-constant instances get `keepAliveDefault = true` (`HttpVersion.java:162-163`).
  - `Transfer-Encoding` is rejected whenever `protocolVersion() != HTTP_1_1` by reference comparison (`HOD:858-863`), so `HTTP/1.2` + chunked (well-formed, to be treated as 1.1) gets 400.
  - ES: `Netty4HttpRequest.protocolVersion()` throws for anything but 1.0/1.1 (`N4/Netty4HttpRequest.java:141-148`), which makes `shouldCloseConnection` close (`H/HttpUtils.java:35-37`) but the response status line echoes the raw request version
    (`N4/Netty4HttpRequest.java:171`, e.g. `HTTP/2.0 200 OK` or `HTTP/1.9 ...`). Where else the throw is not handled is not traced.
- **Assumed fix (model):** version must match `HTTP/DIGIT.DIGIT` case-sensitively else 400 + close; major version other than 1 gets 505 + close; `HTTP/1.x` with `x >= 2` is processed as `HTTP/1.1` (including `Transfer-Encoding`)
  and answered as `HTTP/1.1`; `Transfer-Encoding` with `HTTP/1.0` stays rejected (R9112-6.1-14).
- **Severity:** C1 (lowercase name accepted), C2 (`HTTP/1.2` with chunked rejected), other (echoed version).

## AF-07 Legacy WebSocket (Hixie-76) 8-byte body when no `Content-Length`

- **Status:** SUSPECTED. Decoder obs. 20.
- **Rows:** R9112-NK-09, R9112-NK-08.
- **RFC:** RFC 9112 §6.3: > If this is a request message and none of the above are true, then the message body length is zero (no message body is present).
- **Implementation:** with no `Content-Length`, `HOD:844-848` sets `contentLength = HttpUtil.getWebSocketContentLength(message)`; for a `GET` that has both `Sec-WebSocket-Key1` and `Sec-WebSocket-Key2` this returns 8 (`HU:262-271`),
  and the decoder goes to `READ_FIXED_LENGTH_CONTENT`, swallowing the next 8 octets as body. By the RFC those 8 octets begin the next request (a front-end proxy would see it that way: smuggling-style desynchronisation).
- **Assumed fix (model):** body length of a request without `Content-Length`/`Transfer-Encoding` is always 0; the WebSocket rule is absent.
- **Severity:** **C1, C2, C3** (it changes stream framing, so any stream class can be misjudged).

## AF-08 Chunk-extension checker is neither sound nor complete w.r.t. `chunk-ext`

- **Status:** SUSPECTED. Decoder obs. 24 and the "SUSPECTED bug" in READ_CHUNK_SIZE.
- **Rows:** R9112-7.1.1-01, R9112-7.1-02, R9112-2.2-10.
- **RFC:**
  - RFC 9112 §7.1.1: > A recipient MUST ignore unrecognized chunk extensions.
  - RFC 9112 §7.1.1: > chunk-ext-name = token
- **Implementation:** `checkChunkExtensions` runs `HttpChunkLineValidatingByteProcessor` (`HOD:494`). Its `process(byte)` calls `State.match(byte)` which calls `BitSet.get(value)` with a Java `byte`
  (`HttpChunkLineValidatingByteProcessor.java:141-143`): for any octet `>= 0x80` the index is negative, so `BitSet.get` throws `IndexOutOfBoundsException`, caught as a generic failure (`HOD:503-504`).
  The intended acceptance of `obs-text` in quoted values (`HttpChunkLineValidatingByteProcessor.java:119`, `124`) is therefore dead: a *well-formed* quoted extension value containing obs-text is rejected.
  Conversely the name state accepts empty names (`;;`), `;`, `"` and SP/HT inside a name (`HttpChunkLineValidatingByteProcessor.java:100-105`), none of which is a `token`.
- **Assumed fix (model):** chunk-ext lines are accepted exactly when they match `chunk-ext` with `obs-text` allowed in `quoted-string`; extensions are ignored. Encoded as a byte automaton (`netty_chunk_ext_step`); proved equal to `chunk_ext` in `Impl/Elasticsearch_Http_Chunk_Extension_Agreement` (`es_ext_automaton_iff_chunk_ext`). Relating the automaton to the grammar found that the first version accepted trailing whitespace after an extension (BWS belongs to the next item); corrected.
- **Severity:** **C2** (valid obs-text rejected) and C1 (invalid names accepted; minor).

## AF-09 Forbidden trailer fields are dropped without validation

<!-- proof: Impl/Elasticsearch_Http_Trailer_Agreement (es_add_pending_trailer_unacceptable_fails, es_read_trailing_headers_throws_on_line_outside_grammar) -->

- **Status:** SUSPECTED. Decoder obs. 25.
- **Rows:** R9112-7.1.2-01, R9112-2.2-10.
- **RFC:** RFC 9112 §7.1.2: > trailer-section = *( field-line CRLF )
- **Implementation:** in `readTrailingHeaders` a field named `Content-Length`, `Transfer-Encoding` or `Trailer` is not added (`HOD:1034`, `1048`, `1063-1067`), so the name and value validators (which fire on `add`) never run;
  only `splitHeader` (colon search) and the line parser apply. A trailer line `Content-Length: <NUL>` or with control characters is accepted.
- **T2 note (provisional):** a trailer defect is a body-phase defect, so under K-EARLY it gets the weaker guarantee `es_body_defect_closed` (400 + close if no response was sent), not the strong C1.
- **Assumed fix (model):** trailer lines are validated against `field-line` before any dropping; dropping those three names (a permitted discard) stays.
- **Severity:** C1 (minor).

## AF-10 REST-layer syntax errors do not close; bad percent-escape in a path gives 405

- **Status:** SUSPECTED. Merges ES section 1.4(6), S7.
- **Rows:** R3986-2.1-01, R9112-3.2-01, R9112-2.2-10.
- **RFC:** RFC 3986 §2.1: > pct-encoded = "%" HEXDIG HEXDIG
- **Implementation:**
  - A bad escape in the query is detected in `RestRequest.request` (`BadParameterException`), handled in `H/AbstractHttpServerTransport.java:573-576` and answered through `dispatchBadRequest`: 400 but, being an HTTP/1.1 request with a valid request line, the connection stays open (AF-01 rule, `H/DefaultRestChannel.java:101-102`).
  - A bad escape in a matched path wildcard throws `IllegalArgumentException` inside route matching and is caught at `R/RestController.java:750-753`, which calls `handleUnsupportedHttpMethod` (`R/RestController.java:806-828`): status **405** (`METHOD_NOT_ALLOWED`) and no close.
  - Invalid `Accept`/`Content-Type` syntax also ends in 400 without close (ES section 1.4(6)).
- **Assumed fix (model):** with AF-03 the decoder rejects malformed `pct-encoded` in the target (400 + close) before the REST layer; REST-layer syntactic failures that remain are modelled as 400 + close, and the path-decode failure as 400 not 405.
- **Severity:** C1 (remaining REST-level syntax errors; the selection decides whether field-value syntax of `Accept`/`Content-Type` is within the stream classification).

## AF-11 400 and other ES-initiated closes carry no `Connection: close`

- **Status:** SUSPECTED. Merges ES S1, headline answer 2, section 1.4(2).
- **Rows:** R9112-9.6-01, R9110-10.1.1-07.
- **RFC:** RFC 9112 §9.6: > A sender SHOULD send a Connection header field (Section 7.6.1 of [HTTP]) containing the "close" connection option when it intends to close a connection.
- **Implementation:** `H/DefaultRestChannel.java:164-183` adds CORS, custom, thread-context, `Date`, `Content-Type`, `Content-Length` headers and no `Connection`; `H/AbstractHttpServerTransport.java:725-730` asserts none is present and adds `close` only when shutting down.
  Closes decided by `shouldCloseConnection` (L101-102) are silent. (Only the `413`/`417` constants, `N4/Netty4HttpContentSizeHandler.java:66-79`, carry the header.)
- **Assumed fix (model):** whenever the model closes after a response it adds `Connection: close` to that response.
- **Severity:** other (SHOULD); becomes C1 only if the C1 predicate requires the header.

## AF-12 `Connection` is matched by whole-value equality on the first header line

- **Status:** SUSPECTED. ES S8, open question 2.
- **Rows:** R9112-9.6-03, R9112-9.6-05 (grammar for the field: RFC 9110 §7.6.1).
- **RFC:**
  - RFC 9112 §9.6: > A server that receives a "close" connection option MUST initiate closure of the connection (see below) after it sends the final response to the request that contained the "close" connection option.
  - RFC 9110 §7.6.1: > Connection        = #connection-option
- **Implementation:** `HttpUtils.shouldCloseConnection` uses `CLOSE.equalsIgnoreCase(httpRequest.header(CONNECTION))` (`H/HttpUtils.java:33-34`) and `HttpPreRequest.header` returns only the first value of the first line (`H/HttpPreRequest.java:60-66`).
  `Connection: keep-alive, close`, `Connection: TE, close`, or a second `Connection: close` line do not close; HTTP/1.0 `Connection: keep-alive, X` is treated as keep-alive only on exact equality.
- **Assumed fix (model):** `Connection` is split into comma-separated options over all field lines, case-insensitively; `close` among them closes after the response.
- **Severity:** other (connection management); it also weakens AF-01's workaround.

## AF-13 Repeated 413 writes for an oversize chunked or lying body

- **Status:** SUSPECTED. ES S4, section 1.7.
- **Rows:** R9112-9.3.2-02, R9112-9.6-06 (no row says "one response per request"; the nearest are response ordering and closing after the response).
- **RFC:** RFC 9112 §9.3.2: > it MUST send the corresponding responses in the same order that the requests were received.
- **Implementation:** `N4/Netty4HttpContentSizeHandler.handleContent` (`L134-148`): when `currentContentLength > maxContentLength` it writes `TOO_LARGE_CLOSE` with a `CLOSE` listener (`L142`) but, unlike the declared-length path (`L100` `ignoreContent = true`), does not set `ignoreContent`.
  Every further content piece that arrives before the close takes effect writes another 413.
- **Assumed fix (model):** after the first 413 the handler is in an ignore state: exactly one 413 and nothing further.
- **Severity:** other (output trace: extra unmatched responses).

## AF-14 413/417/100 bypass pipelining order; the close can drop earlier responses

- **Status:** SUSPECTED. ES S6, section 1.6.
- **Rows:** R9112-9.3.2-02.
- **RFC:** as AF-13.
- **Implementation:** `Netty4HttpContentSizeHandler` writes `100`, `413`, `417` with `ctx.writeAndFlush` (`L113`, `L121`, `L127`, `L142`) from its own position in the pipeline, below `HttpResponseEncoder` and
  never through `Netty4HttpPipeliningHandler` (so no sequence number). With R1 still in flight and R2 `Expect: foo`, the 417 is written first, then `CLOSE`, so R1's response is lost.
- **Assumed fix (model):** these responses take a sequence slot and are released in request order; the close follows the last queued response.
  Model (`Impl/Elasticsearch_Http_Pipeline_Handlers.thy`, `es_fix_early_responses_ordered`): `413` and `417` reach `Netty4HttpPipeliningHandler` as a rejection that takes the next sequence number and is written with a close after it
  (`es_pipelining_read_rejection`). Interpretation: once such a rejection has been given its slot the connection is going to close after it, so the pipelining handler discards every later inbound message
  (`es_pp_close_decided`), because no response could be written for it. `100 Continue` is still written directly, so its position relative to earlier pending responses is unchanged (open question).
- **Severity:** other (response ordering; also truncates earlier responses).

## AF-15 `100 Continue` for HTTP/1.0 and for body-less requests; `Expect` not ignored for HTTP/1.0

- **Status:** SUSPECTED. ES S5, section 1.4(5).
- **Rows:** R9110-10.1.1-05, R9110-10.1.1-08.
- **RFC:** RFC 9110 §10.1.1: > A server that receives a 100-continue expectation in an HTTP/1.0 request MUST ignore that expectation.
- **Implementation:** `N4/Netty4HttpContentSizeHandler.handleRequest` reads `Expect` regardless of version (`L106-117`): `100-continue` writes `CONTINUE` (`L126-128`) even for an HTTP/1.0 request or one declaring no body,
  and any other value (`L112-115`) yields 417 + close even on HTTP/1.0. Only the first `Expect` line is examined (`headers().get`, `L106`).
- **Assumed fix (model):** for HTTP/1.0 `Expect` is ignored (no 100, no 417); for HTTP/1.1 100 is sent only when a body is indicated (`Content-Length` > 0 or chunked); 417 stays (MAY).
- **Severity:** other.

## AF-16 Transfer coding not understood before the final `chunked` is accepted

- **Status:** SUSPECTED. Decoder obs. 19.
- **Rows:** R9112-6.1-09, R9112-6.3-04.
- **RFC:** RFC 9112 §6.1: > A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not Implemented).
- **Implementation:** `isLastTransferEncodingChunked` (`HOD:897-931`) checks only the *last* element and duplicate `chunked`; `gzip, chunked` and any unknown or misspelt coding ahead of `chunked` pass (`HOD:871-889`).
  ES installs a `HttpContentDecompressor` (`N4/Netty4HttpServerTransport.java:430`); its handling of such requests was not traced. (A request whose final coding is not `chunked` is 400 per `HOD:868-870`, as R9112-6.3-04 requires.)
- **Assumed fix (model):** any coding other than `chunked` (and none that the model lists as implemented) leads to 501 + close.
- **Severity:** other (SHOULD; framing stays consistent).

## AF-17 Unknown method gives 405 instead of 501

- **Status:** SUSPECTED. Decoder obs. 7, ES section 1.4(6).
- **Rows:** R9110-9.1-02, R9112-NK-04 (and R9110-9.1-03 for the 405 case).
- **RFC:** RFC 9110 §9.1: > An origin server that receives a request method that is unrecognized or not implemented SHOULD respond with the 501 (Not Implemented) status code.
- **Implementation:** any token is a valid method for Netty (`HttpMethod.java:142-154`); `Netty4HttpRequest.translateRequestMethod` throws `IllegalArgumentException` for non-constant methods (`N4/Netty4HttpRequest.java:217`),
  which route matching catches (`R/RestController.java:750-753`) and answers via `handleUnsupportedHttpMethod`: 405 with an `Allow` header (`R/RestController.java:824-826`).
- **Assumed fix (model):** a method token outside the implemented set is answered 501 (connection kept open; it is a well-formed request).
- **Severity:** other.

## AF-18 Size limits make the verdict depend on how the bytes are segmented

- **Status:** SUSPECTED, and shown by executable counterexamples of the decoder model (`Impl/Netty_Segmentation_Independence.thy`, Section 2, examples around `netty_ex_limit_line`). Not run against Netty.
- **Rows:** R9112-2.2-10 (an invalid request MUST NOT be accepted in some reads and rejected in others; the verdict has to be a function of the octets), R9112-3-03, R9110-5.4-02 and R9110-17.5-01 (limits); RFC 9110 §11.2 (request smuggling: differences in parsing between recipients).
- **RFC:** RFC 9112 §2.2: > Although the line terminator for the start-line and fields is the sequence CRLF, a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR.
  Nothing in the RFCs makes the verdict depend on read boundaries; the size limit is a server choice (RFC 9112 §3, RFC 9110 §15.5.15).
- **Implementation:** `HttpObjectDecoder.HeaderParser.parse` (`codec-http/.../HttpObjectDecoder.java:1319-1360`) looks at `min(maxLength - size + 2, readableBytes)` bytes for an LF; if there is none and `readableBytes > maxBodySize` it throws (`1332-1338`, `TooLongHttpLineException` for the request line via `LineParser.newException`, `1423-1424`; `TooLongHttpHeaderException` for headers, `1372-1373`).
  (a) A request line of exactly `maxInitialLineLength` octets followed by CR LF is accepted when CR LF arrive in the same read (LF is within the window, `maxBodySize + 2`), but when a read ends between the CR and the LF the parser has `limit + 1` readable bytes and no LF, and throws. (b) `LineParser.skipLineChars` (`1397-1416`) skips at most `min(maxLength, readableBytes)` leading control characters per call and throws only if the run is still longer than `maxLength` within one call (`1403-1407`), so more than `maxInitialLineLength` leading CR/LF is rejected when it arrives in one read and skipped when it arrives byte by byte. The same applies to the header section limit (`maxHeaderSize`, cumulative `size`). (c) Consequence for C2 (found in `Impl/Elasticsearch_Http_Head_Acceptance.thy`, `es_header_budget_ok`): a head is accepted for every cutting only if the header lines plus one stay within `maxHeaderSize`; a head that exactly fills it is rejected when a read ends between the CR and the LF of one of its lines.
- **Model representation:** `netty_limits_ok` (`Netty_Segmentation_Independence.thy`, Section 3) is the precondition under which no limit can bind: the whole input is shorter than both the initial line limit and the header size limit. The segmentation-independence theorem is proved under it and under the resumability hypothesis `netty_resumable`; `Elasticsearch_Http_Conformance_C1.thy` carries it as hypothesis (c), `es_limits_hypothesis`. `Leniency_Divergence.thy` defines `segmentation_divergent` and `target_limit_divergent` for this axis without characterising it.
- **Assumed fix (model):** (a) and (c) are fixed by the proposed Netty change netty/netty#19194 (flag `netty_fix_cr_at_limit`, in `netty_variant_assumed_fixes`; copied to the parser field `netty_hp_cr_at_limit_waits`): in `HeaderParser.parse` the throw at `HttpObjectDecoder.java:1332` is skipped when `readableBytes == maxBodySize + 1` and the byte at `readerIndex + maxBodySize` is CR, i.e. the parser waits for one more byte. The same code serves the request line (`LineParser`) and the cumulative header budget (`maxBodySize = maxLength - size`), so one change covers both. Checked by eval, for every two-way cut and for byte-by-byte reads (`Netty_Segmentation_Independence.thy`, Section 2b: `netty_ex_request_line_at_limit_all_cuts_fixed`, `netty_ex_header_line_at_limit_all_cuts_fixed`; as shipped the cut between CR and LF is rejected; one byte over the limit is still rejected). Consequence for C2: under the flag `es_header_budget_ok` (`Head_Acceptance.thy`) is "the header lines fit" (no +1); as shipped it is the total plus one (`es_header_parser_step_waits_at_limit` is the new parser lemma). **(b) is not addressed by the pull request** and is present as shipped in the default configuration (`strictLineParsing` defaults to true, `HttpObjectDecoder.java:155-156`; it only decides whether a bare LF is rejected, `1346-1347`, and which bytes are skipped, `FIND_NON_CRLF` when strict, `SKIP_CONTROL_CHARS_BYTES` otherwise, `1400-1402`; both skip at most `min(maxLength, readableBytes)` per call and throw only within one call, `1403-1407`). It is moot under the strict policy because AF-20 (`netty_fix_leading_crlf`) rejects leading CR/LF whatever the cutting (eval: `netty_ex_leading_lf_rejected_for_all_cuts_fixed`; as shipped: `netty_ex_leading_lf_skipped_byte_by_byte_as_shipped`). Without AF-20 a cumulative counter in the parser state would be needed (not modelled).
- **Alternative (precondition):** the conformance statements may instead assume `netty_limits_ok` (below), which loses the over-limit rows (R9112-3-03).
- **Severity:** C1 for over-limit inputs (the verdict for one and the same invalid input differs by timing), and a desynchronisation-risk only in the sense of RFC 9110 §11.2 if the limit differs from an upstream proxy's.

## AF-19 Control characters in obs-fold continuation lines are silently dropped

- **Status:** SUSPECTED, shown by an executable example of the decoder model (`es_continuation_line_drops_nul`, `Impl/Elasticsearch_Http_Conformance_C1_Segmentation.thy`, Section 10). Not run against Netty.
- **Rows:** R9110-5.5-04 (a recipient of a NUL, CR or bare LF in a field value MUST either reject the message or replace it with SP), R9112-5.2-02 (obs-fold).
- **RFC:** RFC 9110 §5.5: > Field values containing CR, LF, or NUL characters are invalid and dangerous, due to the varying ways that implementations might parse and interpret those characters; a recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each of those characters with SP before further processing or forwarding of that message.
- **Implementation:** the continuation branch of `HttpObjectDecoder.splitHeader` caller appends the line with `.trim()` (`codec-http/.../HttpObjectDecoder.java:795-800`; the trailer analogue is at `1027-1032`). `String.trim()` deletes every character up to U+0020 at both ends, so a NUL or CR at the start (after the folding whitespace) or the end of a continuation line is dropped, and the value validator is not applied to the continuation text. Compare the first line of a header, where the value validator rejects such characters (proved: `es_c1_trace_of_control_in_value_row_for_all_segmentations`).
- **Assumed fix (model):** under the strict policy every continuation line is rejected (AF-22), so the trim is never reached; the flag is `netty_fix_obs_fold`. (A fix that kept obs-fold would have to reject control characters before the trim, or trim only SP/HTAB.)
- **Model:** `pred_R9110_5_5_04` covers continuation lines (`field_value_text`: the whole line when it starts with SP/HTAB, otherwise the text after the colon), so the dropped NUL/CR *is* a violation of the row under the predicate. The proved C1 theorems for 5.5-04 are restricted to non-continuation lines; the continuation-line case is **excepted because the decoder does not reject it** (a counterexample to C1 for that row, not yet proved as a theorem).
- **Severity:** C1 (R9110-5.5-04), smuggling-adjacent only if an upstream treats the dropped character differently.

## AF-20 Leading CR/LF before the request line is skipped

- **Status:** SUSPECTED (strict-parser policy: a deviation from the target, not an RFC violation). Executable examples in `Impl/Netty_Http_Object_Decoder.thy` (as-shipped accepts, fixed rejects).
- **Rows:** R9112-2.2-07 (SHOULD ignore at least one empty line), R9112-2.2-10 (Grammar: `normalise no_leniency raw` is in the request language; a request does not start with CR or LF).
- **RFC:** RFC 9112 section 2.2: > In the interest of robustness, a server that is expecting to receive and parse a request-line SHOULD ignore at least one empty line (CRLF) received prior to the request-line.
- **Implementation:** `HttpObjectDecoder.java:1398-1409` (`LineParser.skipLineChars`, state `SKIP_INITIAL_LINE_CHARS`) skips any number of CR and LF bytes before the request line (up to the initial-line limit).
- **Assumed fix (model):** the decode fails with `Illegal_argument_exception 'AF-20...'` when the first unread byte in `SKIP_INITIAL_LINE_CHARS` is CR or LF (`netty_leading_crlf_rejected_assumed_fix_af_20`, flag `netty_fix_leading_crlf`).
- **Severity:** strict-parser (a lenient and a strict recipient disagree where a request begins).

## AF-21 The request line is not exactly `method SP request-target SP HTTP-version`

- **Status:** SUSPECTED (strict-parser policy). Examples in `Impl/Netty_Http_Object_Decoder.thy` (bare CR, double SP, HTAB).
- **Rows:** R9112-2.2-04 (bare CR), R9112-2.2-10 (Grammar), the request-line SP-separator row.
- **RFC:** RFC 9112 section 3: > Although the request-line grammar rule requires that each of the component elements be separated by a single SP octet, recipients MAY instead parse on whitespace-delimited word boundaries and, aside from the CRLF terminator, treat any form of whitespace as the SP separator while ignoring preceding or trailing whitespace; RFC 9112 section 2.2 allows replacing a bare CR by SP.
- **Implementation:** `HttpObjectDecoder.splitInitialLine` (`HOD:1133-1140`, `1255-1265`, `1342-1350`) splits at any run of SP, HTAB, VT, FF and CR (`isSPLenient`) and ignores leading white space.
- **Assumed fix (model):** the line must be three non-empty words with exactly one SP between them and no other lenient separator anywhere (`netty_strict_request_line_shape_assumed_fix_af_21`, flag `netty_fix_request_line_separators`); otherwise the decode fails with `Illegal_argument_exception 'AF-21...'`.
- **Severity:** strict-parser.

## AF-22 obs-fold is accepted and replaced by SP (headers and trailers)

- **Status:** SUSPECTED (strict-parser policy). Examples in `Impl/Netty_Http_Object_Decoder.thy`.
- **Rows:** R9112-5.2-02, and R9110-5.5-04 through the AF-19 trim.
- **RFC:** RFC 9112 section 5.2: > A server that receives an obs-fold in a request message that is not within a "message/http" container MUST either reject the message by sending a 400 (Bad Request), preferably with a representation explaining that obsolete line folding is unacceptable, or replace each received obs-fold with one or more SP octets prior to interpreting the field value or forwarding the message downstream.
- **Implementation:** `HOD:795-800` (headers) and `1027-1032` (trailers) append a continuation line to the pending value after `trim()`.
- **Assumed fix (model):** reject a continuation line (`netty_is_continuation_line`) with `Illegal_argument_exception 'AF-22...'` in `netty_read_headers_handle_line_checked` (the unchanged Java is `netty_read_headers_handle_line`) and in the trailer handler; flag `netty_fix_obs_fold`. Makes AF-19 moot.
- **Severity:** strict-parser.


---

## Note: timeliness exceptions to C1 (not an AF entry)

C1 is proved for *delimited* head defects (`es_c1_headline_for_delimited_head_defects`). Three malformed streams get no prompt 400 from the decoder: (a) a malformed first line with no LF yet; (b) a bad last header line with nothing after it and no FIN (header lines are validated when the next line arrives, `HttpObjectDecoder.java:791-806`); (c) FIN in SKIP_INITIAL/READ_INITIAL with an unfinished malformed first line (`decodeLast` does nothing; the server closes without a 400). In each the request is never accepted, so there is no desynchronisation: the decoder waits or closes on FIN. Under the `Connection_Trace` definition they are nevertheless C1 violations (`stream_malformed` does not depend on the FIN); they are a "prompt rejection" refinement, not a safety property. Eager validation of the first line (reject at the first offending byte) and of the last header line would remove them; this is a possible later AF-23, deliberately not added. Examples (by eval): section 5 of `Impl/Elasticsearch_Http_Head_Characterisation.thy`.

---

## Not divergences / deliberate leniencies

Items in which the implementation is stricter than, or equal to, what the RFC allows, or where the relaxation is a spec leniency flag (no fix assumed; the model's configuration selects the behaviour).

| Behaviour | Where | Why not a divergence | Flag / row |
|---|---|---|---|
| Bare LF rejected in start-line, fields, trailers, chunk-size lines; chunk terminator needs exact CRLF | `HOD:1342-1350`, `HOD:528-537` | acceptance is a MAY | `bare_LF_terminator` off, R9112-2.2-02 |
| Leading CR/LF (any mix, up to 4096 bytes) before the request line skipped | `HOD:1398-1409` | SHOULD ignore at least one CRLF; more is tolerated; **but a deviation under the strict policy: AF-20** | R9112-2.2-07 |
| Bare CR in the request line acts as a separator; elsewhere it is rejected | `HOD:1263-1265`, `HOD:1342-1350` | "replace each bare CR with SP" is one allowed outcome; **deviation under the strict policy: AF-21** | R9112-2.2-04 (`bare_CR_to_SP`) |
| Request-line elements separated by any run of SP/HT/VT/FF/CR, leading whitespace ignored | `HOD:1133-1140`, `1255-1265` | RFC 9112 §3: "recipients MAY instead parse on whitespace-delimited word boundaries and ... treat any form of whitespace as the SP separator while ignoring preceding or trailing whitespace" | R9112-3-01 |
| First byte after leading CR/LF is an ISO control char: rejected | `HOD:1410-1415` | stricter than the RFC; such a line is not a request-line anyway | R9112-2.2-10 |
| Whitespace before the colon, or between start-line and first field: rejected | `HOD:1182-1201`, name validator | required (400) or one allowed outcome | R9112-5.1-01, R9112-2.2-09 |
| obs-fold accepted and replaced by SP (headers and trailers) | `HOD:795-800`, `1027-1032` | "replace" is an allowed outcome; **deviation under the strict policy: AF-22** | R9112-5.2-02 |
| CR/LF/NUL/other CTLs in values rejected; obs-text accepted | `HttpHeaderValidationUtil.java:104-163` | required for CR/LF/NUL; other CTLs are a MAY-retain | R9110-5.5-04/05 (but see AF-19 for continuation lines) |
| Duplicate or list `Content-Length` rejected even when identical; sign, empty, non-digit rejected | `HU:656-698` | identical-list acceptance is a MAY | R9112-6.3-05, R9112-NK-10 |
| `Content-Length` > 2^63-1 or chunk size > 2^31-1 rejected | `HU:692-698`, `HOD:1104-1106` | resource limits (error response is permitted) | R9112-7.1-03 |
| `Content-Length` plus `Transfer-Encoding` in HTTP/1.1 rejected | `HOD:884-888`, `989-993` | rejection is one allowed option (the missing close is AF-01) | R9112-6.1-12 |
| `Transfer-Encoding` with parameters (`chunked;x=y`) or without final `chunked`: rejected | `HOD:865-870` | parameters SHOULD be an error; missing final chunked is 400 | R9112-7.1-04, R9112-6.3-04 |
| Header section (16 KiB, cumulative with trailers), request line (4 KiB), declared/actual body > 100 MiB: error | `HOD:1357-1361`, `N4/Netty4HttpContentSizeHandler.java:119, 140` | server-chosen limits; "appropriate 4xx" | R9110-5.4-02 (the 414 status is AF-05) |
| Any token accepted as method; method case-sensitive | `HttpMethod.java:99-154` | grammar `method = token` | R9112-NK-04 (501 is AF-17) |
| No read-until-close for requests; request without CL/TE has no body | `HOD:414-422` | equals RFC (apart from AF-07) | R9112-NK-09 |
| Truncated message at EOF: half request line dropped, partial headers fail, partial body no `LastHttpContent` | `HOD:574-631` | R9112-8-01 is a MAY; the 400 write on a closed channel fails harmlessly (no bytes; C3 holds) | R9112-8-01, R9112-6.3-09 |
| Pipelining queue overflow (`http.pipelining.max_events`) and read timeout close with no response | `N4/Netty4HttpPipeliningHandler.java:198-200` | resource/timer behaviour, off or unreachable under P0 | environment assumption |
| 400 body gzip-compressed when `Accept-Encoding` was already parsed; decompression errors close | ES S9, ES section 1.2 #11, #14 | outside P0 (compression off in the model) | P0 |

Not entered as AF because they depend on out-of-scope pieces: the security header validator (`Netty4HttpHeaderValidator`), TLS, CORS, `http.read_timeout > 0` and graceful shutdown.

## AF-24 Transfer-Encoding is split at every comma, ignoring quoted strings

- **Status:** SUSPECTED, shown by a by-eval example of the decoder model (`Impl/Netty_Http_Object_Decoder.thy`, `netty_ex_quoted_comma_te`). Not run against Netty. (AF-23 is reserved for eager validation of undelimited defects, see the timeliness note.)
- **Rows:** R9112-6.3-04 (and R9112-6.1-09).
- **RFC:** RFC 9110 §5.6.1.2: list members are separated by commas outside quoted strings (`transfer-parameter` values may be `quoted-string`s); RFC 9112 §6.3: > If a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding, [...] the server MUST respond with the 400 (Bad Request) status code and then close the connection.
- **Implementation:** `isLastTransferEncodingChunked` splits with `value.indexOf(',', start)` (`HttpObjectDecoder.java:897-931`) and `HttpUtil.isTransferEncodingChunked` uses `containsValue` which splits at commas as well (`HttpUtil.java:359-361`); neither looks at quotes.
  `Transfer-Encoding: x;p="a,chunked` is one member `x;p="a,chunked` for the RFC (chunked is not final: 400 + close) but the pieces `x;p="a` and `chunked` for Netty (accepted as chunked): a framing disagreement with any RFC-conforming intermediary.
- **Assumed fix (model):** the value is split quote-aware, exactly as the specification's `split_commas_aux` (a comma splits only outside a quoted string, backslash escapes inside quotes): `netty_fix_quoted_transfer_coding` selects `netty_split_quote_aware` in `netty_te_split`, used by `netty_is_transfer_encoding_chunked_in` and the AF-16/chunked-last scan. Valid quoted parameters (`x;p="a,b", chunked`) are accepted (no C2 regression); `x;p="a,chunked` is rejected with "The final transfer coding must be chunked for HTTP requests". `es_split_quote_aware_is_split_commas_aux` shows the fixed pieces are the specification's list members. The ES handlers keep the shipped `isTransferEncodingChunked`: a request accepted by the fixed decoder has a chunked piece that is also a shipped piece (the quote-aware split divides only at commas that the shipped split also uses).
- **Severity:** C1.
