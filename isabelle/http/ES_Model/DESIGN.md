# ES_Model: design

Scope: what Elasticsearch's Netty4 handlers can do to the decoder's object stream before the REST layer sees a request, and
which parts of C1' (dispatch safety) hold at the real dispatch granularity. Status codes, closing and response content are
out of scope. Java paths are relative to `modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/` (ES at
`~/src/elasticsearch-main`), Netty at `~/src/netty` (173ddd58ba).

## 1. Inbound pipeline (Netty4HttpServerTransport.java:401-506)

`decoder` (HttpRequestDecoder, modelled by Netty_Model) -> [`header_validator`, off] -> `decoder_flow_control` (428) ->
`decoder_compress` (430, HttpContentDecompressor subclass) -> `encoder` (451) -> `Netty4HttpContentSizeHandler` (462) ->
[outbound compressor] -> `Netty4EmptyChunkHandler` (491) -> `decoder_compress_flow_control` (494) -> `pipelining` (496).

| Handler | Drops | Reorders | Merges/splits | Synthesises / alters | Java |
|---|---|---|---|---|---|
| FlowControl (x2) | nothing (`channelInactive` releases the queue) | no (FIFO) | no | no; only paces delivery on the REST layer's `read()` | Netty4HttpFlowControlHandler.java:30-97 |
| Decompressor | nothing | no | yes: body is re-chunked and decompressed | **alters** head (Content-Length removed, TE set to chunked, Content-Encoding changed) and body, if the first Content-Encoding value (else first TE member) is gzip/x-gzip/deflate/x-deflate/br/snappy/zstd | netty HttpContentDecoder.java:60-135; ES subclass Netty4HttpServerTransport.java:430-450 |
| ContentSize | a head with `Expect` other than 100-continue (417), a head with Content-Length > max (413), all content of a dropped head, any content once the running size exceeds max (413) incl. the Last | no | no | removes all `Expect` headers when 100-continue (set100ContinueExpected, HttpUtil.java:345-351); writes 100/417/413 responses (not modelled) | Netty4HttpContentSizeHandler.java:99-148 |
| EmptyChunk | nothing, except: a head held for a chunked request is replaced if another head arrives; a chunked head with no content object is never forwarded | no (head is forwarded just before the first content) | no | removes the exact-`chunked` TE entries (and re-sets the others at the end of the header list) if the first content is a Last with 0 bytes (HttpUtil.java:371-394) | Netty4EmptyChunkHandler.java:24-47 |
| Pipelining | content that arrives while no stream is open (assert/NPE, unreachable for decoder output) | no | no | head -> `Netty4HttpRequest` + body stream; failed head -> `Netty4HttpRequest` carrying the exception (sequence number allocated, no stream) | Netty4HttpPipeliningHandler.java:120-160 |

The decoder failure is converted in the pipelining handler (127-136): the failed head becomes a request with
`inboundException != null`; `AbstractHttpServerTransport.incomingRequest` (483-519, call at 502) passes it to
`handleIncomingRequest` (546-623), which calls `dispatchRequest` (522-542): `dispatcher.dispatchBadRequest` (526, 532) if
the exception is non-null, `dispatcher.dispatchRequest` (539) otherwise.

## 2. What a dispatch event is

ES **streams** the body. `handleIncomingRequest` is called on a head (`Netty4HttpRequest` with a `Netty4HttpRequestBodyStream`)
before the body has arrived:
* non-chunked request: when the head leaves the pipeline (at the decoder's head object);
* chunked request: when the **first content object** arrives (EmptyChunk holds the head, Netty4EmptyChunkHandler.java:26-30);
  a chunked head followed by nothing is never dispatched.

The body chunks follow only when the REST handler calls `stream.next()`; `Netty4HttpRequestBodyStream.handleNettyContent`
(74-95) calls `handler.onNext(buf, isLast)` with `isLast = httpContent instanceof LastHttpContent` (82). A REST handler that
needs the whole body is wrapped in `RestContentAggregator.aggregate` (RestController.java:510-528), which runs the handler
only on `onNext(_, true)`. So the REST layer's "body complete" is exactly the `isLast` marker. Trailers are never delivered.

In the model (ES_Handlers.thy):
* `Es_dispatch i h`: `incomingRequest` with `exception == null` for the i-th head of the decoder's stream. This
  over-approximates the real REST dispatch (L539): the CORS early return (548-553) and `protocolVersion()` problems can
  stop it, which only removes events.
* `Es_bad_request i e`: the failed head (`dispatchBadRequest`). **Not** a request dispatch.
* `Es_body i d b`: `onNext(d, b)` on the stream of request i. `b = True` is the "complete" marker.
* `Es_body_failed i e`: (assumed fix ES-AF1, below) a failed Last content is not delivered as a complete body.
* `Es_reject i`: ContentSize wrote 417/413 and dropped objects of message i.
* `Es_altered i`: the decompressor altered message i (outside the model, profile P0 excludes it).

The index `i` is a ghost: the position of the message in the decoder's output (number of heads before it). It is not
ES's readSequence (rejected heads never reach the pipelining handler).

"The dispatched request i" is the `Es_dispatch i h` head together with the stream of `Es_body i` events after it. It is
complete iff an `Es_body i _ True` event occurred.

## 3. The statements at the real granularity

Let `objs` be the decoder's output for any segmentation and either end flag, `msgs = group_objects objs`,
`(reqs, term) = profile_stream raw`.

1. **Dispatch = profile parse.** Every complete request (an `Es_body i _ True` event): `i < length reqs`, `msgs ! i`
   `message_matches` `reqs ! i` and the dispatched head is that message's head modulo ES's header edits (no `Expect`, some
   `Transfer-Encoding` entries removed, nothing else changed); the delivered body is exactly the decoded body. Dispatch indices
   are strictly increasing. The complete requests are a *subsequence* of the profile's requests (ContentSize can drop a
   whole request with 417/413 and the next one is still processed unless the close takes effect first: environment
   assumption `halt_on_reject` is NOT needed for the theorem).
   The head of a dispatched request that is not complete (in-progress, or body-defective) is only known to be the head
   of message `i` of the decoder's output. That it equals a profile head needs head soundness for in-progress messages,
   which the exported invariant `soundness_failed_shape` forgets (see Q3).
2. **Nothing after the first malformed point.** The decoder's output is closed messages matching a prefix of `reqs`
   plus at most one more message (in progress, failed, or the failed head at end of input): `msgs_count`. Hence every
   event index is `<= length reqs`, a dispatch of the extra message is never complete, and a decoder failure of a head is an
   `Es_bad_request`, never an `Es_dispatch`. (`failure_is_last` is oops in Netty_Contract; the `soundness_invariant`-based shape is what is needed.)
3. **A defective body never looks complete.** With ES-AF1: `Es_body i _ True` implies `dm_complete (msgs ! i)`, i.e. the
   head and the body (chunk framing, trailers) were successfully decoded.

T2 (environment assumption): the REST layer may answer before the body is read, or never call `stream.next()`; then fewer
body events happen. The model produces the events of an ES that always reads on; every real run is a prefix of it. Responses are not modelled.

## 4. Flagged: where the Java makes (1)-(3) false as shipped

* **Q1 (statements 1 and 3 false as shipped; RESOLVED by the accepted assumption ES-AF1).** Decision: we assume ES is fixed to fail the in-flight request /
  body stream, never complete it, when the decoder result is failed. ES-AF1 is a named, accepted assumption (docs/ASSUMED_FIXES.md), not an open question;
  the shipped defect below is the evidence and an upstream-report candidate. A failed chunk or trailer yields `DefaultLastHttpContent(EMPTY)` with a failure
  decoder result (HttpObjectDecoder.invalidChunk, ~L766). `Netty4HttpRequestBodyStream.handleNettyContent` has no
  decoderResult check (74-95): it delivers `onNext(empty, true)`; nothing else in ES looks at `decoderResult` of content
  (only ContentSize:101, EmptyChunk:27, Pipelining:127 look at heads). So the REST layer sees a **complete**, truncated body.
  Octets: `POST / HTTP/1.1 CRLF Transfer-Encoding: chunked CRLF CRLF ZZ CRLF` -> ES dispatches POST / with an empty complete
  body (EmptyChunk even removes the TE header); `... 3 CRLF abc CRLF ZZ CRLF` -> complete body "abc". The profile says
  malformed for both. Model: flag `es_fix_failed_last` (assumed fix ES-AF1: deliver `Es_body_failed`); the as-shipped
  behaviour is proved to violate (3) (`es_shipped_defect_example`), and statements (1)/(3) are proved with the fix.
* **Q2 (statement 1 false for compressed bodies).** HttpContentDecompressor decompresses and rewrites the head
  when the first Content-Encoding (else first TE) value is gzip, deflate, br, snappy or zstd. The model emits
  `Es_altered i` instead, and statement 1 is for requests without `Es_altered`. The profile (PROFILE.md) does not
  mention Content-Encoding: assumption P0 (compression off, no such header) is needed for End_To_End.
* **Q3 (head of an in-progress message).** See 1.
* **Q4 (header edits).** Dispatched heads differ from the decoder's by `Expect` removal and TE rewriting.
* **Q5 (417/413).** Dropped heads/chunks: complete requests are a subsequence, not a prefix, unless the close wins the race.
* **Q6 (simplifications).** Oversize test: only the first Content-Length value (HttpUtil.getContentLength also
  honours WebSocket headers: modelled as not oversized, i.e. forwarded, which only adds events). Content with no open stream
  is dropped (Java: assert/NPE, unreachable). A failed head leaves the stream state unchanged in Java; the model closes it
  (unreachable difference: no content follows a failed head from the decoder).
  An oversize content or last object also sets the model's ignore flag (Java: the handler keeps ignoring until the
  next request head, and the 413 close/ignore does the rest); this makes 'closed message still alive' unreachable.
  The head test uses `HttpUtil.getContentLength(request, -1)` (Netty4HttpContentSizeHandler.java:119), the int overload that clamps to `Integer.MAX_VALUE`
  (HttpUtil.java:254-255): modelled as `min (2^31-1) n > max`. Not modelled: `currentContentLength` is a Java `int` (ContentSizeHandler:82) and could overflow
  only when `max_content_length` is within one chunk of 2^31-1; the model counter is unbounded.

## 5. Theorems, assumptions, gaps

Proved (no `sorry`, no `oops`): `Dispatch_Safety.dispatch_safe` (order, head, bad-request, body-prefix, complete-body with
ES-AF1, altered, index bound), with `dispatch_invariant_*`, `dispatch_run_invariant`, `msgs_count`; `End_To_End.first_dispatch_agrees_with_peer`,
`soundness_no_complete_message_when_profile_rejects`, `framing_disagreement_dispatches_nothing`, `chain_disagreement_dispatches_only_agreed`.

Assumptions: ES-AF1 (Q1, flag `es_fix_failed_last`, only for the complete-body statement); P0 (no compression: only
needed to exclude `Es_altered`); T2 (REST layer may answer early: environment); the 12 decoder fixes of Netty_Contract;
Q5 subsequence caveat (nothing is claimed to be dispatched: decoder completeness is not proved).

Gaps: (a) the head of an in-progress or failed-body message is only the decoder's head of message i (Q3), not shown equal
to a profile head; (b) 'Dispatch i before Body i' is only existential (`Es_body` implies some `Es_dispatch`), not ordered;
(c) the model's objects after a `Last` are assumed absent by the decoder's well-shapedness.
