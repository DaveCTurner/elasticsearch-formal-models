# Implementation notes: the Elasticsearch layer (plan steps A3, A4)

Pinned: Elasticsearch `3087140d6f7a`, Netty `4.1.142.Final` (`173ddd58ba`). Read-only recon; nothing was run.

Checkout note: the local Elasticsearch checkout is `2d53cc055c65`, not the pinned `3087140d6f7a`; `modules/transport-netty4` and `server/src/main/java/org/elasticsearch/http` are identical between the two (checked with `git diff`), and the line numbers below were re-read in the checkout.
Paths are abbreviated:

- `N4` = `modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/`
- `N4T` = `modules/transport-netty4/src/main/java/org/elasticsearch/transport/netty4/`
- `H` = `server/src/main/java/org/elasticsearch/http/`
- `R` = `server/src/main/java/org/elasticsearch/rest/`
- Netty paths are relative to `codec-http/src/main/java/io/netty/handler/codec/http/` (`HttpObjectDecoder.java` etc.).

## 0. Headline answers

1. **Status and body.** A decoder failure of a *request message* is answered `400 Bad Request` with a JSON error body (section 2.3).
   The status line carries the request's own version.
   - Failure before the request line is parsed (`message == null`): `HTTP/1.0 400 Bad Request`.
   - Failure after it is parsed: the version of the parsed request line.
2. **Does ES close after a decoder failure?** Not unconditionally. Netty never closes. ES closes in `DefaultRestChannel.sendResponse`
   (`H/DefaultRestChannel.java:101-102`), via `HttpUtils.shouldCloseConnection` (`H/HttpUtils.java:30-39`), after the 400 write completes.
   - **There is no `Connection: close` header on that 400.** The response is closed *silently*; `grep` finds no code adding `Connection` except
     the shutdown path (`H/AbstractHttpServerTransport.java:726-730`) and the 413/417 constants.
   - The close happens iff the request object handed to the REST layer is HTTP/1.0, or has `Connection: close`, or its version is not 1.0/1.1.
     That holds when the failure occurred while parsing the request line (the decoder substitutes a synthetic `HTTP/1.0 GET /bad-request`).
   - **It does NOT close when the failure occurs after the request line parsed OK** (any header failure: `TooLongHttpHeaderException`, invalid
     header name/value, conflicting `Content-Length`, ...), *and* the already-parsed request line is `HTTP/1.1` *and* no `Connection: close`
     header was parsed before the failure point. Then ES sends `HTTP/1.1 400` and keeps the TCP connection open. The decoder is in `BAD_MESSAGE`
     and discards all further input forever, so the connection is a zombie that never answers again (until the client closes, or `http.read_timeout`
     fires, which is disabled by default).
   - **An invalid *chunk* (bad chunk size, bad chunk terminator, bad trailer) produces no 400 at all.** ES never inspects `decoderResult()` on
     `HttpContent` (the only checks are on `HttpRequest`: `N4/Netty4HttpPipeliningHandler.java:127`, `Netty4HttpContentSizeHandler.java:101`,
     `Netty4EmptyChunkHandler.java:27`). The failed chunk is a `DefaultLastHttpContent(EMPTY)` (`HttpObjectDecoder.java:766-778`) and is consumed as
     the normal last chunk, so the request is dispatched with a silently truncated body and gets whatever response the REST handler produces.
     Then the decoder is in `BAD_MESSAGE` for the rest of the connection (zombie, as above).
3. **Candidate divergences for A5** (all relative to RFC 9112 section 2.2 para 9 / section 6.3 etc.): the no-close-on-1.1-header-failure case, the
   invalid-chunk-not-rejected case, the missing `Connection: close` header, the zombie connection, and oversize-chunk duplicate 413 (section 1.7).

## 1. A3: the handler chain

### 1.1 Order of the pipeline

Built in `Netty4HttpServerTransport.HttpChannelHandler.initChannel` (`N4/Netty4HttpServerTransport.java:329-509`). Inbound goes head to tail
(top to bottom below); outbound goes tail to head.

| # | name | handler | condition | line |
|---|------|---------|-----------|------|
| 0 | `accept_channel_handler` | `AcceptChannelHandler` | only if an `acceptChannelPredicate` was supplied (security/IP filtering plugin) | 335-345 |
| 1-3 | `initial-tls-handshake-throttle`, `ssl`, `initial-tls-handshake-completion-watcher` | `SslHandler` etc. | only if `tlsConfig.isTLSEnabled()` (throttle pair only if the throttle manager is enabled) | 346-370 |
| 4 | `chunked_writer` | `Netty4WriteThrottlingHandler` | always | 372-376 |
| 5 | `byte_buf_sizer` | `NettyByteBufSizer` | always | 377 |
| 6 | `read_timeout` | Netty `ReadTimeoutHandler` | only if `http.read_timeout > 0` (default 0, so absent) | 378-380 |
| 7 | `decoder` | `HttpRequestDecoder(maxInitialLine, maxHeader, maxChunk)`, composite cumulator | always; anonymous subclass wrapping the message as auth-context message if a validator is present | 381-401 |
| 8 | (unnamed) | `MissingReadDetector` | only with `-ea` (`Assertions.ENABLED`) | 404-408 |
| 9 | `header_validator` | `Netty4HttpHeaderValidator` via `HttpHeadersAuthenticatorUtils` | only if `httpValidator != null` (security plugin) | 410-424 |
| 10 | `decoder_flow_control` | `Netty4HttpFlowControlHandler` | always | 428 |
| 11 | `decoder_compress` | `HttpContentDecompressor` (subclass: skips snappy for `/_prometheus*`) | always | 430-450 |
| 12 | `encoder` | `HttpResponseEncoder` (subclass `isContentAlwaysEmpty`) | always | 451-461 |
| 13 | (unnamed) | `Netty4HttpContentSizeHandler(maxContentLength)` | always | 462 |
| 14 | `encoder_compress` | `HttpContentCompressor` (gzip, deflate; threshold 0) | only if `http.compression` (**default true**) | 464-487 |
| 15 | (unnamed) | `Netty4LeakDetectionHandler` | only if `ResourceLeakDetector.isEnabled()` | 488-490 |
| 16 | (unnamed) | `Netty4EmptyChunkHandler` | always | 491 |
| 17 | `decoder_compress_flow_control` | `Netty4HttpFlowControlHandler` (2nd instance) | always | 494 |
| 18 | `pipelining` | `Netty4HttpPipeliningHandler(pipeliningMaxEvents, ..., scheme)` | always | 495-504 |

Initialisation details:
- `ch.config().setAutoRead(false)` (L331): every read is explicit, driven by handlers calling `ctx.read()`; the first read is at L508.
- Server channel options are in `startInternal` (L177-252); the child options are `TCP_NODELAY`, `SO_KEEPALIVE` and so on (not behaviourally relevant).
- The `Netty4HttpChannel` wrapper is stored in channel attribute `HTTP_CHANNEL_KEY` (L333-334); `serverAcceptedChannel` registers it with the transport (L505).
- The tail has no `exceptionCaught` handler other than the pipelining handler (section 1.2, #18).

### 1.2 Per-handler summary (inputs, outputs, ways to write a response or close)

**Handlers 1-3 (TLS) and 0 (accept filter).** Out of scope (profile P0). Noted: a plaintext request on a TLS port is closed without a response
(`Netty4HttpServerTransport.onException` L280-282).

**#4 `Netty4WriteThrottlingHandler`** (`N4T/Netty4WriteThrottlingHandler.java:40`). Outbound only. It splits large `ByteBuf` writes into
chunks of at most `MAX_BYTES_PER_WRITE` = 256 KiB (L42, 55-110, 191). It writes no response of its own and never closes. Not behaviour-relevant for syntax checks.

**#5 `NettyByteBufSizer`** (`N4T/NettyByteBufSizer.java:18`). Inbound `ByteBuf` capacity trimming. No response or close.

**#6 `ReadTimeoutHandler`** (only when `http.read_timeout > 0`; Netty `handler/.../timeout/ReadTimeoutHandler.java:88-102`, `IdleStateHandler.java:284-299`).
- It sits *before* the decoder, so it sees raw bytes. The timer is reset by every `channelRead`/`channelReadComplete`, i.e. it measures time without
  receiving bytes, not time per request. With auto-read off, a quiet period caused by ES not calling `read()` also counts.
- On expiry: `ctx.fireExceptionCaught(ReadTimeoutException.INSTANCE)` then `ctx.close()` (L96-101). It never writes a response.
- The exception reaches the pipelining handler's `exceptionCaught` (`N4/Netty4HttpPipeliningHandler.java:506-517`), then `Netty4HttpServerTransport.onException`
  (L274-297, which wraps it as `HttpReadTimeoutException`, L292-293), then `AbstractHttpServerTransport.onException` (`H/...:420-449`), whose `finally`
  calls `CloseableChannel.closeChannel(channel)` (L447). The close is therefore performed twice, harmlessly.
- Outcome: **no response, close**, with any queued/in-flight pipelined responses lost (`failQueuedWrites`, `Netty4HttpPipeliningHandler.java:471-486`).
- Under P0 the timeout is disabled, so there is **no time-based behaviour**; C3 ("no premature answer") is then trivially satisfied by the timer side.

**#7 `HttpRequestDecoder`** (Netty; details in `IMPLEMENTATION_NOTES.md`). Input: bytes. Output: `HttpRequest`, then `HttpContent`... then `LastHttpContent`, per
request. Never writes. Never closes. On failure it emits one failed message and enters `BAD_MESSAGE` (`HttpObjectDecoder.java:739-754, 766-778`).
- In `BAD_MESSAGE` all subsequent bytes are skipped: `buffer.skipBytes(buffer.readableBytes())` with the comment "Keep discarding until disconnection" (L553-557).
- Failed *request*: `invalidMessage(message, buffer, e)` (L739-754). If `message == null` (failure during request-line parse, or in `createMessage`, e.g. unknown version or
  invalid method) it substitutes `createInvalidMessage()` = `DefaultFullHttpRequest(HTTP_1_0, GET, "/bad-request", ...)` (`HttpRequestDecoder.java:377-381`).
  Otherwise the partially built `DefaultHttpRequest` (real version, method, URI, headers parsed so far) is used. Failure sites: L389-392 (initial line),
  L441-443 (headers or post-header checks), L596-597 (EOF while in `READ_HEADER`, `PrematureChannelClosureException`).
- Failed *chunk*: `invalidChunk` (L766-778), sites L503-505, L536, L549-551.

**#8 `MissingReadDetector`** (`N4/MissingReadDetector.java`). Assertion-only; no response/close.

**#9 `Netty4HttpHeaderValidator`** (out of scope under P0). `N4/Netty4HttpHeaderValidator.java`: passes decoder failures straight through (L52-53, 82-84); on validation failure
it sets `DecoderResult.failure(e)` on a *valid* request and drops its content (L117-125). The response is then produced by the same bad-request path (`dispatchBadRequest`, which
maps `HttpHeadersValidationException` to the cause's own status, `R/RestController.java:456-457`), with the same connection-keep/close rule. It never closes directly.

**#10 and #17 `Netty4HttpFlowControlHandler`** (`N4/Netty4HttpFlowControlHandler.java:30-97`). Queues inbound `HttpObject`s and releases one per `read()` on a fresh event-loop task.
It never writes or closes. It releases queued messages on `channelInactive`/removal (L59-67). It forwards failed messages like any other message.

**#11 `HttpContentDecompressor`** (Netty `HttpContentDecoder.java:70-130`). Inbound: for each `HttpMessage` it picks the decoder from `Content-Encoding`, else the first
`Transfer-Encoding` token (L23-40 of the viewed block, i.e. source L92-107). If an unsupported encoding it passes the body through undecoded. It **preserves the failure `DecoderResult` of a last chunk**
(`ComposedLastHttpContent(headers, lastDecoderResult)`, L118-126), so a failed final chunk still reaches ES, which then ignores it. A `FullHttpRequest` (synthetic invalid message) with no decoder is forwarded
as-is (L42-48). A decompression failure (corrupt gzip body) throws `DecompressionException` out of `decode`, so it reaches the pipelining handler's `exceptionCaught` and the connection is closed with no response
(`Netty4HttpServerTransport.onException` falls to `AbstractHttpServerTransport.onException`, `closeChannel`). This is a body-content (not syntax) failure.

**#12 `HttpResponseEncoder`** (Netty). Outbound: `HttpResponse`/`HttpContent` to bytes. The encoder adds no `Connection` header. `isContentAlwaysEmpty` override at L453-461 (chunked HEAD responses). It never closes.

**#13 `Netty4HttpContentSizeHandler`** (`N4/Netty4HttpContentSizeHandler.java:58-150`). Inbound `HttpObject`. The only ES handler that **writes responses itself and bypasses the pipelining handler**
(its `ctx.writeAndFlush` goes outbound from its own position: through #12 (`encoder`) and onward to the head, never through #14 or #18).
- Constants: `CONTINUE` (`100`, L61-65), `EXPECTATION_FAILED_CLOSE` (`417`, `Content-Length: 0`, `Connection: close`, L66-72), `TOO_LARGE_CLOSE` (`413`, `Content-Length: 0`, `Connection: close`, L73-79). All are `HTTP/1.1`.
- `handleRequest` (L99-132): sets `ignoreContent = true` (L100). A failed request is forwarded untouched (L101-104). `Expect` is read with `headers().get` (first value only, L106).
  Absent: continue. `100-continue` (case-insensitive equals): `isContinueExpected`. Anything else: 417 + `addListener(CLOSE)` + `ctx.read()`, request dropped (L113-115).
  Oversize check is `HttpUtil.getContentLength(request, -1) > maxContentLength` (L119): if true, 413 + close + `ctx.read()` and the request dropped (L121-122); content stays ignored.
  Otherwise `ignoreContent = false`, count reset, `100 Continue` written if expected (L127), and `Expect` header removed from the forwarded request (L128).
- `handleContent` (L134-148): when `ignoreContent`, release and `ctx.read()`. Else add `readableBytes` to the running count; if `> maxContentLength` (chunked or lying body), release, write 413 + close, `ctx.read()` (L140-143).
  **`ignoreContent` is not set to true after this**, so every later chunk that arrives before the close takes effect triggers another 413 write (section 1.7).
- Responses written here are `Connection: close` **and** the channel is closed via `ChannelFutureListener.CLOSE` after the write completes: a *real* close with the header. Out of order relative to responses still pending in the pipelining handler for earlier pipelined requests.
- The request is not forwarded, so `readSequence` is not advanced (no sequence number for it).

**#14 `HttpContentCompressor`** (only with `http.compression`, default true). Outbound: compresses response bodies when the request's `Accept-Encoding` selected gzip/deflate; the `ChunkedZipResponse` content type is skipped (L480). It records `Accept-Encoding` per inbound request. It writes no responses and never closes. Since #13 is below it
(closer to the head), 100/413/417 responses never go through it.

**#15 `Netty4LeakDetectionHandler`**. Debug only.

**#16 `Netty4EmptyChunkHandler`** (`N4/Netty4EmptyChunkHandler.java:19-49`). For a successfully decoded *chunked* request it holds the request until the first content arrives (`ctx.read()` L29); if that first content is an empty `LastHttpContent` it clears `Transfer-Encoding: chunked` (L37-39) and forwards request then content. A failed request, or a non-chunked one, is forwarded directly (L30-33). No response or close.

**#18 `Netty4HttpPipeliningHandler`** (`N4/Netty4HttpPipeliningHandler.java`).
- Inbound `channelRead` (L110-155):
  - A failed `HttpRequest`: builds `Netty4HttpRequest(readSequence++, request, nonError, scheme)` (L127-137), with the cause cast to `Exception` (an `Error` is wrapped in `Exception`, L130-134). No body stream; `shouldRead` stays `true`, so `ctx.channel().eventLoop().execute(ctx::read)` is scheduled in `finally` (L148-150).
  - A successful `HttpRequest`: creates a `Netty4HttpRequestBodyStream`, `readSequence++`, `shouldRead = false` (L138-143), and the body-stream pulls the next chunk with `read()`.
  - `HttpContent`: handed to `currentRequestStream.handleNettyContent` (L147-148). `decoderResult` of the content is **never examined**.
  - `finally`: a `LastHttpContent` clears `currentRequestStream` (L145-146).
  - `handlePipelinedRequest` (L158-173) calls `serverTransport.incomingRequest(request, channel)`.
- Outbound `write` (L175-188): the message must be a `Netty4HttpResponse` (assert). If its sequence equals `writeSequence` it is written (and queued ones that became ready are drained), else it is held in `outboundHoldingQueue`.
  `enqueuePipelinedResponse` (L190-205): **if the holding queue has >= `maxEventsHeld` entries (`http.pipelining.max_events`, 10000) it closes the channel (L199) and fails the promise**, with no response.
- Full responses: `doWriteFullResponse` (L229-236) writes directly (or splits above ~`SPLIT_THRESHOLD`) and increments `writeSequence`. Chunked responses: `doWriteChunkedResponse`/`doWriteChunkedContinuation` (L238-278).
  Chunking failures (`handleChunkingFailure`, L452-460) and continuation failures (L328-335) **close the channel** (L332, L465) after logging.
- Close-related: `channelInactive` flushes/fails queued writes (L387-390, 471-486); `userEventTriggered` closes on a successful TLS `close_notify` (L519-525, TLS only); `exceptionCaught` L506-517 routes to the transport, which closes.
- **It does not itself close after a response**: keep-alive handling is entirely upstream in `DefaultRestChannel` (section 2.4).

### 1.3 Traced path of a decoder-failed request (to bytes on the wire)

Step numbers refer to the order of events. "Failed request" means an `HttpRequest` with `decoderResult().isFailure()`.

1. **Decoder** emits the failed message (`HttpObjectDecoder.java:389-392`, `441-443`, `596-597`) and sets state `BAD_MESSAGE` (L740). Case `message == null`: a `DefaultFullHttpRequest(HTTP/1.0, GET, "/bad-request")` with failure result (L748-751).
   Case `message != null`: the partial `DefaultHttpRequest`, failure result set at L751. Its decoder-result replaces any success result set at `readHeaders` L~818 when the throw happened later.
2. **(#7 to #9 to #10)**: flow control (queues, releases one message per `read()`).
3. **#11 `HttpContentDecompressor`**: for an `HttpMessage` it runs `cleanup()`, chooses a decoder from `Content-Encoding`/`Transfer-Encoding` of the (partial) headers. For a `FullHttpRequest` with no decoder: `ctx.fireChannelRead(message)` (`HttpContentDecoder.java:42-48`). For a partial message with a content-decoder (e.g. `Content-Encoding: gzip` already parsed) it forwards a header copy preserving the failure (L78-92).
4. **#13 `Netty4HttpContentSizeHandler.handleRequest`**: `ignoreContent = true`, failure is detected, `ctx.fireChannelRead(request)`, return (`Netty4HttpContentSizeHandler.java:100-104`). **No `Expect` or length check, no write.**
5. **#14 `HttpContentCompressor`** (default on): records the `Accept-Encoding` of the partial headers; a failed request with `Accept-Encoding: gzip` already parsed will get its 400 body gzip-compressed (threshold 0).
6. **#16 `Netty4EmptyChunkHandler`**: `decoderResult().isSuccess()` is false, so `currentRequest = null; ctx.fireChannelRead(request)` (L26-33).
7. **#17 flow control** then **#18 `Netty4HttpPipeliningHandler.channelRead`** (L110-155): builds `Netty4HttpRequest(readSequence++, request, exception, scheme)` (L127-137, constructor `N4/Netty4HttpRequest.java:51-76`).
   - The constructor takes headers as a map view (L71) and `new QueryStringDecoder(nettyRequest.uri())` (L74, lazy and lenient: no failure here).
   - Body is `HttpBody.empty()` (L52). `hasContent` is computed from `Transfer-Encoding`/`Content-Length` of the partial headers (L78-80).
   - `shouldRead` stays true so the next `read()` is scheduled (L148-150). The decoder is already discarding.
8. `handlePipelinedRequest` (L158-173) to `AbstractHttpServerTransport.incomingRequest(httpRequest, httpChannel)` (`H/AbstractHttpServerTransport.java:483-519`).
   `httpClientStatsTracker.updateClientStats` first (L484); `trackingChannel` missing means the channel is already closed (release, log, return, L490-499); else `trackingChannel.incomingRequest()` then
   `handleIncomingRequest(httpRequest, trackingChannel, httpRequest.getInboundException())` (L501-502).
9. `handleIncomingRequest` (L546-623): the CORS early-response is skipped because `exception != null` (L547-554). `badRequestCause = exception` (L556).
   `RestRequest.request(parserConfig, httpRequest, httpChannel)` (L569; `R/RestRequest.java:106-122`): may throw `BadParameterException` (bad `?` query encoding in the partial URI, L573-576) or `MediaTypeHeaderException`
   (bad `Accept`/`Content-Type`, L570-572), each of which is suppressed into `badRequestCause` and the request rebuilt without the offending part. The status stays 400.
   Then `new DefaultRestChannel(...)` (L593-603; an `IllegalArgumentException` from `filter_path`/`human`/`pretty` parsing triggers the rebuild at L604-618).
10. `dispatchRequest(restRequest, channel, badRequestCause)` (L622, impl L522-542): `badRequestCause != null`, so `dispatcher.dispatchBadRequest(channel, threadContext, badRequestCause)` (L526).
    The dispatcher is `RestController` (via `RestController` implementing `HttpServerTransport.Dispatcher`).
11. `RestController.dispatchBadRequest` (`R/RestController.java:443-470`): adds the `X-elastic-product` response header (L444); `HttpHeadersValidationException` goes to `sendFailure` with the cause's status (L456-457), **otherwise
    `channel.sendResponse(new RestResponse(channel, BAD_REQUEST, e))` (L459)**. An `IOException` while building the response falls back to a `500` with an empty text body (L462-468).
12. `RestResponse(channel, BAD_REQUEST, e)` (`R/RestResponse.java:158-198`): body `{"error":{"root_cause":[...],"type":"<snake_case simple class name>","reason":"<message>"},"status":400}` (`build`, L222-233;
    `ElasticsearchException.generateFailureXContent`, `ElasticsearchException.java:753-800`). With `http.detailed_errors.enabled=false` it is `{"error":{"type","reason"},"status":400}`. The `type` is e.g. `too_long_http_line_exception`,
    `decoder_exception`, `illegal_argument_exception`, per `getExceptionName` (L888-892). The media type is JSON unless the request's `Accept` selects another.
13. `DefaultRestChannel.sendResponse` (`H/DefaultRestChannel.java:96-212`): `httpRequest.release()` (L98).
    - **L101-102: `if (HttpUtils.shouldCloseConnection(httpRequest)) toClose.add(() -> CloseableChannel.closeChannel(httpChannel))`**, executed when the response listener is released (L190, `ActionListener.releasing(Releasables.wrap(toClose))`).
    - Response creation: `httpRequest.createResponse(status, content)` is `new Netty4FullHttpResponse(sequence, nettyRequest.protocolVersion(), status, content)` (`N4/Netty4HttpRequest.java:169-172`): **the status line version is the request's version**
      (so `HTTP/1.0` for the synthetic message).
    - Headers added: CORS (L156, a no-op for failed requests unless CORS is enabled), `X-Opaque-Id` echo (L158-161), custom headers and thread-context response headers (L164-165: e.g. `X-elastic-product: Elasticsearch`, any `Warning`), `Date` (L167),
      `Elastic-Cluster-Name` only if enabled (L172-176), `Content-Type` (L179), `Content-Length` (L180-183), `Set-Cookie` only if `http.reset_cookies` (L188, L234-243). **No `Connection` header is added.**
    - HEAD handling: `isHeadRequest` is derived from `request.method()`; the body is suppressed for HEAD (L113-119, 144). An unparsable method yields `IllegalArgumentException`, caught at L116.
14. `httpChannel.sendResponse(httpResponse, listener)` (L201): `RequestTrackingHttpChannel.sendResponse` (`H/AbstractHttpServerTransport.java:724-735`) asserts no `connection` header is set (L725), adds `Connection: close` only if `closeWhenIdle` (shutdown, L726-730),
    then calls `Netty4HttpChannel.sendResponse` (`N4/Netty4HttpChannel.java:36-38`) = `Netty4Utils.safeWriteAndFlush(channel, response, listener)` (`N4T/Netty4Utils.java:172-191`): `channel.writeAndFlush(message, promise)`.
15. **Outbound**: tail to head: `pipelining.write` (sequence check, `Netty4HttpPipeliningHandler.java:175-188`), then `decoder_compress_flow_control` (inbound-only effect), `encoder_compress` (if on), `encoder` `HttpResponseEncoder` (serialises status line, headers, `Content-Length` body), `chunked_writer` (splits at 256 KiB), socket.
16. **Close**: when the write promise completes (success **or** failure), `ActionListener.releasing` closes the `toClose` releasables in list order; the first (if added) is `CloseableChannel.closeChannel(httpChannel)` (`common/network/CloseableChannel.java:60-62`) to
    `RequestTrackingHttpChannel.close()` (`H/...:701-711`) to `Netty4HttpChannel.close()` (L69-71) = `channel.close()`.

### 1.4 Answers to the specific questions

**(1) Status and body.** Always `400` from `RestController.dispatchBadRequest` (L459), except (a) `HttpHeadersValidationException` (security validator; out of scope), (b) an `IOException` while rendering, which gives `500` with an empty text body (L462-468), and (c) a failed chunk, which yields no
decoder-originated response at all (section 0, point 2). Content-Type is JSON (or per `Accept`); `Content-Length` is set; `Date` and `X-elastic-product` are present. Body shape as in step 12. Note the status text comes from Netty's `HttpResponseStatus` for the numeric code.

**(2) `Connection: close` and the real close.**
- *Header:* the 400 carries **no** `Connection` header, in any case (only the shutdown path and the 413/417 constants add one).
- *Actual close:* `DefaultRestChannel.java:101-102` + `HttpUtils.shouldCloseConnection` (`H/HttpUtils.java:30-39`):
  ```
  http10 = request.protocolVersion() == HTTP_1_0
  close  = "close".equalsIgnoreCase(header("connection")) || (http10 && !"keep-alive".equalsIgnoreCase(header("connection")))
  on any Exception (e.g. protocolVersion() throws for a version other than 1.0/1.1): close = true
  ```
  `Netty4HttpRequest.protocolVersion()` (`N4/Netty4HttpRequest.java:141-149`) throws `IllegalArgumentException` for any version other than HTTP/1.0 and HTTP/1.1, so those are always closed.
- *Who closes:* ES (`DefaultRestChannel` via `CloseableChannel.closeChannel`), after the write completes. Netty codec/handlers do not.
- *Close happens* for: synthetic invalid message (`HTTP/1.0 GET /bad-request` carries no `Connection` header, `http10 && not keep-alive` is true): i.e. every failure before the request line is complete and valid (TooLongHttpLineException, malformed request line,
  unknown/invalid version, invalid method, and EOF in `READ_INITIAL`... caveat in Open question 3).
  Also whenever the partial message has `Connection: close` or is HTTP/1.0 (non-keep-alive).
- *Close does NOT happen* when `message != null`, version `HTTP/1.1`, and no `Connection: close` was among the headers parsed before the failure (e.g. `GET / HTTP/1.1\r\nHost: a\r\nBad Header\r\n\r\n`). Also for HTTP/1.0 with `Connection: keep-alive`.
  Plus, subsequently, **the connection stays open but unusable**: every later byte is discarded by the decoder in `BAD_MESSAGE` (the channel is not dead: it is open, and later requests get no answer). ES never re-synchronises. A client sees a `400` and then silence; the only closers are the client, `http.read_timeout` (default off), TCP keep-alive/peer reset, or node shutdown (`closeWhenIdle`).
- *Other conditions where the close may not occur even when decided:* the close is attached to the write promise, so it is skipped only if the response is never written. Possible when: the channel closed already (fine), the `ClosedChannelException` path (fine), or the response could not be created: `Releasables.close(toClose)`
  runs in `finally` if `success == false` (L204-210) and *does* close, which is good. If `dispatchBadRequest` itself throws (not `IOException`), `AbstractHttpServerTransport.dispatchRequest` does not catch it on the `badRequestCause != null` path (L525-527); it propagates through `incomingRequest` to
  `Netty4HttpPipeliningHandler.channelRead`'s caller (`exceptionCaught` L506-517, close). Hence close, without response.
- *Order relative to earlier pipelined responses:* the 400 is held (`outboundHoldingQueue`) until all earlier sequence numbers are written, and the close fires only after the 400 is written, so earlier responses are delivered first. The exceptions are in 1.7.

**(3) Bytes after the bad request.**
- Decoder: all remaining and future bytes on that connection are dropped (L553-557); no further requests are parsed, so no further requests or responses (until close).
- Earlier pipelined requests that were already fully decoded keep executing; their responses are written in order, then the 400 (sequence order), then the close if decided. Their requests are unaffected by the failure.
- If an *earlier request's body was still being streamed* when the failure hit (failure inside its chunked body: invalid chunk), the failed `LastHttpContent` terminates that request's body (section 0, point 2): the request is processed as complete, and **no 400 is produced**: the error is swallowed.
- If the close is decided and happens while earlier responses are still in flight on the same channel, those responses are not guaranteed: `failQueuedWrites`/`ClosedChannelException` (L471-486). But since the close is triggered by the 400's write completing, and the 400 waits for earlier sequences, earlier *responses* are already written, except for chunked/streaming ones that complete asynchronously (they hold `writeSequence`, so the 400 still waits).

**(4) Keep-alive/close in general.**
- Only `HttpUtils.shouldCloseConnection` (L30-39) decides, used by `DefaultRestChannel.sendResponse` (L101-102) for all REST responses and by `AbstractHttpServerTransport.earlyResponseListener` (L647-653, CORS preflight early responses, out of scope). It consults only the **request**: `Connection: close` (case-insensitive *equality*, so `Connection: keep-alive, close` or `Close , TE` does not match;
  an absent header or a list is not tokenised), HTTP/1.0 without exactly `keep-alive`, or an unparsable version. `Connection` is `httpRequest.header(CONNECTION)` (single value; with multiple `Connection` headers presumably the first, see Open question 2).
- The response never gets a `Connection: close` header (except at shutdown). RFC 9112 section 9.6 says a server that intends to close the connection after a response SHOULD send `Connection: close` in that response (check the exact level in `REQUIREMENTS.md`). Flag for A5.
- HTTP/1.0 request keep-alive: the response is sent as `HTTP/1.0` and, with `Connection: keep-alive` on the request, the connection stays open; ES **does not** add `Connection: keep-alive` to the response.
- Shutdown: `RequestTrackingHttpChannel.closeWhenIdle` sets `Connection: close` on every subsequent response (L726-730) and closes when the in-flight count reaches 0 (`closeOnce`, L669, L705-711). Out of scope under P0 except as environment behaviour ("node does not shut down during the trace").
- Close on responses whose version is HTTP/1.0 when the *request* was 1.1 does not arise: the response version equals the request version.
- Idle close: none besides `http.read_timeout`.

**(5) Read timeout, Expect, oversize.**
- Read timeout: section 1.2 #6: close, no response; default disabled.
- `Expect: 100-continue`: `100 Continue` written directly by `ctx.writeAndFlush(CONTINUE.retainedDuplicate())` (L127), `Expect` header stripped (L128). The 100 is written **even if the request has no body**, and for HTTP/1.0 requests (RFC 9110 section 10.1.1 says a server MUST NOT send 100 to HTTP/1.0 clients). Out-of-order relative to pipelined responses (bypasses the pipelining handler).
- `Expect` other than `100-continue` (also a list like `100-continue, foo`; also an empty value): `417` + `Connection: close` + `Content-Length: 0` (L66-72) + `ChannelFutureListener.CLOSE` (L113). Request not forwarded. **A real close with a header**, but the close can truncate pipelined earlier responses (they bypass nothing: the 417 jumps the queue).
- Declared oversize (`Content-Length > http.max_content_length`): `413`, `Connection: close`, `Content-Length: 0`, close after write (L119-122). Request not forwarded. Hence the body is ignored, but `ctx.read()` continues, so the connection could still read more requests until the close lands.
- Actual oversize (chunked or fewer declared bytes than sent): checked per content piece (L139-143), 413 + close. A repeated write is possible (section 1.7).
- Note the ContentSizeHandler does **no syntax validation**: `HttpUtil.getContentLength(request, -1)` parses leniently/falls back to -1 if unparsable; those cases were already rejected by the decoder (list/sign handled in decoder notes).
- A Content-Length exactly equal to `maxContentLength` passes (`>` comparison).

**(6) REST-layer syntax errors.** All go through `AbstractHttpServerTransport.handleIncomingRequest`, then `DefaultRestChannel.sendResponse`, so they **follow the same keep-alive rule: they do NOT close an HTTP/1.1 connection** that lacks `Connection: close`.
- Bad percent-encoding in the **query string**: `RequestParams.fromUri` throws `IllegalArgumentException` (`RestUtils.decode`, `R/RestUtils.java:150-200`; `R/RequestParams.java:90-93` for `fromQueryString`), mapped to `BadParameterException` (`R/RestRequest.java:108-111`), caught at `AbstractHttpServerTransport.java:573-576`;
  the request is rebuilt `requestWithoutParameters` (L575) and dispatched as bad request: **400**, JSON body with the decode message, keep-alive.
- Bad percent-encoding in the **path** (decoded when a path wildcard matches; `PathTrie` decoder `RestUtils.decodeComponent`, `common/path/PathTrie.java:263`): the `IllegalArgumentException` propagates in `tryAllHandlers` and is caught by `catch (IllegalArgumentException e)` at `R/RestController.java:750-755`,
  which calls `handleUnsupportedHttpMethod(...)`, producing **405 Method Not Allowed** (with the decode message, possibly an `Allow` header) rather than 400. Unmatched paths give 400 (`handleBadRequest`, L859-870) or 404, per the handler.
  Same keep-alive rule. A divergence to review in A5 if a requirement maps bad URI syntax to 400.
- Invalid `Content-Type`/`Accept` syntax, multiple values, or empty value (`parseHeaderWithMediaType`, `R/RestRequest.java:183-198`) or an invalid compat header combination: `MediaTypeHeaderException` (L137-151), caught at `AbstractHttpServerTransport.java:570-572`; the header is stripped and the request is dispatched as bad: **400**, keep-alive.
- A syntactically valid but unsupported `Content-Type` for a request with a body: **406 Not Acceptable** (`sendContentTypeErrorMessage`, `R/RestController.java:700-709`, call L547). Out of the 4xx-and-close family; a REST-level semantic error.
- Bad `filter_path`/`human`/`pretty` parameter: 400 via the channel-construction fallback (`AbstractHttpServerTransport.java:604-618`). `error_trace=true` with detailed errors off: 400 (`R/RestController.java:711-719, 762-766`).
- Unknown/unsupported method token that Netty accepted (`HttpMethod.valueOf` accepts any token): `request.method()` throws `IllegalArgumentException` (`translateRequestMethod`, `N4/Netty4HttpRequest.java:188-218`), so `tryAllHandlers` returns **405** (L750-755) without closing.
- No REST-layer path closes the connection by itself, except by the rule in (2).

### 1.5 Responses that ES can emit (catalogue)

| origin | status | headers of note | closes? | file:line |
|---|---|---|---|---|
| decoder failure (request message) | 400 | no `Connection` header; version = request's (1.0 for synthetic) | iff `shouldCloseConnection(partial request)` | `R/RestController.java:459`; `H/DefaultRestChannel.java:101` |
| decoder failure (chunk) | none | n/a | no (zombie) | `N4/Netty4HttpPipeliningHandler.java:147-148` |
| `Expect` not `100-continue` | 417 | `Connection: close`, `Content-Length: 0` | yes (`CLOSE` listener) | `N4/Netty4HttpContentSizeHandler.java:66-72, 113` |
| declared or actual oversize | 413 | `Connection: close`, `Content-Length: 0` | yes | L73-79, 121, 142 |
| `Expect: 100-continue` accepted | 100 (interim) | none | no | L61-65, 127 |
| REST handler results / REST-level errors | any | per `DefaultRestChannel` | iff request says close | `H/DefaultRestChannel.java:96-212` |
| pipelining queue overflow | none | n/a | yes (`ctx.channel().close()`) | `N4/Netty4HttpPipeliningHandler.java:198-200` |
| read timeout | none | n/a | yes | section 1.2 #6 |
| decompression error | none | n/a | yes (via `onException`) | section 1.2 #11 |
| other pipeline exception | none | n/a | yes (`onException`) | `H/AbstractHttpServerTransport.java:420-449` |
| shutdown (`closeWhenIdle`) | any | adds `Connection: close` | after in-flight done | `H/AbstractHttpServerTransport.java:726-730` |

### 1.6 Interaction/ordering notes

- 100/413/417 bypass the pipelining handler's sequence numbering. With pipelined requests R1 (in flight, async) then R2 (`Expect: foo`), the 417 for R2 is written immediately, before R1's response, i.e. out of order (RFC 9112 section 9.3.2: responses in request order), then the close drops R1's response.
- Netty4HttpContentSizeHandler does not call `ctx.read()` after forwarding a request; reads are driven downstream (body stream `next()`, or `ctx.read()` scheduled at the pipelining handler for failed requests).
- Decoder failure at EOF: if the peer closes while in `READ_HEADER`, `decodeLast` emits a failed message with `PrematureChannelClosureException` (`HttpObjectDecoder.java:593-598`). ES handles it as any failed request and tries to answer 400 on an inactive channel; the write fails with `ClosedChannelException`; harmless.

### 1.7 Suspected issues noticed on the way (for A5)

- **S1** No `Connection: close` on a 400 that is followed by a close (`H/DefaultRestChannel.java:101-102` vs. headers). RFC 9112 section 9.6.
- **S2** Header-phase decoder failure on an HTTP/1.1 request: 400 but no close; the connection then silently discards all input (`Netty4HttpPipeliningHandler.java:127-137`; `HttpObjectDecoder.java:553-557`; `H/HttpUtils.java:30-39`). RFC 9112 section 2.2 para 9 (and section 6.3).
- **S3** Invalid chunk (size/terminator/trailer) swallowed: dispatched as a normal truncated body, no 400, no close (`Netty4HttpPipeliningHandler.java:147-148`).
- **S4** `Netty4HttpContentSizeHandler.handleContent` does not set `ignoreContent` after the oversize 413 (L140-143): repeated 413s possible before the close.
- **S5** 100 Continue sent to HTTP/1.0 or when no body is declared (L126-129).
- **S6** 417/413/100 bypass pipelining order (section 1.6).
- **S7** A bad percent-escape in a matched path wildcard produces 405 rather than 400 (`R/RestController.java:750-755`).
- **S8** `shouldCloseConnection` compares the whole `Connection` header value with `close` (no token list parsing, multiple header lines).
- **S9** A decoder failure in a message with a `Content-Encoding`/`Accept-Encoding` header already parsed: the 400 may be compressed and the version is the parsed one; ensure the model carries these.

## 2. A4: environment settings

### 2.1 Settings that affect HTTP request/response handling

Defaults come from `H/HttpTransportSettings.java` unless noted. `HttpHandlingSettings.fromSettings` (`H/HttpHandlingSettings.java:38-50`) turns the byte-size settings into `int`s.

| setting | default | line | effect |
|---|---|---|---|
| `http.max_initial_line_length` | 4kb | 165-169 | decoder request-line limit: `TooLongHttpLineException` |
| `http.max_header_size` | 16kb | 149-153 | decoder total header block limit: `TooLongHttpHeaderException` |
| `http.max_chunk_size` | 8kb | 144-148 | max size of each emitted `HttpContent`; chunk-size lines are bounded by the initial-line limit in the decoder (see `IMPLEMENTATION_NOTES.md`) |
| `http.max_content_length` | 100mb (range 0..Integer.MAX) | 101-107 | `Netty4HttpContentSizeHandler` 413 (read at `H/AbstractHttpServerTransport.java:148`; also `H/HttpHandlingSettings.java:40`) |
| `http.read_timeout` | 0 (disabled; min 0) | 188-193 | `ReadTimeoutHandler` presence (`N4/Netty4HttpServerTransport.java:152, 378-380`) |
| `http.pipelining.max_events` | 10000 | 55-59 | limit on held out-of-order responses, then channel closed (`Netty4HttpPipeliningHandler.java:198-200`); also the compressor's max pipeline depth (L466-476) |
| `http.compression` | **true** | 71 | adds `encoder_compress` (`N4/Netty4HttpServerTransport.java:464-487`) |
| `http.compression_level` | 3 | 74 | gzip/deflate level (L465, 475-476) |
| `http.detailed_errors.enabled` | true | 96-100 | shape of error bodies (`AbstractRestChannel(request, detailedErrors)`, `H/DefaultRestChannel.java:79`; `ElasticsearchException.java:753-800`); `error_trace` rejection |
| `http.max_warning_header_count` | -1 (unbounded) | 154-159 | caps `Warning` response headers (thread-context response headers; affects response headers only) |
| `http.max_warning_header_size` | -1 | 160-164 | same, cumulative size |
| `http.reset_cookies` | false | 185 | `Set-Cookie` echo on responses (`H/DefaultRestChannel.java:234-243`) |
| `http.headers.cluster_name.enabled` | false | 66-70 | adds `Elastic-Cluster-Name` response header (`DefaultRestChannel.java:172-176`) |
| `http.cors.enabled` | false | 32 | CORS handler: preflight early responses and CORS response headers (`AbstractHttpServerTransport.java:548-553`; `DefaultRestChannel.java:156`); other `http.cors.*` (L33-55) only matter when enabled |
| `http.shutdown_grace_period` | 0 | 171-175 | graceful shutdown; `closeWhenIdle` adds `Connection: close` |
| `http.shutdown_poll_period` | 5m | 177-181 | same |
| `http.netty.receive_predictor_size` | 64kb | `N4T/Netty4Plugin.java:58-61` | read buffer size (`FixedRecvByteBufAllocator`, `N4/Netty4HttpServerTransport.java:156-157`): changes only input segmentation |
| `http.netty.max_composite_buffer_components` | derived from `http.max_content_length` / MTU (`Netty4Plugin.java:93-`) | L94 | buffer sizing only |
| `http.netty.worker_count` | 0 | `Netty4Plugin.java:53-57` | threads |
| `http.netty.tls_handshakes.*` | | `Netty4Plugin.java:154-170` | TLS only |
| `http.tcp.*` (`no_delay`, `keep_alive`, `keep_idle/interval/count`, `reuse_address`, send/receive buffer) | | `HttpTransportSettings.java:197-240` | socket options; no effect on HTTP framing |
| `http.host`/`bind_host`/`publish_host`/`port`/`publish_port` | | 75-95 | addressing |
| `http.tracer.include/exclude` | | 243-252 | request/response logging only |
| `http.client_stats.*` | | 254-270 | stats only |
| `http.max_protobuf_content_length`, `http.max_protobuf_expanded_content_length` | 8mb, 100mb | 108-143 | protobuf bodies (body-level, not HTTP syntax) |
| JVM property `es.unsafe.do_not_split_http_responses` | false | `Netty4HttpPipeliningHandler.java:207-219` | response splitting for compression |

Plugin-controlled, out of scope: `HttpValidator` (security plugin passes it, `Netty4HttpServerTransport.java:128, 410-424`); `TLSConfig` (`xpack.security.http.ssl.*`, `L346-370`); `AcceptChannelHandler.AcceptPredicate` (IP filtering, L335-345); `xpack.security` request authentication (REST filters).
The REST interceptor (`R/RestController.java:526-`, `RestInterceptor`) and `RestHandler` set are REST-layer environment (contracts).

Netty-side options that ES does *not* expose (fixed by the 3-argument decoder constructor; see `IMPLEMENTATION_NOTES.md`, "Decoder"): `validateHeaders`, strict-CRLF, duplicate-`Content-Length` handling, partial chunks, etc.

### 2.2 Proposed configuration profile P0 (assumed by the proofs)

- **Transport:** plain-text HTTP (no TLS, no `AcceptChannelHandler`, no `HttpValidator`/security plugin).
- **Settings:** every setting above at its default, **except where listed below**:
  - `http.read_timeout = 0` (default): no `ReadTimeoutHandler`, so no time-driven events.
  - `http.compression = true` (default): kept only as a stated *assumption*: the compressor is considered transparent for 4xx responses under the assumption that the request carries no `Accept-Encoding: gzip/deflate`
    (equivalently: treat response bodies as opaque and compare status line plus the headers `Connection`/`Content-Length` only). The alternative is `http.compression=false`; recommended to **model P0 with compression off** (one handler fewer) and record in the README that default ES enables it.
  - `http.cors.enabled = false`, `http.reset_cookies = false`, `http.headers.cluster_name.enabled = false`, `http.detailed_errors.enabled = true`, `http.max_warning_header_*` unbounded.
  - `http.max_initial_line_length = 4096`, `http.max_header_size = 16384`, `http.max_chunk_size = 8192`, `http.max_content_length = 104857600`, `http.pipelining.max_events = 10000`.
- **Environment assumptions:** no node shutdown during a trace (`closeWhenIdle` false); the peer sends bytes in arbitrary segmentation and never half-closes before the 4xx is sent (EOF handling is separate); the REST layer is a black box with contract (status in 1xx..5xx; adds no `Connection` header; closes only through `shouldCloseConnection`); the channel stays writable (no outbound back-pressure issues); the pipelining holding queue never reaches 10000.
- **Request model:** `Netty4HttpRequest` successes carry versions 1.0/1.1 only; other versions are decoder-accepted by Netty (open question 4) and ES closes them.

### 2.3 Behaviours explicitly OUT of scope under P0

- TLS (`SslHandler`, handshake throttle, plaintext-on-TLS-port close), the accept-channel filter, the security header validator (`Netty4HttpHeaderValidator`, `HttpHeadersValidationException`) and authentication.
- Response compression (`encoder_compress`) and request body decompression, including decompression failures (`DecompressionException` closes with no response).
- `http.read_timeout > 0` (no response, close), TCP keep-alive/socket options, graceful shutdown (`closeWhenIdle`).
- CORS preflight early responses, cookie reset, cluster-name header.
- REST-layer semantics: handler routing, 404/405/406 outcomes, content-type negotiation beyond syntax, API versioning/compat headers, serverless protections (`apiProtections`), `X-Opaque-Id`, tracing, stats.
- Chunked/streamed response production and its failure handling (`handleChunkingFailure`, continuations). Response framing is in scope only for the 4xx cases produced by the transport layer.
- Pipelining beyond the ordering rule; overflow past `http.pipelining.max_events`.
- Expect/417/413 are **in scope as part of the transport layer** (single handler, closed form), but out-of-order interactions with pipelined responses are marked as known deviations (S6).
- Netty4's `MissingReadDetector`, leak detection, buffer sizing and write throttling (implementation noise, not behaviour).

## 3. Open questions

1. **Exact decoder-result at failures after `readHeaders` success**: for post-header validation (Content-Length/Transfer-Encoding checks starting `HttpObjectDecoder.java:~815`), confirm the thrown path really reuses the partial `message` (line 442) and so keeps the parsed `Connection` header and version (expected yes, drives S2). Needs a pass of the decoder notes (A2).
2. **HTTP/1.1 vs close:** whether `Netty4HttpRequest.header("connection")` returns the first, joined or last header when several `Connection` lines are present (`getHttpHeadersAsMap` returns `getAll`; `RestRequest.header` / `HttpRequest.header` semantics should be read in `H/HttpRequest.java`).
3. **EOF in `READ_INITIAL`/`SKIP_INITIAL_LINE_CHARS`** (peer closes mid-request-line): `decodeLast` emits a failed message only for `READ_HEADER` (L593-598); before that nothing is emitted. Not checked fully (A2's job).
4. **Non-1.0/1.1 versions**: `HttpVersion.valueOf(text, strict=true)` (`HttpRequestDecoder.java:221`) accepts which texts? If it accepts e.g. `HTTP/1.2` or `HTTP/2.0`, `Netty4HttpRequest.protocolVersion()` throws, `createResponse` still uses the raw version in the status line (`Netty4HttpRequest.java:171`) and `shouldCloseConnection` closes. To confirm in A2.
5. **`Netty4HttpRequest` for failed messages with partial headers**: `HttpClientStatsTracker.updateClientStats` and `HttpTracer.maybeLogRequest` (`AbstractHttpServerTransport.java:484, 580`) could throw on odd partial requests (not read). Not expected to change the response.
6. **Whether the response write completes before `close()`** guarantees the 400's bytes reach the client (kernel buffering/RST on unread input): `close()` with unread input in the receive buffer can trigger a TCP RST that destroys the response at the client. The decoder keeps reading (auto-read off but `ctx.read()` is scheduled), but not necessarily draining everything. Not modelled by bytes-out semantics; flag as a TCP-level caveat in the proofs.
7. **`HttpContentCompressor` + failed request**: whether a failed `FullHttpRequest` (the synthetic message) causes issues in `HttpContentEncoder`'s accept-encoding queue (it only enqueues what it sees; the request is forwarded by #13, so it is seen); under P0 (compression off) this does not arise.
8. **`ctx.read()` after the 400 on a zombie connection**: reads continue and are discarded; confirm there is no timer (no, with `http.read_timeout=0`), so the zombie connection lives forever (S2).
9. **Pipelined failure while the previous request's body is still streaming**: with S3 the swallowed failure terminates that request's body, but we did not trace what the body handler does with a truncated body (REST-layer contract).
10. **Netty line numbers**: those quoted for `HttpObjectDecoder.java` come from the 4.1.142 checkout; the decoder notes file owns the authoritative values. ES line numbers are from `3087140d6f7a`.
