# Contracts: what the model assumes of the REST layer (v2)

v2 models requests up to the REST layer's front door and stops there. Responses, status codes, connection closing and `RestChannel` behaviour are NOT modelled.
The v1 contracts K-STATUS, K-NO-CONNECTION, K-ONCE, K-LIVENESS and K-PARSE are retired with the response model (git tag `http-v1-archive`, `isabelle/http/conformance/CONTRACTS.md`).

## The interface (ES_Model/ES_Handlers.thy, ES_Model/DESIGN.md)

* **Out (events the REST layer receives):** a dispatch (head: `AbstractHttpServerTransport.handleIncomingRequest`, called when the head object arrives; the body is streamed afterwards),
  body chunks, the body stream's last marker (`Netty4HttpRequestBodyStream.java:74-95`), a bad request (`dispatchBadRequest`, NOT a dispatch of a request), and `Es_altered`
  (content rewritten by the decompressor; excluded by P0).
* **In:** nothing. Responses are not part of any theorem.

## Contracts

| Id | Contract | Status |
|---|---|---|
| T2 (was K-EARLY) | The REST layer may answer a request before its body has been fully read. Environment assumption; no response is modelled, so no theorem depends on it, but "answered" must not be read as "complete". | assumed |
| K-CONTENT (revised) = ES-AF1 | The REST layer treats the body as complete when it sees the last marker. As shipped, a decoder failure in a chunk or trailer is also delivered as a last marker (`Netty4HttpRequestBodyStream.java:82`). Accepted assumption: ES is fixed to fail the in-flight request / body stream instead. | accepted assumed fix (ASSUMED_FIXES.md) |
| Dispatch granularity | A request is dispatched at the head; the body follows as chunks. The dispatched request is the head plus the streamed body, complete iff the last marker was delivered. `dispatch_safe`: head = edited profile head; delivered body = prefix of the profile body; last marker only for a complete body. | proved (`dispatch_safe`) |
| Q3 | Heads of in-progress or failed-body messages are dispatched before the failure is known; head soundness is proved only for complete messages. | documented gap |

Everything else the REST layer does (a request-line parse failure answered with 400, status ranges, `Connection` handling) is outside the model.
