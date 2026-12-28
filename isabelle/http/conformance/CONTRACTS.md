# Contracts: what the HTTP transport assumes of the REST layer

The REST layer (`RestController`, `RestHandler`s, `RestChannel`, and everything behind them) is a black box in the model. The transport model
(`Impl/Elasticsearch_Http_Pipeline_Handlers.thy`, `Impl/Elasticsearch_Http_Connection_Machine.thy`) interacts with it through these points only:

* **Out:** `Es_request_dispatched_to_rest seq request` (the request is handed to `RestController` via `dispatchRequest`) and
  `Es_request_content_to_rest seq object` (a content object of a streaming request body is handed to the REST layer).
* **In:** the environment event `Es_rest_response_ready seq response` of the pipeline (`Es_machine_rest_response_ready seq response` of the machine):
  the REST layer calls `RestChannel.sendResponse` for the request with sequence number `seq`.
* **Environment predicate:** `es_rest_request_parse_fails` (field of `es_pipeline_settings`): whether building the `RestRequest` / `DefaultRestChannel`
  of a dispatched request throws (`AbstractHttpServerTransport.java:568-618`); if so the transport dispatches a bad request instead.

A response of the REST layer is reduced to `es_rest_response` = status + body kind (`Es_body_empty | Es_body_error_json | Es_body_rest_content`).
The contracts below are what the conformance statements C1-C3 assume. They are not proved; they are the proof obligations on the REST layer
(for Elasticsearch: on the `rest` package and the actions behind it), and the places a later audit should look at first.

| Id | Contract | Isabelle | Enforced by |
|----|----------|----------|-------------|
| K-STATUS | The status of a REST response is a status code from 100 to 599 (`RestStatus`). Handling of a 1xx status as a *final* response is deferred: `DefaultRestChannel` would send it like any other status. | `es_rest_response_contract` (Pipeline_Handlers), used by `es_machine_enabled` | guard of the machine event |
| K-NO-CONNECTION | The REST layer neither adds a `Connection` header nor closes the channel. The connection is closed only by the transport, through `HttpUtils.shouldCloseConnection` (`H/HttpUtils.java:30-38`), `DefaultRestChannel` (`H/DefaultRestChannel.java:164-183`) and the pipelining handler. | the type `es_rest_response` has no header or close field; `es_default_rest_channel_send_response`, `es_http_utils_should_close_connection` | by construction of the model |
| K-ONCE | At most one response per dispatched request, and only for a request that is pending (dispatched and not yet answered). | `es_machine_enabled` (the sequence must be in `es_machine_pending_sequences`); answering removes the request from `es_ts_pending_channels` in `es_rest_response_ready` | guard of the machine event |
| K-LIVENESS | Every dispatched request whose body is complete is eventually answered. A request whose body is still streaming in may stay unanswered. | `es_machine_quiescent_state`, `es_machine_awaits_request_body`, hence `behaviour_quiescent (es_machine_behaviour config)` | definition of quiescence: a trace is quiescent only if no such request is unanswered |
| K-EARLY | The REST layer may answer a request *before* its body is complete (Elasticsearch does, e.g. a 404 for an unknown path), and may keep receiving content of an already answered request. The model allows it. | `Es_machine_rest_response_ready` is enabled while the request is pending, also while `es_pp_current_request_stream` is `Some seq` | nothing: this is an allowance. It means C3 (a well-formed request receives a response matching it) needs a clause that the REST layer's response is *the* response of the request, for which the contract is silent |
| K-CONTENT | The REST layer sees the content of a streaming request as `Es_request_content_to_rest seq object`, including (as shipped, AF-02) a last content object that carries a decoder failure. It is the REST layer's job to treat such a failure like a failed parse; the fixed model never hands it over. | `es_content_size_receive`, `es_pipelining_channel_read` | AF-02 |
| K-PARSE | `es_rest_request_parse_fails` is an arbitrary (environment) predicate of the request. A failed parse is answered by the transport with a 400 (`dispatchBadRequest`) and, with AF-01/AF-10, a close. | `es_rest_request_parse_fails`, `es_rest_controller_dispatch_bad_request` | settings of the pipeline |

## Things the contracts do not say (omitted behaviour)

* Chunked (streamed) responses, `HEAD` responses, CORS, compression, `Content-Length` and other headers of a response: only the status, the
  body kind and the presence of `Connection: close` are modelled (see `es_render_response`).
* Time: the REST layer's response time, the read timeout and the close timeout are not modelled; only the order of events is.
* `100 Continue`: the transport's `Netty4HttpContentSizeHandler` writes it directly to the channel (an *interim* response), outside the REST contract. It is not a response in the sense of K-ONCE (the request stays pending) and is not rendered by `es_render_response`; a 1xx written by the REST layer itself is not covered (K-STATUS). AF-14 records the open question.
* What the REST layer does with the content (no resource model).

## How the machine uses the contracts

`es_machine_behaviour config` (Connection_Machine) is the set of traces over all environment behaviours that satisfy K-STATUS, K-ONCE and
(by the definition of `behaviour_quiescent`) K-LIVENESS. K-NO-CONNECTION and K-PARSE are built into the transport model. A conformance statement
C1/C3 about the machine therefore holds *for every REST layer that satisfies these contracts*. If a contract is dropped, the corresponding guard is
the single place to change.

## K-EARLY and the conformance claims

* **C1 (malformed input rejected).** Only failures of the request line and header section (the *head phase*) are claimed: no request is dispatched
  before the head is complete, so nothing can be answered earlier by the REST layer, and the first response must be the transport's 400 with a close
  (`es_machine_failed_head_answered_and_closed`). A body-phase failure (AF-02, an invalid chunk or a failed last content) arrives after the request was dispatched,
  and by K-EARLY the REST layer may already have answered it; C1 for body-phase rows therefore needs a stronger contract or is excepted
  (`es_c1_row_exceptions`).
* **C3 (a well-formed request receives the matching response).** K-EARLY is tightened as follows for C3: the REST layer's *one* response to a request
  (K-ONCE) is the response to that request, whether it is given before or after the body is complete; the transport then must not close the connection
  unless `HttpUtils.shouldCloseConnection` says so, and a body that arrives after an early response is discarded and never answered. What the contract
  still does not say: that an early response is *appropriate* to a request whose body is not yet known to be well-formed (e.g. a 200 for a request whose
  chunked body later turns out malformed); C3 only concerns well-formed requests, so this does not matter for it, but C1 for body-phase failures does.

### K-EARLY in detail: what it allows, what ES does, and two candidate tightenings (decided: T2, because streaming APIs such as streaming bulk must answer before the body ends; the contract is unchanged)

**What K-EARLY allows (model).** `Es_machine_rest_response_ready n r` is enabled for any dispatched request `n` that has not yet been answered, even
while its body is incomplete (`es_pp_current_request_stream = Some n`), and further body content of an answered request is still received and
discarded. The response must satisfy `es_rest_response_contract` (one response per request, status 100..599). The contract says nothing about *when*
relative to the body, nor whether a later body failure is still reported.

**Which ES handlers can answer before the body is consumed** (checkout `~/src/elasticsearch-main`):

* *Before any body handling, for every request* (the body has not been aggregated; `RestController.tryAllHandlers`, `RestController.java:711-759`):
  `validateErrorTrace` 400 (`:712-719`), unsupported HTTP method (`:750-754`), `handleNoHandlerFound` 404/405/OPTIONS (`:740`, defined `:667`) and the
  `handleBadRequest` fallback (`:758`, defined `:859`). These are answered from the head alone, so the answer is a genuine early response while the body
  may still be in flight (or malformed).
* *Non-streaming handlers* are aggregated first (`maybeAggregateAndDispatchRequest`, `RestController.java:508-527`, `RestContentAggregator.aggregate`,
  `RestContentAggregator.java:30`) so `dispatchRequest` (and the content-type error at `:547`) runs only once the last content has arrived: no early answer
  except via the cases above.
* *Streaming handlers* (`RestHandler.supportsContentStream`, `RestHandler.java:55`) are dispatched on the head and consume chunks incrementally:
  `RestBulkAction` (`RestBulkAction.java:98`, when incremental bulk is enabled), `PrometheusRemoteWriteRestAction` (`PrometheusRemoteWriteRestAction.java:89`) and
  `AbstractOTLPRestAction` (`AbstractOTLPRestAction.java:61`). These can answer (e.g. a per-item or auth error) mid-body, and a later body defect is
  then seen only by the transport.

**Decision (confirmed by the user): T2 is adopted**, because streaming APIs such as streaming bulk must answer before the body ends, as the distinct weaker predicate `es_body_defect_closed` (`Impl/Elasticsearch_Http_Body_Phase_Rejection`: closed and some response sent); the strong C1 for head defects is unchanged and K-EARLY is not tightened in the contract. At machine level `es_t2_machine_step` (`Impl/Elasticsearch_Http_Conformance_T2`) is the primary statement and `es_body_defect_closed` its corollary (still PROVISIONAL). At pipeline level the machine gives the 400 + close when no response was sent for the request and only the close otherwise (`es_pipelining_receive_failed_content_writes_400_and_closes`, `es_pipelining_failed_content_closes_after_response`).

**Candidate tightening T1 (no response before the last content, except head-determined responses).** Require: a response to request `n` is ready only
if the request's content has been completely received, or the response is determined by the head alone (the 400/404/405 cases above, modelled as a
class of responses whose status is 4xx and which carry `Connection: close` only if the transport decides so). Consequence: for body-phase defects of a
request that reaches a handler the decoder failure (AF-02, invalid chunk, failed last content) precedes any REST response, so the pipeline-level result
(`4xx` + close) lifts to the trace and the K-EARLY-blocked rows become provable at trace level. Cost for C3: none for non-streaming handlers; streaming
handlers (bulk) are excluded from the contract or must be modelled as completing their response only after the last content, which is false for ES
(early errors) and so would be a *contract the REST layer does not satisfy* unless bulk is carved out. Head-determined early 4xx for a request with a
malformed body remain a gap (the body defect then races the answer).

**Candidate tightening T2 (early response allowed, but the transport closes on a later body defect).** Keep early responses, but add a transport-side
obligation proved in the machine rather than assumed of REST: when the decoder fails on the body of a request whose response was already sent, the
machine closes the connection (the 4xx is replaced by a close only; no second response since K-ONCE). Then C1 is restated for body-phase rows as
"malformed body => connection closed by server, and a 4xx was sent *or* an earlier response to that request was sent", i.e. the trace predicate is weakened
from "first response is 4xx" to "the connection is closed and no later response to a pipelined request succeeds". Consequence: body-phase rows become
provable with the existing REST contract, at the price of weakening the C1 statement for requests answered early (the client sees e.g. 200 then a close);
this matches what ES does for streaming bulk. Cost for C3: none (C3 concerns well-formed requests); the machine must close on a body failure after an
early answer, which the as-shipped handler does via `Netty4HttpPipeliningHandler`/decoder failure but which needs an explicit lemma.

Recommendation, not a decision: T2 matches ES behaviour and needs no carve-out; T1 gives the stronger statement but fails for streaming bulk.

## The client's end of input (resolved)

`Connection_Trace` has the event `Client_input_closed` (the client's FIN). `es_machine_step_client_input_closed` emits
`[Client_input_closed, Connection_closed_by_server]`; `complete_trace` requires `client_input_closed_is_last_input`, which the machine satisfies
(`es_machine_behaviour_input_closed_is_last_input`). The classifier's stream is the bytes received up to the FIN: C1 applies to malformed prefixes regardless of
the FIN, C3 still says that an incomplete stream gets no response. `Elasticsearch_Http_Conformance_C1` is stated for the full `es_machine_behaviour`.
