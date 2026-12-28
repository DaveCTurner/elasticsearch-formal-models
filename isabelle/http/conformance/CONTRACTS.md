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
* A `100 Continue` that the REST layer would send itself (the transport's `Netty4HttpContentSizeHandler` sends it directly; open question in AF-14).
* What the REST layer does with the content (no resource model).

## How the machine uses the contracts

`es_machine_behaviour config` (Connection_Machine) is the set of traces over all environment behaviours that satisfy K-STATUS, K-ONCE and
(by the definition of `behaviour_quiescent`) K-LIVENESS. K-NO-CONNECTION and K-PARSE are built into the transport model. A conformance statement
C1/C3 about the machine therefore holds *for every REST layer that satisfies these contracts*. If a contract is dropped, the corresponding guard is
the single place to change.
