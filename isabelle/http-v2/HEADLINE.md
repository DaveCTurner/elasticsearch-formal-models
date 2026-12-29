# Headline: what is proved about Elasticsearch's HTTP request handling

## The claim, in plain English

Take Elasticsearch's HTTP server (Netty 4.1.142.Final decoder, ES `3087140d6f7a`, plain-text, default pipeline, no compression), and a stream of octets arriving in ANY
split into reads, with the connection possibly ending at any point. Under the assumptions below:

1. **Dispatch safety (C1').** Every request that ES hands to the REST layer equals the specification profile's strict parse of the corresponding position in the stream
   (head as the profile's head, after ES's documented header edits), in the same order. Nothing is dispatched as a request after the first malformed point (ES's bad-request
   path, `dispatchBadRequest`, is not a dispatch of a request). A request whose body is cut short or malformed never reaches the REST layer as complete.
2. **No desynchronisation.** Two permitted peers (any choice at the RFC's SHOULD/MAY points) that read a profile-accepted stream agree on where each request ends and on its head and
   body; if they disagree about the framing, ES rejects the request (dispatches nothing for it).
3. **Composition.** For every permitted peer reading of a profile-accepted stream, the first request ES dispatches has the same boundary, head and body as the peer's.

Not claimed: any status code, closing, response content, or that anything IS dispatched (liveness / decoder completeness).

## Theorems

| Claim | Theorem (session.theory) |
|---|---|
| Decoder emits only what the profile reads | `decoder_sound_proved : decoder_sound_contract` (Netty_Contract.Decoder_Sound), every segmentation, both end flags |
| Dispatch safety, 8 conjuncts (order; head; bad request is no dispatch; body is a prefix; complete only if last marker; ES-AF1: complete implies profile request; `Es_altered` only with decompressor; index bound) | `dispatch_safe` (ES_Model.Dispatch_Safety) |
| Peers agree on boundaries | `boundary_unambiguous`, `head_agrees`, `no_desync_by_waiting`, `no_early_completion`, `sequence_boundaries_agree` (HTTP_Profile.Peer_Boundary) |
| Disagreement implies ES rejects | `framing_disagreement_implies_es_rejects`, `chain_disagreement_implies_es_rejects`, `chain_wait_disagreement_implies_es_rejects` (Peer_Boundary) |
| End to end | `first_dispatch_agrees_with_peer`, `no_complete_when_profile_rejects`, `framing_disagreement_dispatches_nothing`, `chain_disagreement_dispatches_only_agreed` (ES_Model.End_To_End) |
| Shipped ES violates (3) without ES-AF1 | `es_shipped_defect_example` (ES_Model.ES_Handlers) |

## Assumptions (full table: `conformance/ASSUMED_FIXES.md`)

* Twelve Netty fixes (`contract_fixes`): AF-03, 06, 07, 08, 09, 18(a)(c), 19, 22, 24, 25, 26, 31. Shipped Netty violates soundness without them (AF-31, AF-24 are the notable ones).
* Profile narrowings AF-27, 28, 29 (profile choices, no fix needed for soundness).
* **ES-AF1 (accepted, named):** ES fails the in-flight request / body stream, never completes it, when the decoder result is failed. As shipped it delivers a complete body
  (`Netty4HttpRequestBodyStream.java:74-95`); evidence `es_shipped_defect_example`; upstream-report candidate.
* P0: no compression / Content-Encoding on requests. T2 (environment): the REST layer may answer before the body is read; no responses are modelled.
* `within_limits`: inputs inside the decoder's length limits (AF-18(b) not modelled); limits themselves are out of scope.

## Gaps

* **Q3:** the head of an in-progress or failed-body message is dispatched at the head, before the failure is known; head soundness is proved for complete messages only.
* **Completeness not proved** (`decoder_complete_holds` is `oops`; D5 open, D4 late reporting): the theorems say what is dispatched, never that something is.
* **Dispatch order vs. body arrival is not enforced:** "dispatched before its body" is existential in the model, not an ordering guarantee.
* **Limits out of scope** (header/line/body size, 413/414).
* **`peer_instance_of_config`** (fixed-leniency readings are peer readings) is an `oops`; the peer theorems are for the relational readings.
* Status codes, closing and responses are not modelled. Objects after a last marker are excluded by decoder well-shapedness.
* `netty_resumable` is unproved but not needed.

## Where to look

`ES_Model/DESIGN.md` (dispatch granularity, Q1-Q6), `HTTP_Profile/PROFILE.md`, `Netty_Model/NETTY_DIFFS.md`, `Netty_Contract/CONTRACT.md`,
`conformance/{ASSUMED_FIXES,COVERAGE_MATRIX,CONTRACTS,TEST_PLAN}.md`.
