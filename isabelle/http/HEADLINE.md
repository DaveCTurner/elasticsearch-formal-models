# Headline: what is proved about Elasticsearch's HTTP request handling

All statements below are about Netty's decoder under the **twelve assumed fixes** (`contract_fixes = netty_all_assumed_fixes`: AF-03, 06, 07, 08, 09, 18(a)(c), 19, 22, 24, 25, 26, 31; table in
`docs/ASSUMED_FIXES.md`), not about Netty 4.1.142.Final as shipped: `decoder_sound_proved` is a theorem about the fixed decoder. ES is likewise assumed fixed by ES-AF1.
Where shipped behaviour differs, the named octets are counterexamples (listed in `docs/CONFIRMATION_TESTS.md`, to be confirmed against the real software).

## The claim, in plain English

Take Elasticsearch's HTTP server (Netty decoder as above, ES `3087140d6f7a`, plain-text, default pipeline, no compression) and a stream of octets arriving in ANY split into reads, with the
connection possibly ending at any point. Under the assumptions below:

1. **Dispatch safety (C1'), for messages the decoder reports complete (`dm_complete`).** Every message the decoder reports complete, and that ES dispatches, equals the specification profile's strict parse
   of that position of the stream (head up to ES's documented header edits `es_head_edit`), in the same order. Nothing is dispatched as a request after the first malformed point beyond at most
   one in-progress or failed message; ES's bad-request path (`dispatchBadRequest`) is not a dispatch of a request. Caveat (Q3): the head of an in-progress or malformed message MAY be dispatched
   (ES dispatches at the head, before the failure or end of the body is known); only complete messages are tied to the profile.
2. **A body never falsely looks complete.** Under ES-AF1, a body delivered with the "last" marker belongs to a message that the decoder reported complete and that matches the profile's request
   (`dispatch_safe` conjunct 6).
3. **Peers agree on framing.** Two permitted peers (any choice at the RFC's SHOULD/MAY points) reading a profile-accepted stream agree on the boundary (octet count) and the body of every request in a
   sequence. They agree on the head only for the FIRST request and only up to runs of SP in field values (`head_agrees`). A peer that rejects or waits while another completes is not counted as a
   disagreement; a disagreement between two completing peers on framing can only occur on a stream the profile rejects, and then ES dispatches no complete request for it.
4. **Composition.** For every permitted peer reading of a profile-accepted stream, if ES dispatches message 0 and the decoder reports it complete, the boundary, head (up to edits and SP runs) and
   body of the peer's request equal ES's; and, under ES-AF1, the body ES actually delivers with the last marker is the peer's body (unchunked: equal; chunked: its decoding).

Not claimed: any status code, closing or response content; that anything IS dispatched (liveness, decoder completeness); length limits; that the REST layer does the right thing with the request.

## Theorems

| Claim | Theorem (session.theory) |
|---|---|
| Decoder emits only what the profile reads | `decoder_sound_proved : decoder_sound_contract` (Netty_Contract.Decoder_Sound), every segmentation, both end flags; premises `within_limits raw`, `is_segmentation segs raw` |
| Dispatch safety, 8 conjuncts (order; head; bad request is no dispatch; body is a prefix; last marker only if the decoder saw a last; ES-AF1: last marker implies complete, profile-matching message, delivered body = decoded body; `Es_altered` only with decompressor; index bound) | `dispatch_safe` (ES_Model.Dispatch_Safety) |
| Peers agree on boundaries and body; head of first request | `boundary_unambiguous`, `head_agrees`, `no_desync_by_waiting`, `no_early_completion`, `sequence_boundaries_agree` (HTTP_Profile.Peer_Boundary) |
| Disagreement implies ES rejects | `framing_disagreement_implies_es_rejects`, `chain_disagreement_implies_es_rejects`, `chain_wait_disagreement_implies_es_rejects` (Peer_Boundary) |
| First dispatch = peer's request. Premises: `dm_complete` of message 0, `within_limits`, `expected_outcome raw = Outcome_complete n req`, `peer_reads s raw (Peer_complete n' req')`, `Es_dispatch 0 h` | `first_dispatch_agrees_with_peer` (ES_Model.End_To_End) |
| Delivered body = peer's body, under ES-AF1 (this closes the former gap: the delivered body is tied to the peer, not only to the profile) | `first_delivered_body_agrees_with_peer` (End_To_End) |
| Profile rejects implies no complete dispatch / body | `soundness_no_complete_message_when_profile_rejects`, `framing_disagreement_dispatches_nothing`, `chain_disagreement_dispatches_only_agreed` (End_To_End) |
| Shipped ES violates (2) without ES-AF1 | `es_shipped_defect_example` (ES_Model.ES_Handlers) |

## Assumptions (full table: `docs/ASSUMED_FIXES.md`)

* The twelve Netty fixes (above); the profile narrowings AF-27, 28, 29 are not Netty fixes (Netty already rejects those inputs).
* **ES-AF1 (accepted, named):** ES fails the in-flight request / body stream, never completes it, when the decoder result is failed. As shipped it delivers a complete body
  (`Netty4HttpRequestBodyStream.java:74-95`); evidence `es_shipped_defect_example`; upstream-report candidate.
* P0: no compression / Content-Encoding on requests. T2 (environment): the REST layer may answer before the body is read; no responses are modelled.
* `within_limits`: inputs inside the decoder's length limits (AF-18(b) not modelled).
* The ES handler model simplifies: first Content-Length value only, no WebSocket length, unbounded content counter (Java `int` overflow not modelled); the Content-Length clamp to 2^31-1 IS modelled (`es_oversized`).

## Known deviations of the profile from the RFC

The profile is **not RFC-conformant** at these points (deliberate scope limit: they do not affect message framing, the anti-smuggling subject, but they DO affect resource routing). They are known
deviations and future profile-narrowing candidates, not harmless observations:

* O-2: missing, duplicate or invalid `Host` (R9112-3.2-06, MUST reject) is accepted.
* O-5: CONNECT target with empty port (R9110-9.3.6-02, MUST) is accepted.
* O-6: empty host in an http/https absolute-form target (R9110-4.2.1-02, R9110-4.2.2-02, MUST) is accepted.
* R9110-6.2-07 (HTTP/1.2+ SHOULD be processed as 1.1): the profile rejects every version except HTTP/1.0 and 1.1.

## Gaps

* **Q3:** the head of an in-progress or failed-body message is dispatched at the head; head soundness is proved for complete messages only.
* **Completeness not proved** (`decoder_complete_holds` is `oops`; D5 open, D4 late reporting): the theorems say what is dispatched, never that something is.
* **Dispatch order vs. body arrival is not enforced:** "dispatched before its body" is existential in the model, not an ordering guarantee.
* **Limits out of scope** (header/line/body size, 413/414); rows R9112-3-02/-03, 6.1-09, R9110-5.4-02, 9.1-02 are vacuous (parameter `None`).
* **`peer_instance_of_config`** (fixed-leniency readings are peer readings) is an `oops`; the peer theorems are for the relational readings.
* Status codes, closing and responses are not modelled. Objects after a last marker are excluded by decoder well-shapedness.
* `segmentation_resumable` is unproved but not needed.

## Where to look

`ES_Model/DESIGN.md` (dispatch granularity, Q1-Q6), `HTTP_Profile/PROFILE.md`, `Netty_Model/NETTY_DIFFS.md`, `Netty_Contract/CONTRACT.md`,
`docs/{ASSUMED_FIXES,JAVA_MAP,COVERAGE_MATRIX,CONTRACTS,CONFIRMATION_TESTS}.md`.
