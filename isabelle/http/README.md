# Elasticsearch HTTP/1.x request handling: a machine-checked model

An Isabelle/HOL development about how Elasticsearch's HTTP server (Netty decoder plus the Elasticsearch
Netty4 pipeline handlers, plain-text REST port) handles streams of request octets, measured against RFC 9112 and RFC 9110.

**Headline.** Under a small, named set of assumed fixes (`docs/ASSUMED_FIXES.md`):

1. every request that Elasticsearch dispatches to the REST layer (and that the decoder reports complete) equals the specification profile's strict parse of the stream, in order, for every split of the stream into reads;
2. nothing is dispatched as a normal request after the first malformed point, and a defective body never looks complete;
3. every RFC-permitted peer that reads a complete request from a stream the profile accepts agrees with Elasticsearch on where the request ends and on its body, so request smuggling by boundary disagreement is impossible for such streams; if two permitted peers disagree about framing, Elasticsearch rejects the stream.

Status codes, closing and response content, and length limits are out of scope. The claim in plain English, with theorem names, assumptions and gaps, is **[HEADLINE.md](HEADLINE.md)**.

## Reading order

Read `HEADLINE.md` first, then the front-door theories of each session (listed first in each `ROOT`; each has a "front door" note saying what to read next). Proof internals are in `Proofs/` directories and need not be read.

| Session | What it is | Front-door theories | Key theorems / definitions |
|---|---|---|---|
| `HTTP_Spec` | The RFC side: an ABNF engine, transcriptions of RFC 5234/3986/9110/9112 with every requirement tagged (`docs/REQUIREMENTS.md`), message framing, prefix-freeness of chunked bodies. | `Requirements/Requirement`, `Requirements/Framing`, `RFC/RFC9112` | `lang`, the framing theorems, `Chunked_Prefix_Freeness` |
| `HTTP_Profile` | The *profile*: which optional constructs Elasticsearch accepts (HTTP/1.0 and 1.1, leading empty lines, ...), the `expected_outcome` of a stream, the relational model of permitted peers, and the anti-smuggling theorems. Prose: `PROFILE.md`, `PEERS.md`. | `Profile_Choices`, `Expected_Outcome`, `Peer_Reading`, `Peer_Boundary` | `expected_outcome`, `peer_reads`, `boundary_unambiguous`, `head_agrees`, `no_desync_by_waiting`, `no_early_completion`, `sequence_boundaries_agree`, `framing_disagreement_implies_es_rejects` |
| `Netty_Model` | A transcription of Netty's `HttpObjectDecoder`/`HttpRequestDecoder`/`HttpUtil` with Java quotes (`file:line`), and the named assumed fixes (`netty_fix_*`). Prose: `NETTY_DIFFS.md`. | `Netty_Http_Object_Decoder`, `Netty_Decoder_Utilities`, `Netty_Examples` | `netty_decode_segments`, `netty_all_assumed_fixes` |
| `Netty_Contract` | The decoder contract (for every segmentation and end flag, the decoder reports exactly the profile's outcome), and the proof of its soundness half. Prose: `CONTRACT.md`. | `Contract_Statement`, `Assumptions`, `Decoder_Sound` | `decoder_sound_proved`, `contract_fixes`, `decoder_agrees`, `sanity_*` |
| `ES_Model` | The Elasticsearch handlers between the decoder and the REST layer (content-size handler, empty-chunk handler, pipelining handler, `handleIncomingRequest`), dispatch safety, and the end-to-end composition. Prose: `DESIGN.md`. | `ES_Handlers`, `Dispatch_Safety`, `End_To_End` | `dispatch_safe`, `first_dispatch_agrees_with_peer`, `first_delivered_body_agrees_with_peer`, `soundness_no_complete_message_when_profile_rejects`, `framing_disagreement_dispatches_nothing`, `chain_disagreement_dispatches_only_agreed`, `es_shipped_defect_example` |

### Theory map

```
HTTP_Spec      ABNF/ RFC/ Requirements/            (grammar, requirement table, framing)
HTTP_Profile   Profile_Choices -> Expected_Outcome -> Peer_Reading -> Peer_Boundary
               Proofs/{Lexical,Head,Body}/Peer_*   (lemmas about peer readings)
Netty_Model    Netty_Decoder_Utilities -> Netty_Http_Object_Decoder -> Netty_Examples
Netty_Contract Contract_Statement, Assumptions, Decoder_Sound, Segmentation_Reduction
               Proofs/Lines    leading lines, line parser, request line, chunk-size and chunk-extension lines
               Proofs/Head     initial state, header fields/loop/finish, framing selection, head case analyses
               Proofs/Body     body lines, trailers, glue
               Proofs/Bridges  decoder facts <-> profile (Profile_Bridge, Framing_Bridge, Frame_Facts, Soundness_Defs)
               Proofs/Steps    one decode call: Step_*, Decoder_Outputs, Decoder_Pend
ES_Model       ES_Handlers -> Dispatch_Safety -> End_To_End
```

Further documents (`docs/`): `NAMING.md` (naming conventions and remaining abbreviations), `ASSUMED_FIXES.md` (every assumption, with Java location, what ships, what is assumed, which theorems depend on it, upstream-report candidates), `JAVA_MAP.md` (Java class/method to theory/definition),
`COVERAGE_MATRIX.md` (every RFC 9112/9110 requirement to its profile choice or theorem; generated by `docs/coverage_matrix.py`), `CONTRACTS.md` (assumptions about the REST layer), `CONFIRMATION_TESTS.md`
(inputs to run against real Netty/Elasticsearch to confirm the assumed fixes), `REQUIREMENTS.md`, `REQUIREMENTS_SERVER.md`.

## Building

Isabelle2025-2. `ROOTS` lists the five session directories, so from this directory:

```
isabelle build -d . ES_Model            # builds all five sessions in dependency order
isabelle build -d . HTTP_Spec           # or any single session (and its parents)
isabelle jedit -d . -R ES_Model         # interactive; -R opens the session as the logic
```

Session chain: `HTTP_Spec` <- `HTTP_Profile` <- `Netty_Model` <- `Netty_Contract` <- `ES_Model` (`Netty_Contract` and `ES_Model` also import `HTTP_Profile`). A full build needs several GB of memory.
There is no `sorry`. Statements left unproved are closed with `oops` (list below).

## Pinned versions

* Netty `4.1.142.Final` (commit `173ddd58ba`).
* Elasticsearch commit `3087140d6f7a`.
* RFC 9112 and RFC 9110 (and RFC 3986, RFC 5234 as imported by them).

Every model definition quotes the Java source with `file:line` at these versions, and every specification definition quotes the RFC with section.

## Scope

The plain-text REST port. Out of scope: TLS, the header-validator plugin, response compression (profile P0: no `Content-Encoding` on requests), HTTP/2 and later, length limits (and so 413/414/431), status codes, connection closing and response content.
The REST layer may answer before the body is fully read (assumption T2, `docs/CONTRACTS.md`); responses are not modelled.

## Open problems

Everything below is stated in the theories and either left as `oops` or documented as a gap; nothing is hidden behind an unnamed premise.

| Item | Where | Why open |
|---|---|---|
| `decoder_complete_holds`, `decoder_contract_holds`, `decoder_contract_first` | `Netty_Contract/Contract_Statement` | Completeness (Netty accepts everything the profile accepts) is not proved, and is false as stated because of divergence D5: an empty-valued header followed by an obs-fold continuation is accepted by the profile and rejected by Netty (`docs/ASSUMED_FIXES.md`). Needs a profile narrowing or a Netty fix. Soundness (`decoder_sound_proved`) does not depend on it. |
| `contract_malformed_reported`, `failure_is_last` | `Netty_Contract/Contract_Statement` | D4: Netty may report a malformed request late (liveness); the conjecture holds only under CRLF CRLF padding and is unproved. |
| `contract_from_parts`, `stagewise_decomposition_holds` and the `contract_part_*` (contract parts) statements | `Netty_Contract/Contract_Statement` | The per-part decomposition of the contract is stated but not proved as a separate route; the soundness proof goes directly through a decoder-state invariant. |
| `segmentation_independence_holds`, `restart_after_complete_holds` | `Netty_Contract/Contract_Statement` | The stand-alone equalities rest on `segmentation_resumable`, which is not proved and not needed for soundness (`Segmentation_Reduction`); soundness already holds for every segmentation. |
| `peer_instance_of_config` | `HTTP_Profile/Peer_Boundary` | That every fixed-leniency reading is a permitted peer reading is stated but not proved; the peer theorems are about the relational readings and do not use it. |
| Q3 (gap) | `ES_Model/DESIGN.md` | The head of an in-progress or failed message is dispatched at the head; head soundness is for messages the decoder reports complete. |
| Dispatch order vs. body arrival | `ES_Model/DESIGN.md` | "dispatched before its body" is existential in the model, not an ordering guarantee. |
| AF-18(b) | `docs/ASSUMED_FIXES.md` | Cumulative `skipLineChars` is not modelled. |
| Known profile deviations O-2, O-5, O-6; R9110-6.2-07 | `HTTP_Profile/PROFILE.md` section 4 | MUST-level rejections (missing/duplicate Host, CONNECT with empty port, empty host in http(s) URI) that the profile accepts, and HTTP/1.2+ which it rejects; not framing, but they affect routing. Candidates for profile narrowing. |
| Real-software confirmation | `docs/CONFIRMATION_TESTS.md` | The model is a hand transcription; the shipped-behaviour counterexamples (notably ES-AF1 and AF-31) have not been run against real Netty/Elasticsearch. Nothing has been reported upstream. |

## History

An earlier iteration of this work (a fixed-leniency formulation with per-class proofs) is kept at git tag `http-v1-archive`.
