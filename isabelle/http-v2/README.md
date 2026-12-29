# Elasticsearch HTTP conformance, v2

**Status: in progress (S0-S7 done: spec, profile, anti-smuggling, Netty model, decoder soundness, ES model and dispatch safety C1'; S8 coverage/docs/review remains; decoder completeness and ES-AF1 are open; see `conformance/PLAN.md`, `ES_Model/DESIGN.md`).** A fresh development of the formal HTTP/1.x conformance proof for Elasticsearch's HTTP server
(Netty 4.1.142.Final, Elasticsearch `3087140d6f7a`). It replaces the first development in
`../http`, which is kept unchanged as an archive (commit `f2479be2`, to be tagged `http-v1-archive` in stage S0).

The plan, with the stages and acceptance criteria, is `conformance/PLAN.md`. Read it first.

## Why a new development

The first development proved the old goal C1/C2/C3 ("every malformed request gets 400 and a
close; every well-formed request is accepted; no premature answer") for a fixed leniency
configuration. The goals changed:

- The headline is now **dispatch safety (C1')**: what reaches the REST layer is exactly what the
  specification's strict parse says, in order, and nothing is dispatched after the first malformed
  point. Status, close and response content are out of scope.
- The HTTP layer is **opinionated**: a profile fixes which optional features Netty/ES accepts
  (HTTP/1.0 and HTTP/1.1; leading empty lines accepted).
- Peers are modelled **relationally**: a peer may make a different choice at every SHOULD/MAY, so
  peer behaviour is not a configuration. The anti-smuggling theorem is stated for every permitted
  peer reading.
- The Netty layer proves **one decoder contract** (accepts exactly the profile's traffic, reports
  errors on the rest, for every segmentation), instead of many per-class lemmas.

Those change the foundations that the old proofs are phrased over, so the proofs are rebuilt, not
reworked in place.

## Sessions (each builds before the next starts)

| Session | Contents | State |
|---|---|---|
| `HTTP_Spec` | ABNF engine, RFC transcriptions, requirement table, framing, chunked prefix-freeness | done: copied from v1, 0 errors |
| `HTTP_Profile` | the opinionated profile, `expected_outcome`, the peer-reading relation, boundary unambiguity | profile and `expected_outcome` defined (`Profile_Choices`, `Expected_Outcome`, `PROFILE.md`); S3 pending |
| `Netty_Model` | Java transcription of the decoder, with named assumed fixes | planned |
| `Netty_Contract` | the single decoder contract, segmentation independence, assumptions | planned |
| `ES_Model` | the ES pipeline over the contract, dispatch events | planned |
| `Conformance` | C1' dispatch safety, the anti-smuggling composition, the coverage matrix | planned |

## Layout (target)

- `ROOTS` lists the session directories; each session has its own directory and `ROOT` (`HTTP_Spec/`, `HTTP_Profile/`, ...). Later sessions import earlier ones by qualified name (`HTTP_Spec.Framing`) and build on their heaps, so jEdit starts fast.
- `conformance/PLAN.md`: the plan.
- `HTTP_Spec/{ABNF,RFC,Requirements}`: the `HTTP_Spec` theories, copied from `../http` at `f2479be2`. `Connection_Trace` and
  `Leniency_Divergence` were not copied: they are reworked into the profile and peer sessions, with the v1 versions as sources.
- `REQUIREMENTS.md` (to be moved into `HTTP_Spec/`): the requirement table. `conformance/`: documents carried over from v1 (`ASSUMED_FIXES.md`,
  `IMPLEMENTATION_NOTES_*.md`, `REQUIREMENTS_SERVER.md`, `CONTRACTS.md`, `TEST_PLAN.md`), revised stage by stage.
  v1-specific documents (`COVERAGE_MATRIX.md`, `coverage_matrix.py`, `REVIEW_F1_*.md`) stay in the archive.

## Working rules

- Traceability is mandatory: every model definition quotes the Java source with `file:line`
  (Netty at the pinned tag), and every specification definition quotes the RFC with section.
- Checking is done through the jEdit MCP tools, one call at a time; no command-line
  `isabelle build`.
  Launch from this directory: `/Applications/Isabelle2025-2.app/bin/isabelle jedit -d . -R HTTP_Profile -o threads=8 -o parallel_proofs=1 -o quick_and_dirty=false -o skip_proofs=false`
  (change `-R` to the session being worked on; switching sessions needs a jEdit restart; parent sessions are built automatically).
- No `sorry`. Every premise of a headline theorem is named in an assumptions theory.
- Copy from `../http` only after reading it; every difference from a copied Java transcription is
  logged in `conformance/NETTY_DIFFS.md`.
- Each stage ends with a clean check and one commit.
