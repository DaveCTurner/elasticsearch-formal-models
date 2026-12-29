# Plan: v2 of the Elasticsearch HTTP conformance proof

Status: S0-S8 done. (decoder soundness proved; dispatch safety proved under assumed fix ES-AF1, since shipped ES treats a malformed chunk/trailer as a complete body, see `ES_Model/DESIGN.md` Q1). ES-AF1 is an accepted named assumption (ES fails the in-flight request on a decoder failure). S8 (assumed-fixes table, coverage matrix, CONTRACTS/TEST_PLAN/CONTRACT docs, HEADLINE.md) is done; read-only review passes remain.
The first development is in `../../http` (commit `f2479be2`) and stays unchanged as an archive.

Pinned versions: Elasticsearch `3087140d6f7a` (`~/src/elasticsearch-main`), Netty `4.1.142.Final` (`173ddd58ba`, `~/src/netty`).

## 1. Goal

Show, with machine-checked proofs, that Elasticsearch's HTTP/1.x server on the plain-text REST port
handles request streams safely with respect to the HTTP standards (RFC 9112, RFC 9110 and the RFCs
they rely on), in particular that it cannot be made to disagree about request boundaries with any
RFC-permitted peer.

### Headline: dispatch safety (C1')

For every byte stream arriving on a connection, under the opinionated profile (section 3):

1. every request dispatched to the REST layer equals the specification's strict parse of the
   stream: same requests, same order, same content (headers, target, method, body);
2. nothing is dispatched after the first malformed point of the stream;
3. a request whose body is defective is never presented to the REST layer as a clean, complete one.

Status codes, closing and response content are **out of scope** of the headline. A malformed stream
may be answered by any error or by nothing, and the connection may or may not be closed, as long as
no further request is processed (fail safe). The old claims C1 (every malformed request gets 400
and a close), C2 (every well-formed request is accepted) and C3 (no premature answer) are no longer
claims; their proofs in the archive are evidence only.

### Second headline: no boundary disagreement (anti-smuggling)

For every stream the profile accepts, and every RFC-permitted peer reading of it, the peer and
Elasticsearch agree on where the first request ends and on its content (section 5, stage S3). A peer
is any implementation making any combination of choices at each SHOULD, MAY or robustness
allowance, independently at each occurrence.

### Decoder contract (Netty layer)

For input within the length limits, and for every split of the stream into reads, the Netty decoder
reports exactly what the profile expects: a malformed stream yields a decoder failure (and then the
decoder discards further input), an incomplete one yields no failure, and a complete one yields
the request's head and body objects (stage S5).

## 2. Decisions (all by the project owner)

| Decision | Consequence |
|---|---|
| Headline is dispatch safety C1'; old C1/C2/C3 dropped as claims | AF-01 (header-phase failure leaves the connection dead) and AF-02 (an invalid chunk gets no 400) become observations, not required fixes |
| Length limits are out of the contract | the contract assumes input within limits; 414/431-type outcomes are not modelled |
| HTTP/1.0 **and** HTTP/1.1 | ES cannot enforce HTTP/1.1 only: Netty's strict `HttpVersion.valueOf` (`HttpRequestDecoder.java:221`) accepts any `NAME/d.d`, and `Netty4HttpRequest.protocolVersion` (L141-148) throws for anything but 1.0 and 1.1. The profile and the peer model both cover 1.0 streams (no `Transfer-Encoding`, no required `Host`, default close) |
| Leading empty lines: accept arbitrarily many, as Netty does | accepting them is a profile choice with a unique reading, so boundaries stay unambiguous; the requirement that they arrive in separate reads is not modelled (rejecting such a stream is safe); AF-20 becomes "the profile accepts it" |
| Peers are relational, not a leniency configuration | a fixed flag record cannot express per-occurrence choice; the old flag and axis theorems are kept only as instances |
| Assumed fixes stay allowed, but few, named and documented | one `Assumptions` theory lists every premise of the headline theorems |
| Start a new development, copying from the old tree | the foundations change (profile, peers, contract), so the proofs phrased over `variant`, `config`, `netty_fix_*` and `no_leniency` would all be restated anyway |

Carried over from v1 unchanged: scope is the plain-text REST port (out: TLS, the header-validator
plugin, response compression, HTTP/2+); bugs are documented in `ASSUMED_FIXES.md` and then we proceed
as if fixed; no Java tests or harness are written (dynamic checking is only described in
`TEST_PLAN.md`); nothing is sent upstream without approval; traceability and long-term
maintainability rules (quote RFC and Java with section or `file:line`, mirror the Java structure,
descriptive names, readable proof structure with a top-down overview in each theory header).

## 3. The opinionated profile

The profile states, for each optional construct, whether Elasticsearch (Netty) accepts it. It is
the definition of the requests we consider well-formed for this server. Features to settle, each
with its Netty source line, its RFC row and the decision (accept / reject / accept-with-defined-repair):

- HTTP version: `HTTP/1.0`, `HTTP/1.1`; other `HTTP/d.d` (open: see section 8);
- leading empty lines before the request line (accepted, any number);
- bare LF as a line terminator, bare CR, obs-fold, whitespace around the request-line fields;
- request-target forms, method token characters, field-name and field-value characters;
- `Content-Length`: lists, repeated values, signs;
- `Transfer-Encoding`: known codings, quoted-string parameters, `chunked` not final, HTTP/1.0 with `Transfer-Encoding`, together with `Content-Length`;
- chunk size, chunk extensions, trailers;
- `Host` requirements.

Definitions: `profile_accepts :: bytes -> bool` and
`expected_outcome :: bytes -> malformed | incomplete | complete n request`, with `n` the first
request's length in bytes. It is built from the framing theory (`Framing.thy`) so that, for a
stream the profile accepts, `expected_outcome` is the framing boundary.

Deliverable: a table "feature -> profile choice -> Netty source -> RFC row" in the theory header
and in `PROFILE.md`.

## 4. Architecture

Separate Isabelle sessions in `isabelle/http-v2`, each building before the next starts. Theory names
are chosen so no two sessions share one; the archive session is never loaded together with these.

| Session | Contents |
|---|---|
| `HTTP_Spec` | ABNF engine, RFC 5234/3986/9110/9112 transcriptions, requirement table, request model, framing, chunked prefix-freeness; copied from the archive, with additions only |
| `HTTP_Profile` | the profile, `expected_outcome`, the peer-reading relation, boundary unambiguity, no-desync-on-wait |
| `Netty_Model` | transcription of `HttpObjectDecoder`, `HttpRequestDecoder`, `HttpVersion`, `HttpUtil`, header validation, with Java quotes; the `variant` flag record is replaced by a few named assumed fixes |
| `Netty_Contract` | the decoder contract, segmentation independence, bad-message terminal behaviour, an `Assumptions` theory |
| `ES_Model` | `Netty4HttpContentSizeHandler`, `Netty4EmptyChunkHandler`, `Netty4HttpPipeliningHandler`, `AbstractHttpServerTransport.handleIncomingRequest`, written as clients of the contract; dispatch events in the connection trace |
| `Conformance` | C1' (`dispatch_safe`), end-to-end anti-smuggling composition, coverage matrix |

Reuse map from the archive:

- copy unchanged: the ABNF engine, the RFC transcriptions, the requirement table, `Request_Unique`, `Framing`, `Chunked_Prefix_Freeness`, `Bare_LF_Stream`;
- copy with edits: the Netty definitions (`Netty_Decoder_Utilities`, `Netty_Http_Object_Decoder`), `Connection_Trace`, the pipeline handlers; every difference logged in `conformance/NETTY_DIFFS.md`;
- mine for technique, restated against the new contract: the per-class decoder proofs (`Head_*`, `*_Agreement`, `Chunked_*`), the machine lemmas, `Connection_Induction`, `Leniency_Divergence` (flag and axis theorems become instances of the peer relation);
- archive only: the old C1/C2/C3 theorems, the per-row C1 corollaries, the `es_ready_step` premise chain.

## 5. Stages

Stages run sequentially on the prover; renames are done in a separate pass from content changes.
Subagents do the bulk of each stage; the coordinating session checks Isabelle and commits. Parallelism
is used only for read-only audits and reviews.

**S0. Freeze.** Tag the archive commit as `http-v1-archive`. Create the v2 `ROOT`. Carry over the
documents that remain valid (`ASSUMED_FIXES.md`, `IMPLEMENTATION_NOTES_*.md`, `REQUIREMENTS_SERVER.md`,
`CONTRACTS.md`, `TEST_PLAN.md`, `REQUIREMENTS.md`) to be revised stage by stage.

**S1. `HTTP_Spec`.** Copy the Phase 1 theories, check the session builds with 0 errors, add what the
profile needs (for example a reading of leading empty lines).

**S2. Profile.** Settle each feature of section 3 with the project owner where the choice is not
forced by Netty. Define `profile_accepts` and `expected_outcome`, prove `expected_outcome` agrees
with the framing boundary for accepted streams, and add examples per feature.

**S3. Peers and anti-smuggling.** Define `peer_reading :: bytes -> reject | wait | complete n request`
as a relation: MUST and MUST NOT rows are forced, SHOULD and MAY rows are free choices made
independently at each occurrence, repairs are allowed only where the RFC defines them, and grammatical
input is read correctly (stated as an explicit assumption). Prove:

- boundary unambiguity: for a stream the profile accepts, every accepting permitted reading agrees
  with `expected_outcome` on `n` and the request (instances: `Request_Unique`, `Framing`,
  `Chunked_Prefix_Freeness`, per-line inertness restated relationally);
- no desync on wait: a stream a permitted peer reads as complete is, for Elasticsearch, either
  rejected or read as exactly that request, never left incomplete.

Also catalogue the counterexamples outside the profile (the unrestricted unambiguity statement is
false: `mixed_acceptance_example`) and the rows for which the RFC defines no reading.

**S4. `Netty_Model`.** Copy and clean the transcription; replace `variant` by named assumed fixes;
add examples reproducing `HttpRequestDecoderTest` expectations (citing the test names); write
`NETTY_DIFFS.md`.

**S5. `Netty_Contract`.** State the contract, prove it per class (request line, header lines,
framing, Content-Length body, chunked body, trailers), then segmentation independence (settling
`netty_resumable`, which is unproved in the archive and is the main risk), and the terminal behaviour
after a failure (the decoder is in `BAD_MESSAGE` and discards input; verify this in the model). Collect
every premise in `Assumptions`.

**S6. `ES_Model`.** Rebuild the pipeline over the contract's object stream. Add dispatch events to
the connection trace. Keep T2 (the REST layer may answer a request before its body is read, so a later
body defect then needs only a close) as a documented assumption about the environment.

**S7. C1' and composition.** Prove `dispatch_safe` on the machine, then compose with S3: for any
permitted peer reading of a profile-accepted stream, the boundary Elasticsearch dispatches on equals
the peer's.

**S8. Documentation and review.** Regenerate the coverage matrix (rows now: profile choice,
contract class, C1' coverage). Rewrite `ASSUMED_FIXES.md` for v2 (AF-01 and AF-02 become observations,
AF-20 becomes a profile choice). Update `CONTRACTS.md` and `TEST_PLAN.md`. Run independent read-only
review passes: transcription against Java, specification against RFC, theorem statements against the
headline claims.

### Acceptance for each stage

A clean bulk check (0 errors), no `sorry`, no new unnamed premises, `ROOT` and documents updated,
sources formatted, one commit. The theorem statements of S3, S5 and S7 are reviewed by the project
owner before heavy proving starts.

## 6. Working rules

- Isabelle is checked through the jEdit MCP tools, one call at a time (overlapping buffer operations
  raise modal dialogs that block the user); no command-line `isabelle build` (it needs about 12 GB and
  starves jEdit); do not wait unduly for proofs, cancel looping steps promptly.
- Prover hazards: avoid bare `auto`, `blast`, `fastforce`, `eval+` on big terms, and `simp` over record
  updates with large assumptions (it looped in T2); use explicit helper lemmas; ASCII only; no `sorry`.
- Subagents never commit; the coordinator commits after a clean check.
- Before committing: remove `*.thy~` and `build.log`; format with the tooling script.

## 7. Risks

- `netty_resumable` may be hard in general. Fallback: state the contract for a named family of
  segmentations with an explicit assumption.
- The profile may admit streams that permitted peers read differently. That is a finding: narrow the
  profile or record the divergence; it is not a proof failure.
- Hand transcription of Java can drift, especially when copied. Mitigation: `NETTY_DIFFS.md`, the
  Netty test examples, and the independent review in S8.
- The archive and v2 duplicate names. Mitigation: separate sessions, never loaded together.
- Nothing has been run against real Netty or Elasticsearch; the model is only as good as the
  transcription.

## 8. Open items

- Versions other than HTTP/1.0 and HTTP/1.1: Netty's strict parser accepts them and
  `Netty4HttpRequest.protocolVersion` throws. Proposed assumed fix: reject, or treat `HTTP/1.x` as
  1.1 and answer `HTTP/2.0` with 505 (RFC 9112 section 2.3). Only matters for C1' if such a request
  could be dispatched.
- The seven open questions in `TEST_PLAN.md`; AF-23 (eager header validation) is undecided.
- Whether the archive's C1/C2/C3 proofs are ever to be ported (currently: no).
- Upstreaming decisions: none taken; nothing is contacted without approval.
