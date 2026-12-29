# Plan: checking Elasticsearch's HTTP stack against the Isabelle HTTP specification

> **Superseded in direction.** A new development, planned in `../http-v2/conformance/PLAN.md`, will replace this one
> (new headline: dispatch safety; opinionated profile; relational peers; one decoder contract). This tree is kept
> unchanged as the archive (commit `f2479be2`). Statements below about C1/C2/C3 as the goal describe the archive.

Pinned versions: Elasticsearch `3087140d6f7a` (`~/src/elasticsearch-main`), Netty `4.1.142.Final` (`173ddd58ba`, `~/src/netty`).

## 1. Goal

Show, with machine-checked proofs where possible, that Elasticsearch's HTTP/1.1 server behaves as the HTTP standards (RFC 9112, RFC 9110, and the RFCs they rely on) require.

- **First target.** For every byte stream arriving on an Elasticsearch HTTP port:
  - **C1** if it is `stream_malformed` (under a chosen requirement selection and leniency configuration) Elasticsearch answers with the prescribed 4xx status (400 unless the requirement row says otherwise) **and closes the connection** (RFC 9112 §2.2 ¶9);
  - **C2** if it is `stream_well_formed` it is not rejected at the HTTP-syntax layer (REST-level answers such as 404 are fine);
  - **C3** if it is `stream_incomplete` Elasticsearch does not answer prematurely.
- **General goal.** C1-C3 are the first instances of a general claim: Elasticsearch, as a server on a TCP connection, satisfies the server-side requirements of the HTTP RFCs. The framework must make it routine to add further requirements later (response framing, connection management, pipelining order, `Expect`, `Host`, status codes, protocol-level method and header semantics).

## 2. Decisions and constraints

- Scope: HTTP/1.1 on the plain-text REST port. Out of scope: TLS, the security header-validator plugin, response compression, HTTP/2+.
- **Strict parser, no leniency.** The target for Elasticsearch is a strict parser: C1 is stated against `no_leniency`. A construct that a lenient parser would accept or repair (bare CR, obs-fold, leading CRLF, extra whitespace lines, lenient separators, ...) must be rejected with 400 and close, because lenient recipients can diverge from strict ones (`Leniency_Divergence.thy`). Where Netty accepts or repairs such a construct, that is an assumed fix (AF-nn), not an exemption; the leniency flags and the divergence theory remain as analysis tools and justification.
- The Isabelle model and proofs are the long-term artefacts and come first.
- **No Java tests or harness code are written.** Dynamic checking is described only in `TEST_PLAN.md`.
- **Bugs are documented, then we proceed as if fixed.** The implementation model encodes the intended (fixed) behaviour; every assumed fix is recorded in `ASSUMED_FIXES.md` and marked in the theories so the as-shipped variant could be recovered.
- MUST and SHOULD requirements are individually selectable (`requirement_table`, selection predicate), leniencies are explicit flags.
- Traceability is mandatory: every model definition quotes the Java source with `file:line` (and Netty tag); every spec definition quotes the RFC with section.
- Isabelle checking is done through the jEdit MCP tools only (command-line builds are too slow); watch for looping proof steps and cancel them promptly; avoid bare `auto`/`blast`/`eval+` on big terms.
- **Long-term maintainability.** These artefacts will be maintained for years, so: prioritise human-interpretability, fidelity to the Java (mirror the Java structure, one Isabelle definition per Java method or state where practical, same control flow) and traceability (verbatim Java and RFC quotes with `file:line` and section); use descriptive names for definitions, lemmas, files and ids (for example `decoder_read_header_state`, not `step2`; `content_length_list_rejected`, not `lemma3`); human-interpretability covers the overall structure of the proofs as well as individual definitions: each conformance theorem is stated in plain terms and its proof is organised as a readable argument (named intermediate lemmas for each Java state or handler, Isar structure with commentary linking steps to the requirement and the Java), with a top-down overview in the theory header so a reader can follow why the conformance claim holds; avoid abbreviations and opaque numbering except for the stable requirement and assumed-fix ids.
- Work is done by subagents in bulk; the coordinating session reviews, checks Isabelle, and commits at milestones (small commits are fine).

## 3. What exists (phase 1, committed)

Session `Elasticsearch_HTTP` in `isabelle/http`: ABNF deep embedding and matcher; transcriptions of RFC 5234, 3986, 9110, 9112; tagged requirement table (`REQUIREMENTS.md`, `Predicates.thy`) with leniency flags; `malformed_request`; stream classes `stream_well_formed` / `stream_incomplete` / `stream_malformed` and framing (`Framing.thy`). Known gaps are listed in `README.md`.

## 4. The implementation, as surveyed

Pipeline built in `modules/transport-netty4/.../Netty4HttpServerTransport.java` (about L381-470), in order:

1. `HttpRequestDecoder(maxInitialLineLength, maxHeaderSize, maxChunkSize)` (Netty `HttpObjectDecoder`, 1447 lines). ES uses the 3-argument constructor, so `HttpDecoderConfig` defaults apply. A bad message yields an `HttpRequest` with `decoderResult().isFailure()`, after which the decoder is in `BAD_MESSAGE` and discards input. **Netty itself neither responds nor closes.**
2. Optional `header_validator`, `Netty4HttpFlowControlHandler`, `HttpContentDecompressor`, `HttpResponseEncoder`.
3. `Netty4HttpContentSizeHandler` (Expect other than `100-continue` gives 417 and close; oversize gives 413 and close; decoder failures are passed on).
4. `Netty4EmptyChunkHandler`, `Netty4HttpPipeliningHandler` (turns a decoder failure into a `Netty4HttpRequest` carrying the exception).
5. `AbstractHttpServerTransport.handleIncomingRequest` (`RestRequest.request`, `dispatchBadRequest`, `DefaultRestChannel`, `Connection: close` around L729).

Open question central to C1: where, and whether, the connection is closed after a decoder failure. Likely divergences to probe: bare LF and leading CRLF, obs-fold, non-token method characters, request-target validation, whitespace before the colon, Content-Length list/sign parsing, chunk-size and chunk-extension parsing, Host requirements, unknown Transfer-Encoding, HTTP/1.0 with Transfer-Encoding, and REST-layer 400s that may not close.

## 5. Architecture

- **Connection traces.** The spec is extended from "request grammar" to connection behaviour: a connection is an input byte stream, an output byte stream and close events. Each requirement row becomes a predicate over such traces (`conforms cfg sel trace`). `malformed_request` is one family (malformed input implies 4xx and close).
- **Reactive implementation model.** Netty plus ES transport is modelled as a deterministic machine `step : state -> event -> state x outputs`. Events: bytes in (arbitrary segmentation), timer, write completed, REST response ready. Outputs: bytes out, close. Conformance is "every reachable trace satisfies `conforms`".
- **Contracts for the REST layer.** The REST layer (handlers producing status, headers, body) is the environment, with a stated contract per requirement. Requirements are proved of the transport layer given the contract, or recorded in `CONTRACTS.md` as obligations on the REST layer.
- **Requirement-indexed coverage.** A matrix in the README: requirement row, spec predicate, implementation model, proof status, contract used, assumed fix. A new requirement is a new row, predicate and lemma.

## 6. Detailed steps

Steps are grouped into phases; each ends in a commit. Subagents do the bulk of each step; Isabelle checking is done in the main session.

### Phase A - reconnaissance (read-only)

- **A1. Decoder configuration.** Read `HttpDecoderConfig` and `HttpRequestDecoder` at 4.1.142 and ES's construction of the decoder; record the effective value of every option (validateHeaders, strict line parsing, duplicate Content-Length handling, partial chunks, limits and their ES defaults and settings). Output `conformance/IMPLEMENTATION_NOTES_DECODER.md`, `conformance/IMPLEMENTATION_NOTES_ES.md`, `conformance/COVERAGE_MATRIX.md`, section "Decoder".
- **A2. Decoder walk-through.** For each `HttpObjectDecoder` state, document inputs, checks, transitions and failure exceptions with `file:line` (`SKIP_INITIAL_LINE_CHARS`, `READ_INITIAL`, `READ_HEADER`, fixed-length, chunked states, `BAD_MESSAGE`), plus `splitInitialLine`, `splitHeader`, `HttpUtil` helpers, header name/value validators, `HttpMethod` / `HttpVersion` parsing.
- **A3. ES handler chain.** For each handler in the pipeline, document what it can emit (status, headers, close) and when; trace precisely how a decoder failure becomes a response and whether the connection is closed (`dispatchBadRequest`, `RestController`, `DefaultRestChannel`, pipelining handler close-after-write).
- **A4. Environment settings.** List ES settings that change behaviour (`http.max_*`, read timeout, compression, pipelining depth, TLS, validator) and fix the configuration profile the proofs assume.
- **A5. Candidate divergences.** Walk the decoder and handlers against `REQUIREMENTS.md` rows; draft `ASSUMED_FIXES.md` entries (id, rows, `file:line`, behaviour, assumed fix) for each suspected non-conformance. Mark each as suspected until the proof step settles it.

### Phase B - specification extension (phase 1b)

- **B1. Re-triage server-side rows.** In `REQUIREMENTS.md`, reclassify response and connection obligations (previously out of scope) into: in scope as a trace predicate / REST-layer contract / out of scope with reason. Priority order: (i) malformed input implies 4xx and close; (ii) response framing, connection close and keep-alive, pipelining order; (iii) `Expect`, `Host`, status-code requirements; (iv) protocol-level method and header semantics that ES implements; (v) the rest.
- **B2. Response grammar (minimal, done).** Only what C1 needs to recognise a 4xx status line is used; `RFC/RFC9112_Response.thy` also holds a small response-head transcription, but further response-side modelling (response framing, keep-alive, pipelining order) is deferred: the work focuses on request handling.
- **B3. `Trace.thy`.** Define connection traces, the `conforms` predicate, selection/leniency parameterisation, and embed the existing request-side classification (stream classes) as the input-side view of a trace.
- **B4. Priority-(i) family.** Define the "malformed input implies 4xx and close" predicate per requirement row (status from the row, close origin per A-12 in `REQUIREMENTS.md`), plus the C2 and C3 predicates.
- **B5. Phase-1 gaps.** Prove chunked prefix-freeness (`chunked_body_decodes`) and the bare-LF stream lemma listed in `README.md`, since the implementation proofs need them.
- **B6. Desynchronisation-risk family.** Define the framing outcome of a stream under a leniency configuration (malformed, incomplete, or complete request with its length and parse) and a *divergent* stream (two leniency configurations, over all combinations of the leniency flags, give different outcomes). Prove conservativity (a stream that is well-formed under no leniency has the same outcome under every leniency, so divergent streams are strict-malformed), and state the conformance predicate: a divergent stream must receive a 4xx response and the connection must be closed, independently of the `rq_close` tag of the violated rows. These streams are risky (request smuggling between recipients with different leniencies) even where a row only says "reject". The definition is parameterised so that Netty's own variants can be added to the family.

### Phase C - decoder model

- **C1. Byte-level utilities.** Model Netty's line parsers (`LineParser`, `HeaderParser`, length limits, CR/LF handling), header-name and header-value validation, and `HttpUtil` content-length / transfer-encoding helpers, with Java quotes.
- **C2. Whole-buffer decoder.** Model `HttpObjectDecoder` on a complete input as a function to the sequence of emitted objects with `decoderResult`, encoding the assumed fixes (tagged).
- **C3. Model examples.** Reproduce Netty's `HttpRequestDecoderTest` expectations as Isabelle examples (cite the test names); add examples for each requirement row.
- **C4. Streaming and segmentation.** Model input as a list of arbitrary chunks with the decoder's cumulation behaviour; prove equivalence to the whole-buffer function (segmentation independence).

### Phase D - Elasticsearch pipeline model

- **D1. Handler models.** Model `Netty4HttpContentSizeHandler`, `Netty4EmptyChunkHandler`, `Netty4HttpPipeliningHandler` and the relevant parts of `AbstractHttpServerTransport` / `DefaultRestChannel` as event handlers producing outputs.
- **D2. Reactive machine.** Compose decoder and handlers into the `step` machine of section 5, including `HttpResponseEncoder`'s output bytes and close handling.
- **D3. REST-layer contract.** State the environment contract (what a REST response object may contain, when it is delivered) and list the assumptions in `CONTRACTS.md`.

### Phase E - conformance proofs

- **E1. C1, decoder level.** One lemma per requirement row: `stream_malformed` because of that row implies the decoder emits a failure. Unproved rows form an explicit exception list. A failed proof means a transcription error or a real bug: re-read the Java; if real, add or confirm the `ASSUMED_FIXES.md` entry, encode the fix and continue.
- **E2. C1 and desynchronisation family, pipeline level.** Decoder failure implies a 4xx response with the row's status and the connection is closed (`pipeline_400_and_close`).
- **E3. C2 and C3.** Well-formed requests are not rejected at the syntax layer; incomplete input produces no premature response, up to documented leniencies.
- **E4. Request-side families beyond malformed input (response-side families deferred).** For each family in the B1 order: define the trace predicate, prove it of the machine given the contracts, record exceptions and contract obligations.
- **E5. Coverage matrix.** Fill in the matrix (now `COVERAGE_MATRIX.md`, generated by `coverage_matrix.py`; README links to it) (row, spec predicate, model, proof, contract, assumed fix; proved / exception / contract / out of scope).

### Phase F - review and documentation

- **F1. Independent line-by-line check.** A separate agent re-checks every model definition against the Java source and every spec definition against the RFC text; discrepancies are fixed and logged in a hand-check section of the README.
- **F2. `TEST_PLAN.md`.** A written plan only, no code, for dynamic checking: an executable oracle from `export_code`; grammar-directed and mutation-based input generation tagged by requirement row; Tier 1 in-process `EmbeddedChannel` with the decoder configured as ES does; Tier 2 real transport over a socket checking "4xx and close"; randomised TCP segmentation; comparator and discrepancy-log format; model-versus-real agreement criteria; seed inputs per requirement row; conversion of confirmed bugs to JUnit tests.
- **F3. Final report.** `ASSUMED_FIXES.md` as the bug list, proof status, remaining gaps, and the upstreaming decision for the user (nothing is sent upstream without approval).

## Status

Done (30 theories, `ROOT` checks with no errors):

- **Head characterisation (delimited defects, done).** Component theories `Line_Terminator_Agreement`, `Request_Line_Agreement`, `Field_Line_Agreement`, `Header_Block_End`, `Head_Phases`, `Head_Characterisation` (headline `es_c1_headline_for_delimited_head_defects`, one hypotheses predicate). Timeliness exceptions (a)-(c) documented with by-eval examples. Per-row theorems are now short corollaries in `Conformance_C1_Rows` and the clean-head scaffolding is deleted (Bridge/Segmentation/Request_Line keep only the head-phase infrastructure). Remaining: bare LF classes, defects not yet followed by the empty line, framing and body phases.
- **Strict-parser switch (done in the decoder, C1 stated against `no_leniency`).** AF-20..AF-22 with variant flags and as-shipped/fixed examples; trace theorems for 2.2-04 (request line), 5.2-02 and leading CRLF pending; next: characterisation of accepted heads (proposal awaiting approval).
- **A, B, C, D.** Survey, spec extension (`Connection_Trace`, `Leniency_Divergence`, response grammar), decoder model (`Netty_Http_Object_Decoder`, variant switches `netty_fix_*`), pipeline handlers and connection machine (`es_fix_*`, `es_machine_behaviour`), `CONTRACTS.md` (K-STATUS .. K-PARSE), `ASSUMED_FIXES.md` AF-01..AF-19.
- **Framing characterisation (first pass, decoder-step level).** `Impl/Elasticsearch_Http_Framing_Agreement`: Content-Length and Transfer-Encoding defects make the decoder's header-finish steps fail (`es_framing_defect_fails_content_length_then_transfer_encoding`), AF-24 added. Remaining: framing doom invariant / all-segmentation lift and K-EARLY-blocked trace rows, HTTP/1.0 + TE, R9112-6.3-02, chunk syntax and trailers (AF-02/08/09).
- **Framing accumulation lemma (done).** `Impl/Elasticsearch_Http_Header_Accumulation`: `es_header_block_accumulates` shows the handler/finish accumulate exactly `req_fields`, with the case-folded name link; this discharges the field-value-link hypothesis of `Framing_Agreement` at handler level. Remaining: chunk syntax and HTTP/1.0+TE / R9112-6.3-02.
- **Framing lift (done).** `Impl/Elasticsearch_Http_Head_Doom` (doom locale `es_head_doom`, generalising `es_hc_read_initial_on_prefix`) and `Impl/Elasticsearch_Http_Framing_Lift`: R9112-6.3-04/-05 hold for every segmentation (`es_decoder_fails_first_head_of_framing_defect`) and at trace level (`es_c1_headline_for_framing_defects`), under `es_framing_lift_hypotheses`. `Head_Phases` is not refactored onto the locale (it works and the two read differently: the head doom is a single-line property, the framing doom needs the accumulated headers); the clash of `es_call_decode_loop_of_empty_buffer` would also need resolving.
- **R9112-6.3-02 and chunk-size (done, first cut).** 6.3-02 (TE with CL) joins the framing lift as a `failing` request (`es_framing_failing_request`; `es_c1_trace_of_transfer_encoding_with_content_length`); HTTP/1.0+TE is an example only. `Impl/Elasticsearch_Http_Chunk_Size_Agreement` proves the chunk-size numeric agreement (`es_chunk_size_line_iff`) at decoder-step level. Remaining: trailers (AF-09) and trace-level statements for body phases (blocked by K-EARLY).
- **Body-phase rejection (T2, confirmed by the user).** `Impl/Elasticsearch_Http_Body_Phase_Rejection`: pipeline-level chain failed content -> 400 + close (or only the close if the response was written), weaker trace predicate `es_body_defect_closed`. All-segmentation trace lift for an invalid chunk-size line/extension: `Impl/Elasticsearch_Http_Chunked_Doom` + `Impl/Elasticsearch_Http_Chunked_Defect_Machine` (`es_c1_chunked_defect_machine`). Gaps: over-long size line, bad chunk terminator, bad trailer, first size line failing while the request is held (payload 0), head link to the doom invariant (premise), first request only, liveness of a queued 400.
- **Chunk extensions (done, decoder-step level).** `Impl/Elasticsearch_Http_Chunk_Extension_Agreement`: the AF-08 automaton accepts exactly `chunk_ext` (`es_ext_automaton_iff_chunk_ext`; soundness by a per-state invariant, completeness by one lemma per grammar rule) and the extension check plus `netty_get_chunk_size` accept exactly `chunk-size [ chunk-ext ]` (`es_chunk_size_line_with_extensions_iff`). Finding: the first version of the automaton accepted trailing whitespace after an extension; fixed in `Netty_Decoder_Utilities` (state `Netty_ext_quoted_end`, `Name_end`/`Value_end` not accepting). Trailers (AF-09): `Impl/Elasticsearch_Http_Trailer_Agreement` proves the rejection direction (a trailer line outside the grammar makes the decoder throw) at decoder-step level; acceptance is not proved. The K-EARLY note in `CONTRACTS.md` lists the two candidate tightenings awaiting decision.
- **E1/E2 (first cuts).** C1 framework `es_c1_of_covered_streams`; rows proved end to end for all segmentations (now as corollaries of the characterisation, `Conformance_C1_Rows`): R9112-5.1-01, R9110-5.5-04 (not continuation lines), R9112-C.1-01, and the request-line Grammar row R9112-2.2-10 (method, target under AF-03, version). Resumability and limits invariants proved for the real decoder (`netty_limits_ok`, `netty_limits_ok_initial`). Remaining rows are in `es_c1_row_exceptions`.
- **E5.** `COVERAGE_MATRIX.md` (44 Part A rows, 35 table rows).
- **F2 (partly).** `TEST_PLAN.md` exists.

Remaining:

- E1: widen the scope beyond delimited defects (bare LF, undelimited defects); body-phase rows (chunk size, trailers; need a K-EARLY strengthening and AF-02/AF-08); Host (AF-04); framing rows (AF-01, AF-07, AF-16); limits with 414/501 statuses (AF-05, AF-18).
- E3: C2 for the head is proved on the decoder for all segmentations (`Head_Completeness`, `es_head_accepted_for_all_segmentations`; premise `es_ok_stage_block`). Machine level: `Conformance_C2_Head` (`es_c2_head_machine`). `Head_From_Spec` derives the line part of the premise from `parses_field_line`; the end-of-block (Host/CL/TE) and budget premises stay explicit. T2 (confirmed by the user) at machine level: `Conformance_T2` (`es_t2_machine_step`, conditional on the decoder emitting the failed content). Content-Length body: `Body_Acceptance` (`es_c2_fixed_body_complete`, `es_c3_fixed_body_incomplete`, all segmentations, from the invariant `es_fixed_body_invariant`, which `es_c2_content_length_request` derives from the head decode step; the segmentation link is `Head_Completeness.es_ok_read_all_head_post_state` (decoder post-state: the emitting read is exactly `netty_decode_read_header`, earlier reads silent, later reads empty) and `Body_Acceptance.es_c2_content_length_request_from_bytes` (machine run from the client's reads to the invariant; the Content-Length framing of the header block is an explicit hypothesis; the head must end the input). Head-phase C3: `Body_Acceptance.es_c3_head_prefix_machine`. Chunked body: decoder-level C2/C3 for all segmentations in `Chunked_Acceptance` (`es_c2_chunked_body_decoder`, `es_c3_chunked_body_prefix_decoder`; empty trailers only); pipeline/machine lift open. Documented gap: decoder-state link for `framing` deferred (hypothesis). Open (bytes after the head in the same read, trace-level `well_formed_input_not_rejected_by_syntax`): end-of-block derivation, chunked-body C2, the trace-level C2, the body-defect lift for all segmentations.
- E3 (e): `Conformance_C2_Trace` states C2 at trace level (`es_silent_run_is_c2`, `es_c2_content_length_request_trace`, `es_c2_chunked_request_trace`); `Chunked_Machine` lifts the chunked body to the machine (held request released by the first content; budget on payload). Gaps: the chunked head-to-invariant link (named premise `head_run`), bytes after the body in the same read (d), non-empty trailers, `framing` decoder link.
- E3 (chunked head): `Chunked_Head` discharges `head_run` (`es_c2_chunked_request_from_bytes`), under the named premise `head_state` (not derived from field lines, like `framing`). (d), bytes after the head/body in the same read, remains a documented gap: the machine lemmas assume the decoder buffer is empty after the last emission; the next request would need the invariants re-established from the post-state (`es_machine_run_from_append` composes complete requests once each is stated from a ready decoder state, which `es_c2_*_trace` give: decoder in `Netty_skip_initial_line_chars`, empty buffer, open channel, but with a non-initial pipeline).
- E3 (d): `Connection_Induction` proves the induction over a sequence of complete requests and the connection-prefix C2 (`es_c2_connection_prefix`) with the step as a named premise `es_ready_step`. Open: derive it (pipeline lemmas for an arbitrary ready pipeline; decoder after a request is `netty_reset_now` with unchanged parser limits).
- E4: request-side families beyond malformed input (Expect/100-continue, 413, 405 contract).
- F1 (independent line-by-line review) and F3 (final report; nothing is sent upstream without approval).

## 7. Deliverables (all under `isabelle/http/`)

`conformance/PLAN.md` (this file), `conformance/IMPLEMENTATION_NOTES_DECODER.md`, `conformance/IMPLEMENTATION_NOTES_ES.md`, `conformance/COVERAGE_MATRIX.md`, `conformance/ASSUMED_FIXES.md`, `conformance/CONTRACTS.md`, `conformance/TEST_PLAN.md`; theories under `Impl/` (decoder, pipeline, proofs) and the spec extension (`Trace.thy`, response grammar); updated `ROOT`, `README.md`, `REQUIREMENTS.md`.

## 8. Risks

- A hand-built model of Java can diverge from the Java; mitigated by line-cited transcription, the Netty-test examples and the independent review (F1).
- The streaming decoder: TCP segmentation must be universally quantified or shown irrelevant (C4).
- Netty checks bytes with ad-hoc code while the spec is grammar-based; character-class lemmas will be needed.
- ES may answer 4xx for syntax problems after the decoder (for example URI decoding); the C2 boundary must be stated against the REST-layer contract.
- Proof-engine performance: keep proofs explicit and modular, check often, cancel looping steps.
