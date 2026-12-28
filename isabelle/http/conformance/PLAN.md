# Plan (phase 2): Checking Elasticsearch's HTTP stack against the Isabelle HTTP spec

## Status of phase 1 (done, committed on `2026/12/28/http-conformance`)
`isabelle/http` (session `Elasticsearch_HTTP`) defines: ABNF deep embedding + matcher; RFC 5234/3986/9110/9112 grammars;
tagged requirements (`requirement_table`, MUST/SHOULD, 7 leniency flags); `malformed_request cfg sel raw`;
stream classes `stream_well_formed` / `stream_incomplete` / `stream_malformed` (`Framing.thy`).

## Problem (first target; see 'Long-term scope' below for the general claim)
Establish, with evidence from "found bugs" up to "proved", that for every byte stream on an ES HTTP port:
- **C1** if the stream is `stream_malformed` (under a chosen requirement selection + leniency config), ES answers 400 (or the status the
  requirement row prescribes) **and closes the connection** (RFC 9112 §2.2 ¶9; per-row close origin A-12);
- **C2** if it is `stream_well_formed`, ES does not reject it at the HTTP-syntax layer (no false 400s; REST-level 404 etc. is fine);
- **C3** if it is `stream_incomplete`, ES does not answer prematurely (it waits, subject to read timeout).
C1 is the headline; C2/C3 prevent a vacuous "reject everything" and expose interoperability bugs.

## Long-term scope: beyond malformed requests (user feedback)
The headline target (C1) is only the first instance of a general claim: **ES, as a server on a TCP connection, satisfies the server-side requirements of RFC 9110/9112 (and 7405/5234/3986 where relevant)**.
The plan is therefore built around a general, requirement-indexed conformance framework, not a one-off malformed-request proof:
- **Connection-level specification, not just a request grammar.** Extend the spec to a *trace* model: a connection is a pair (input byte stream, output byte stream) plus close events, and each
  requirement row becomes a predicate over such a trace (`conforms cfg sel trace`). `malformed_request` becomes one family inside it ("input malformed => output starts with 4xx and connection closed").
  Other families (all already triaged in `REQUIREMENTS.md`, currently marked server-response/out-of-scope, to be re-opened as in-scope in a new phase 1b):
  response grammar (status-line, field-line, chunked/Content-Length framing of responses, RFC 9112 §4, §6, §7), response framing correctness (6.2/6.3: no body for HEAD/1xx/204/304, Content-Length consistency,
  no CL+TE), Connection management (§9: `Connection: close` handling in both directions, persistence, closing after response to bad requests, keep-alive/HTTP/1.0), pipelining (§9.3: responses in request order, no response reordering),
  `Expect: 100-continue` (RFC 9110 §10.1.1), `Host`/missing Host => 400 (RFC 9112 §3.2), 505, 501/411/413/414/431 status requirements, method semantics that are protocol-level (HEAD mirrors GET headers, OPTIONS *, `Allow` with 405, 
  `Content-Length`/`Content-Type` header rules, `Date` header (RFC 9110 §6.6.1), `Server`, `Vary`, conditional requests / ranges only if ES implements them (decide per row).
- **Responsibility split via explicit contracts.** ES = Netty codec + ES transport + REST layer. The proofs treat the REST layer (handlers producing status/headers/body) as an *environment* with a stated contract
  (e.g. "yields a response object whose headers satisfy P"); each requirement is then proved of the transport layer given the contract, or recorded as an obligation on the REST layer (`CONTRACTS.md`). This lets us claim conformance of layers incrementally and see exactly which rows depend on REST-layer behaviour (e.g. `Allow` on 405 is REST-layer; framing and close are transport-layer).
- **Requirement-row-indexed coverage**: one coverage matrix (row x {spec predicate, impl model, proof status, contract used, assumed fix}) in `README.md`; adding a new requirement later means adding a row, a predicate and a lemma, without restructuring.
- **Reusable model structure**: the implementation model is a deterministic reactive machine `step : state -> event -> state x outputs` (events: bytes in, timer, write completed, REST response ready; outputs: bytes out, close), with a generic
  refinement statement "every reachable trace satisfies `conforms`". C1/C2/C3 and the response-side families are all instances (invariants / trace properties), and the same machine supports later liveness-ish claims under stated fairness assumptions.

## What the implementation looks like (survey)
Netty 4.1.142.Final (`~/src/netty`, tag `netty-4.1.142.Final`, `173ddd58ba`) + ES `modules/transport-netty4` (`~/src/elasticsearch-main`, `3087140d6f7a`).
Pipeline in `Netty4HttpServerTransport.java` (~L381-470):
1. `HttpRequestDecoder(maxInitialLineLength, maxHeaderSize, maxChunkSize)` (Netty `HttpObjectDecoder`, 1447 lines). ES uses the 3-arg constructor, so the
   `HttpDecoderConfig` defaults (validateHeaders, strictLineParsing, allowDuplicateContentLengths, allowPartialChunks, ...) must be read exactly.
   Bad input yields an `HttpRequest` with `decoderResult().isFailure()`, then the decoder sits in `BAD_MESSAGE` discarding input. **Netty itself does not close or respond.**
2. optional `header_validator` (security plugin) -> `Netty4HttpFlowControlHandler` -> `HttpContentDecompressor` -> `HttpResponseEncoder` ->
   `Netty4HttpContentSizeHandler` (Expect: non-100-continue => 417+close; oversize => 413+close; passes decoder failures on) -> `Netty4EmptyChunkHandler` ->
   `Netty4HttpPipeliningHandler` (turns a decoder failure into a `Netty4HttpRequest` carrying the exception) ->
   `AbstractHttpServerTransport.handleIncomingRequest` (`RestRequest.request`, `dispatchBadRequest`, `DefaultRestChannel`; `Connection: close` ~L729).
3. Open question central to C1: **where/whether ES closes the connection after a decoder failure** (trace `dispatchBadRequest` -> `RestController` -> `DefaultRestChannel` close/keep-alive -> pipelining handler close-after-write).
Likely divergences to probe: bare LF / leading CRLF skipping, obs-fold, non-token method characters, request-target validation (Netty validates little), whitespace before colon,
Content-Length list/sign parsing, chunk-size/extension parsing, Host requirements, unknown TE, HTTP/1.0 + TE, REST-layer 400s (bad URI/params) that may not close.

## Decisions (from user)
- **Focus on the Isabelle model and proofs** (the long-term artefacts). Layer A below is demoted to a *written test plan*; **no Java tests or harness code are written**.
- **Bugs found are documented, then we proceed as if fixed**: the Isabelle implementation model represents the *intended/fixed* behaviour, with every assumed fix recorded
  (`isabelle/http/conformance/ASSUMED_FIXES.md`: id, requirement row(s), Netty/ES `file:line`, observed behaviour, assumed fix, and the model definition that encodes the fix,
  marked in the theory with a tag so a "as-shipped" variant could be recovered). Proofs are then about the fixed implementation.

## Approach (revised)
### Layer B (primary) - Formal model of the implementation in Isabelle, and conformance proofs
1. New theories `isabelle/http/Impl/`, hand-transcribed with the same traceability as the RFC theories (quote Java `file:line` + Netty tag/commit):
   - `Netty_HttpObjectDecoder.thy`: state machine (`SKIP_INITIAL_LINE_CHARS`, `READ_INITIAL`, `READ_HEADER`, `READ_FIXED_LENGTH_CONTENT`, `READ_CHUNK_SIZE`, `READ_CHUNKED_CONTENT`, `READ_CHUNK_DELIMITER`, `READ_CHUNK_FOOTER`, `BAD_MESSAGE`),
     `LineParser`/`HeaderParser` with length limits, `splitInitialLine`, `splitHeader`, `HttpUtil.getContentLength`/`isTransferEncodingChunked`, header name/value validators, `HttpMethod`/`HttpVersion` parsing.
     Input is a list of arbitrary byte chunks (segmentation); result is the emitted HttpObject sequence with decoderResult.
   - `ES_Pipeline.thy`: ES handlers reduced to decoder output -> {dispatched | (status, close?)}; REST layer is a stated black-box assumption.
2. **Conformance theorems** against `malformed_request` / `stream_*`:
   - `decoder_rejects_malformed` (C1, decoder level): modular, **one lemma per requirement row**, so unproved rows form an explicit exception list;
   - `decoder_accepts_wellformed` (C2) and `decoder_waits_on_incomplete` (C3), up to documented leniencies;
   - `pipeline_400_and_close`: decoder failure => 400 + close.
   Hard parts: universal quantification over TCP segmentation (first prove the decoder equals a whole-buffer function, then reduce); byte-class checks vs. ABNF (`token`, `field-value`, `request-target` need character-class lemmas);
   chunked prefix-freeness (also closes the phase-1 gap).
3. A failed proof for a row means either a model-transcription error or a real bug: re-read the Java, and if real, add an `ASSUMED_FIXES.md` entry, encode the fix, continue.
4. Model fidelity without running code: every definition carries the Java quote + `file:line`; a second reviewer pass (separate subagent) re-checks each definition against the Java source line by line ("hand-check" log in the README); examples in the model reproduce Netty's own `HttpRequestDecoderTest` expectations (transcribed with test names cited).

### Layer A (secondary, document only) - `TEST_PLAN.md`
A written plan (no code) for how the model's fidelity and the conformance claims could later be checked dynamically:
executable oracle from `export_code`; grammar/mutation input generation tagged by requirement row; Tier 1 `EmbeddedChannel` with Netty `HttpRequestDecoder` configured as ES; Tier 2 real transport over a socket for "400 + close";
comparator and discrepancy log format; randomised TCP segmentation; model-vs-real agreement criteria; the list of seeds per requirement row; regression conversion to JUnit. Stored at `isabelle/http/conformance/TEST_PLAN.md`.

## Work packages (subagents do bulk work; main session coordinates; small commits at milestones; Isabelle checking via jEdit MCP in the main session)
0. **Phase 1b spec extension** (precedes/overlaps 3-6, driven by priority order): add `Trace.thy` (connection traces, `conforms`), response grammar theory (`RFC9112` responses: status-line, response framing), and re-triage the server-side rows in `REQUIREMENTS.md`
   into in-scope (with predicates over traces) vs. REST-layer contract vs. out of scope. Priority order: (i) malformed => 4xx+close [first target]; (ii) response framing + connection close/keep-alive + pipelining order; (iii) Expect/Host/status-code requirements; (iv) method/header semantics ES implements; (v) the rest.
1. Recon (read-only): exact `HttpDecoderConfig` for ES's 3-arg constructor; trace decoder-failure -> response -> close; every handler that can emit a status; settings affecting behaviour (`http.max_*`, read timeout, compression, TLS, validator). Output `conformance/IMPLEMENTATION_NOTES.md` with `file:line`.
2. Candidate-divergence review (read-only): walk `HttpObjectDecoder` against the requirement table; draft `ASSUMED_FIXES.md` with each suspected non-conformance.
3. `Netty_HttpObjectDecoder.thy`: whole-buffer (non-streaming) model + examples from `HttpRequestDecoderTest`.
4. Streaming/segmentation model and the equivalence-to-whole-buffer theorem.
5. `ES_Pipeline.thy` as a reactive machine (input bytes, REST responses, timers) with outputs (bytes out, close) incl. `HttpResponseEncoder`/`DefaultRestChannel`/pipelining handler; the 400 + close theorem; then response-side families per the priority order in WP0.
6. Row-by-row conformance theorems (C1, then C2, C3, then response-side families) with the exception list; `CONTRACTS.md` for REST-layer obligations; coverage matrix in README.
7. Independent line-by-line re-check of the model against the Java; fix discrepancies.
8. `TEST_PLAN.md`; final report (bug list = `ASSUMED_FIXES.md`, proof status, remaining gaps).

## Risks
- Hand-built model of Java can diverge from the Java; mitigated by differential validation and line-cited transcription.
- Streaming decoder: TCP segmentation must be universally quantified or shown irrelevant.
- Oracle performance and `code abort` rows.
- ES may answer 4xx for syntax issues after the decoder (e.g. URI decoding), complicating the C2 boundary.
