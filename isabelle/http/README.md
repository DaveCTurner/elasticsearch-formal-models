# HTTP/1.1 request grammar and conformance requirements (Isabelle/HOL)

> **Superseded in direction.** A new development, planned in `../http-v2/conformance/PLAN.md`, will replace this one
> (new headline: dispatch safety; opinionated profile; relational peers; one decoder contract). This tree is kept
> unchanged as the archive (commit `f2479be2`). Statements below about C1/C2/C3 as the goal describe the archive.

Session `Elasticsearch_HTTP`. Goal: a definition of "malformed HTTP/1.1 request" that is faithful to
RFC 9112 (and the RFCs it imports) and traceable to the standards text, as the basis of a proof that
Elasticsearch answers a malformed request with `400 Bad Request` and closes the connection.

A request is *malformed* iff it is not *well-formed*: it is not in the ABNF language, or it violates
one of the enabled prose requirements (MUST, MUST NOT, SHOULD, SHOULD NOT).

The anchor for this definition is RFC 9112 §2.2 (https://www.rfc-editor.org/info/rfc9112/#section-2.2-9):

> When a server listening only for HTTP request messages, or processing what appears from the start-line to be
> an HTTP request message, receives a sequence of octets that does not match the HTTP-message grammar aside from
> the robustness exceptions listed above, the server SHOULD respond with a 400 (Bad Request) response and close
> the connection.

So "malformed by grammar" means: not in the `HTTP-message` language, **modulo the robustness exceptions** listed in
§2.2 (bare LF as line terminator, ignoring leading empty lines, whitespace-preceded lines after the start-line) and
§3 / §5.2 (lenient request-line whitespace, obs-fold); these are modelled as explicit, individually switchable
leniency options. Rejections that are prose requirements rather than grammar failures (Host, whitespace before the
colon, framing errors) are tagged individually; "400 *and close*" for those is an extension of this sentence unless
the RFC itself says close (see `REQUIREMENTS.md`, A-12).

Scope: HTTP/1.1 **requests only**. Responses, caching, TLS and HTTP/2+ are out of scope.

Sources (pinned): RFC 9112 (HTTP/1.1), RFC 9110 (HTTP semantics), RFC 5234 (ABNF), RFC 7405 (`%s`/`%i`),
RFC 3986 (URI). Plain text copies are used for quotation and line references.

## Layout

| Directory       | Contents |
|-----------------|----------|
| `ABNF/`         | Deep embedding of ABNF, its language semantics, an executable matcher proved correct against it. |
| `RFC/`          | Hand transcription of the grammar rules, one theory per RFC, in the order of the RFC. |
| `Requirements/` | Prose (non-ABNF) requirements as individually tagged predicates; the framing/stream model. |
| `Impl/`         | Models of Netty's HTTP decoder, Elasticsearch's pipeline handlers and the connection machine, and the conformance (C1) proofs. |
| `wip/`          | Unfinished theories, not listed in `ROOT`. |
| `REQUIREMENTS.md` | Triage of every MUST/SHOULD sentence: how each is handled. |
| `conformance/PLAN.md` | Plan for checking Elasticsearch/Netty against these theories (implementation model, conformance proofs, test plan); its "Status" section says what is done. |
| `conformance/COVERAGE_MATRIX.md` | Requirement-indexed coverage matrix: for every Part A requirement and every `requirement_table` row, the spec predicate, implementation model, proof (or exception / contract / out of scope), assumed fix and status. Generated and name-checked by `conformance/coverage_matrix.py`. |
| `conformance/ASSUMED_FIXES.md`, `CONTRACTS.md` | The assumed fixes AF-01..AF-22 (strict-parser policy: leniencies are deviations; as-shipped vs assumed-fixes variant switches) and the REST-layer contract K-STATUS .. K-PARSE. |
| `conformance/IMPLEMENTATION_NOTES_DECODER.md`, `IMPLEMENTATION_NOTES_ES.md`, `REQUIREMENTS_SERVER.md`, `TEST_PLAN.md` | Survey of the Java, the server-side requirement list (Part A request-side), and the differential test plan. |

## Theory index

| Theory | Role |
|---|---|
| `ABNF/ABNF` | `abnf` datatype, `lang` semantics, executable matcher proved correct (examples by `eval`). |
| `RFC/RFC5234_Core`, `RFC3986`, `RFC9110`, `RFC9112` | Grammar rules transcribed verbatim, one constant per rule; `HTTP_message_request` is the request language. |
| `Requirements/Requirement` | `requirement` record (id, RFC, section, level, quoted text, status, close origin) and selections `enabled_default`, `enabled_all`, `enabled_levels`, `enabled_ids`, `enabled_except`, `enabled_plus`. |
| `Requirements/Request_Model` | `http_request` record (method, target, version, fields, body), `parses_request` (grammar-derived decomposition), `leniency` record, `normalise`, `head_lines`. |
| `Requirements/Request_Unique` | `parses_request_unique`: a raw request has at most one decomposition (OWS trimming of field values is canonical). |
| `Requirements/Predicates` | `server_config`, one `pred_R...` / `rq_R...` pair per prose requirement, `requirement_table`, `malformed_request`. |
| `Requirements/Framing` | Message body length (Content-Length / chunked), `complete_request`, stream-level `stream_malformed` / `stream_incomplete` / `stream_well_formed`, smuggling examples. |
| `Requirements/Chunked_Prefix_Freeness` | `chunked_body_decodes_prefix_free`: a complete chunked body ends exactly where the grammar says (no complete chunked body is a proper prefix of another, and the decoding is unique), argued from the chunk-size, chunk-ext and trailer-section grammar facts. |
| `Requirements/Bare_LF_Stream` | `bare_lf_stream_malformed`: with no leniency, a stream whose first LF is not preceded by CR is malformed (not incomplete) whatever follows, even before the head is terminated; uses LF-freeness of token, request-target and HTTP-version. |
| `Requirements/Connection_Trace` | Connection traces (bytes in, bytes out, close), complete (finite, quiescent) traces, `first_response_has_status`, and the first-target predicates C1 `malformed_input_rejected`, C2 `well_formed_input_not_rejected_by_syntax`, C3 `incomplete_input_not_answered`. |
| `Requirements/Leniency_Divergence` | Where Netty's header and request-line leniency differs from the spec's single `leniency` record (`es_leniency` describes as-shipped Netty; the C1 target is `no_leniency`). |
| `RFC/RFC9112_Response` | Response-side grammar needed to render the status line and `Connection: close` header. |
| `Impl/Netty_Decoder_Utilities` | Netty's string/byte helpers and `netty_config` limits, transcribed with Java quotes. |
| `Impl/Netty_Http_Object_Decoder` | `HttpObjectDecoder`/`HttpRequestDecoder` state machine, one definition per Java method, with variant switches (`netty_fix_*`) for the assumed fixes and as-shipped vs fixed examples. |
| `Impl/Netty_Segmentation_Independence` | `netty_limits_ok` and the result that, under it, decoding does not depend on how the bytes are cut (`netty_decode_segments_whole_buffer`). |
| `Impl/Elasticsearch_Http_Pipeline_Handlers` | `Netty4HttpContentSizeHandler`, `Netty4EmptyChunkHandler`, `Netty4HttpPipeliningHandler`, `AbstractHttpServerTransport.handleIncomingRequest`, `DefaultRestChannel` as event handlers (definitions and examples; variant switches `es_fix_*`). |
| `Impl/Elasticsearch_Http_Connection_Machine` | Decoder plus handlers as a reactive machine whose traces are `Connection_Trace` traces (`es_machine_behaviour`, `es_machine_behaviour_well_formed`), with the REST layer as an environment under `es_rest_response_contract`. |
| `Impl/Elasticsearch_Http_Conformance_C1` | C1 for the machine: pipeline-level lemma (failure object gives 4xx and close), row framework `es_c1_of_covered_streams`, and `es_c1_row_exceptions` (rows not proved, with reasons). |
| `Impl/Elasticsearch_Http_Conformance_C1_Bridge`, `_Segmentation`, `_Request_Line` | Head-phase infrastructure used by the agreement theories: bytes to lines, the header loop and request-line stage on a prefix of the stream, head-phase invariants for all segmentations, visible-word facts, AF-19 example. |
| `Impl/Elasticsearch_Http_Line_Terminator_Agreement`, `_Request_Line_Agreement`, `_Field_Line_Agreement`, `_Header_Block_End`, `_Head_Phases` | Component lemmas of the head characterisation: line terminators (AF-20), request line vs grammar (AF-03/06/21), field lines vs grammar (AF-22), the header-block loop, and the head-phase invariants for all segmentations. |
| `Impl/Elasticsearch_Http_Head_Characterisation` | C1 for DELIMITED head defects on arbitrary bytes (`es_c1_headline_for_delimited_head_defects`), spec side defined from the grammar under `no_leniency`, one hypotheses predicate, and by-eval examples of the timeliness exceptions (a)-(c). |
| `Impl/Elasticsearch_Http_Conformance_C1_Rows` | The per-row C1 theorems (ws before colon, control/NUL/CR in values, obs-fold, bare CR, bad method/target/version, HTTP/0.9) as corollaries of the characterisation, for all segmentations, with spec-side lemmas "construct implies outside the grammar"; assumed-fixes specialisations. |
| `Impl/Elasticsearch_Http_Framing_Agreement` | Framing at the decoder-step level: Content-Length syntax (`es_content_length_defect_decoder_fails`), Transfer-Encoding final coding (`es_transfer_encoding_defect_decoder_fails`, `es_te_last_chunked_implies_chunked_final`) and the two steps in sequence (`es_framing_defect_fails_content_length_then_transfer_encoding`) under one hypotheses predicate `es_framing_hypotheses`; AF-24 (quoted comma in Transfer-Encoding) and by-eval examples. The all-segmentation lift is in `Impl/Elasticsearch_Http_Framing_Lift`. |
| `Impl/Elasticsearch_Http_Head_Doom` | The generic doom locale `es_head_doom`: a predicate `D` on the decoder state and the remaining header lines that is kept by every line/parser step and makes the header finish fail; gives `es_hd_read_all_in_head_phase` (a doomed head yields a failed head for all segmentations). |
| `Impl/Elasticsearch_Http_Framing_Acceptance` | Acceptance direction of Content-Length framing: a block of field lines with one Content-Length field (digits, value r, positive, a Java long) and no Transfer-Encoding ends in the fixed-length state with content length r (`es_block_frames_content_length`, via `es_content_length_step_frames`, `es_transfer_encoding_step_fixed`); the Host check is a hypothesis of the conclusion. The decoder-state link (that the loop feeds exactly these lines from a header-free state) is not derived, so `framing` in `es_c2_content_length_request_from_bytes` stays a hypothesis with its content established here. |
| `Impl/Elasticsearch_Http_Framing_Lift` | C1 for framing defects (R9112-6.3-04/-05: bad Transfer-Encoding final coding, invalid Content-Length) for all segmentations: `es_decoder_fails_first_head_of_framing_defect`, `es_c1_trace_of_framing_defect`, `es_c1_headline_for_framing_defects`; one hypotheses predicate `es_framing_lift_hypotheses`; by-eval examples with one octet per read. |
| `Impl/Elasticsearch_Http_Chunk_Size_Agreement` | Chunk-size line at decoder-step level: HEXDIG (`es_hexdig_agrees_with_hex_nibble`), the value `hex_value` with the Java `int` bound (`es_chunk_size_of_digits`), what may follow the digits (`es_chunk_size_before_extension`, `es_chunk_size_fails_without_extension`, `es_chunk_size_fails_without_digits`) and the combined `es_chunk_size_line_iff`; by-eval examples. Extension grammar: see the next row; trailers are not related to the ABNF. |
| `Impl/Elasticsearch_Http_Head_From_Spec` | The line part of `es_ok_stage_block` derived from `parses_field_line` (`es_ok_stage_block_of_field_lines`); end of block and budget are named premises. |
| `Impl/Elasticsearch_Http_Conformance_C2_Head` | Machine-level C2 head theorem `es_c2_head_machine` (decoder emits the ok request, pipeline lets it through, trace unchanged, channel open). |
| `Impl/Elasticsearch_Http_Body_Acceptance` | C2 for a Content-Length body for all segmentations (decoder, pipeline, machine run) and C3 for an incomplete one: `es_c2_fixed_body_complete`, `es_c3_fixed_body_incomplete`; premise: the invariant `es_fixed_body_invariant` (decoder in the fixed-length state, pipeline streaming, budget); `es_c2_content_length_request` derives the invariant from the head step (`netty_read_headers` -> fixed state, empty buffer; the pipeline step on the initial state); `es_c2_content_length_request_from_bytes` closes the segmentation link: for a head that ends the client's bytes, in any segmentation, the machine run's trace is just the client's reads and `es_fixed_body_invariant` holds afterwards `es_c3_head_prefix_machine` is C3 for the head phase (a proper prefix of an acceptable head, any segmentation: trace is the client's reads, pipeline untouched, channel open); (premises of `es_c2_content_length_request_from_bytes`: head premises, the `framing` hypothesis (Content-Length r, fixed-length next state, for every header block read), REST contract). |
| `Impl/Elasticsearch_Http_Chunked_Acceptance` | C2/C3 for a chunked body at the decoder level, for all segmentations (non-empty reads): `es_c2_chunked_body_decoder` (complete body with empty trailer section: finished outputs, payload conserved, decoder reset, buffer empty), `es_c3_chunked_body_prefix_decoder` (proper prefix: only plain contents, invariant at a body position); one lemma per decoder stage (`es_delimiter_stage`, `es_content_stage`, `es_size_stage`, `es_footer_stage`), loop `es_chunk_loop`, all segmentations `es_chunk_read_all`. First-cut limits: empty trailers only, nothing after the body in the same read, `10 \<notin> set line` premise of `es_chunk_ok`, pipeline/machine lift (empty-chunk handler release, content-size budget) not done. |
| `Impl/Elasticsearch_Http_Chunked_Machine` | The chunked body in the machine: the held request and first-content release (`Netty4EmptyChunkHandler`), invariant `es_chunked_inv`, one read (`es_machine_step_chunked_read`), all segmentations (`es_machine_run_chunked_body`), `es_c2_chunked_body_machine`, `es_c3_chunked_body_prefix_machine`. First request, empty trailers. |
| `Impl/Elasticsearch_Http_Conformance_C2_Trace` | (e) C2 at trace level: a silent run is a trace of `es_machine_behaviour` satisfying `well_formed_input_not_rejected_by_syntax` for every contract (`es_silent_run_is_c2`); `es_c2_content_length_request_trace` (head + Content-Length body, proved end to end); `es_c2_chunked_request_trace` (chunked body proved, head run is the named premise `head_run`). |
| `Impl/Elasticsearch_Http_Chunked_Head` | Discharges `head_run` for chunked: the decoder emits the request and enters the chunk-size state (`es_chunked_head_decoder`), the pipeline holds it (`es_c2_chunked_head_decoder_state`), and `es_c2_chunked_request_from_bytes` reads head and chunked body silently from the client's bytes in any segmentation. Named premise `head_state` (decoder state after the header block: chunk-size next state, no trailer, parser room). |
| `Impl/Elasticsearch_Http_Connection_Induction` | Several requests on one connection: induction over a list of requests (`es_silent_requests`) and trace-level C2 for the connection prefix (`es_c2_connection_prefix`), under the named premise `es_ready_step` (a request read from any ready state is silent and ends ready); not yet derived from the head/body theorems (they start from the initial pipeline state). |
| `Impl/Elasticsearch_Http_Chunked_Doom` | Decoder level: a chunked body whose chunk-size line (or extension) is invalid makes the decoder emit well-formed contents and then one failed last content, for every segmentation (doom invariant `es_doom_inv`, `es_doom_channel_read`). |
| `Impl/Elasticsearch_Http_Chunked_Defect_Machine` | Machine level: the held/fresh pipeline runs the contents before the defect silently and the failed content gives the 400 + close (`es_doom_pipeline_failure`); every segmentation of a defective chunked body reaches it in some read (`es_c1_chunked_defect_machine`, `es_c1_chunked_defect_body_defect_closed`). |
| `Impl/Elasticsearch_Http_Conformance_T2` | T2 (confirmed) at machine level: `es_t2_machine_step`, corollary `es_t2_machine_step_body_defect_closed`. |
| `Impl/Elasticsearch_Http_Body_Phase_Rejection` | Body-phase defects under the contract decision T2: pipeline-level chain from a failed content to the 400 + close (`es_pipelining_receive_failed_content_writes_400_and_closes`) and the weaker trace predicate `es_body_defect_closed`. |
| `Impl/Elasticsearch_Http_Trailer_Agreement` | Trailers (AF-09): one trailer line is handled like a header line (`es_trailer_handle_line_ok_unacceptable`), the loop rejects a delimited unacceptable line (`es_trailer_loop_rejects`), and a line outside `field-line` makes `netty_read_trailing_headers` throw (`es_read_trailing_headers_throws_on_line_outside_grammar`); by-eval examples of the dropped `Content-Length` trailer, as shipped vs AF-09. |
| `Impl/Elasticsearch_Http_Chunk_Extension_Agreement` | Chunk extensions: the AF-08 automaton equals `chunk_ext` (`es_ext_automaton_iff_chunk_ext`, soundness `es_ext_automaton_sound`, completeness `es_ext_automaton_complete`) and the decoder step accepts exactly `chunk-size [ chunk-ext ]` (`es_chunk_size_line_with_extensions_iff`); as-shipped vs fix examples. |
| `Impl/Elasticsearch_Http_Header_Accumulation` | The field-value link for framing: for field lines the spec parses, the decoder's accumulated headers are the request's fields (`es_header_block_accumulates`), and `netty_headers_get_all` of Content-Length / Transfer-Encoding is `field_values` (`es_get_all_content_length`, `es_get_all_transfer_encoding`). Handler level (`es_handle_lines`); connected to the loop by `Impl/Elasticsearch_Http_Framing_Lift`. |

## Architecture

1. **Grammar** (`RFC/`): the language of `HTTP_message_request`.
2. **Leniency and decomposition** (`Request_Model`): `normalise (lenient cfg)` applies the enabled robustness exceptions
   (RFC 9112 §2.2, §3, §5.2) to the raw octets; `parses_request` then decomposes the result into an `http_request`.
   The decomposition is config-free and unique.
3. **Requirements** (`Predicates`): `requirement_table` pairs each `requirement` with a check: `Grammar` (the language itself),
   `Lexical pred` (on the raw head lines) or `Semantic pred` (on the parsed `http_request`). `malformed_request cfg sel raw` holds
   iff the normalised input is outside the language or an enabled requirement fires.
4. **Framing** (`Framing`): the body length is a function of the fields; `complete_request cfg sel raw` is "exactly one complete,
   conforming request"; streams are classified as malformed, incomplete (a proper prefix of a well-formed request) or well-formed.

### Selecting requirements and leniency

- Requirements: pass a selection, e.g. `enabled_default` (MUST/SHOULD that bind a server), `enabled_all`, `enabled_ids {''R9112-6.3-02''}`,
  `enabled_except enabled_default {...}`, `enabled_plus enabled_default {...}`, `enabled_levels {MUST}`.
- Leniency: set fields of `lenient` in the `server_config`, e.g.
  `default_config\<lparr>lenient := no_leniency\<lparr>bare_LF_terminator := True\<rparr>\<rparr>`. Fields: `bare_LF_terminator`, `skip_leading_CRLF`,
  `bare_CR_to_SP`, `NUL_to_SP`, `ignore_ws_lines_after_start_line`, `lenient_request_line_ws`, `obs_fold_to_SP`.
  Other `server_config` fields: `CL_list_of_equal_values`, and optional limits/knowledge (`max_*_length`, `known_codings`, `known_methods`; `None` = never fires).

## Coverage: RFC rule to Isabelle constants

Each row has `rq_<id>` (metadata) and `pred_<id>` (check), ids with `.`/`-` written as `_`, in `Requirements/Predicates.thy`.
Check kinds: G = grammar, L = lexical (raw lines), S = semantic (parsed request).

| Requirement | Level | Kind | Subject |
|---|---|---|---|
| R9112-2.2-04 | MUST | L | bare CR (unless `bare_CR_to_SP`) |
| R9112-2.2-09 | MUST | L | whitespace-preceded line after start-line |
| R9112-2.2-10 | SHOULD | G | input outside `HTTP_message_request` |
| R9112-3-02 | SHOULD | S | method longer than implemented (501) |
| R9112-3-03 | MUST | S | request-target too long (414) |
| R9112-3.2-06 | MUST | S | HTTP/1.1 Host missing, duplicated or invalid |
| R9112-5.1-01 | MUST | L | whitespace between field name and colon |
| R9112-5.2-02 | MUST | L | obs-fold (unless `obs_fold_to_SP`) |
| R9110-5.5-04 | MUST | L | CR, LF or NUL in field values |
| R9112-6.1-09 | SHOULD | S | unknown transfer coding (501) |
| R9112-6.3-02 | OUGHT | S | Transfer-Encoding together with Content-Length |
| R9112-6.3-04 | MUST | S | request Transfer-Encoding not ending in chunked |
| R9112-6.3-05, -06 | MUST | S | invalid or conflicting Content-Length (`CL_list_of_equal_values` exception) |
| R9112-7.1-02 | MUST | S | chunked body must decode |
| R9112-7.1-04 | SHOULD | S | parameters on chunked |
| R9112-7.2-01 | SHOULD | S | parameters on compression codings |
| R9110-6.2-06 | MAY | S | version rejected with 505 (off by default) |
| R9110-7.1-01 | MUST NOT | S | authority/asterisk form with wrong method |
| R9110-9.3.6-02 | MUST | S | CONNECT with empty/invalid port |
| R9112-3.3-01 | MAY | S | empty authority where scheme requires one |
| R9112-6.1-12 | MAY | S | TE and CL together |
| R9112-6.3-11 | MAY | S | body without Content-Length (411) |
| R9112-7.1.1-02 | OUGHT | S | chunk extensions too long |
| R9112-C.1-01 | OUGHT | L | HTTP/0.9 request line |
| R9110-4.2.1-02, 4.2.2-02, 4.2.4-02 | MUST/SHOULD | S | http(s) URI: empty host, userinfo etc. |
| R9110-5.4-02 | MUST | L | field line/value/section limits |
| R9110-6.2-07 | SHOULD | S | higher minor version (leniency) |
| R9110-9.1-02 | SHOULD | S | unknown method (501) |
| R9110-9.3.1-01, 9.3.2-03, 9.3.5-01 | various | S | method-specific rejections |
| R9110-10.1.1-04a | MAY | S | unsupported Expect (417) |

Authoritative id list: `requirement_table` in `Predicates.thy`; the triage of all MUST/SHOULD sentences is `REQUIREMENTS.md`.

### Proved results

- `parses_request_sound` / `parses_request_complete` (grammar vs decomposition) and `parses_request_unique` (decomposition is unique).
- `complete_request_not_malformed`: a complete request is never `malformed_request`, unconditionally.
- `semantic_violation_stream_malformed`: a head-only semantic violation makes every stream with that head malformed, including
  extensions and truncations (e.g. CL.TE smuggling under `enabled_all`).
- `body_cut_short_not_well_formed` (Content-Length framing) and `body_no_complete_prefix_not_well_formed` (any framing; used for the chunked cut-short example `chunked_cut_short_example`).

## Known gaps

The row-by-row state of the conformance claims is in `conformance/COVERAGE_MATRIX.md`.

- C1 is proved for every DELIMITED head defect (CRLF-terminated defect line; for a header line, the block ended by the empty line) on arbitrary bytes and all segmentations (`Impl/Elasticsearch_Http_Head_Characterisation`). Timeliness exceptions: an unterminated malformed first line, a bad last header line with nothing after it, and FIN in skip/READ_INITIAL give no prompt 400 (never accepted; possible later AF-23). Not attempted: a bare LF in the first line or in a header line, a defect followed by lines but no empty line yet. The per-row theorems below still use the older scope *clean head*:
- The per-row C1 theorems are corollaries of the characterisation (`Impl/Elasticsearch_Http_Conformance_C1_Rows`); the scope is the delimited head defect, there is no clean-head scope. Row-firing premises of the lexical rows are explicit hypotheses of the corollaries (the Grammar row fires on every delimited defect). Every row outside is in `es_c1_row_exceptions` with its reason.
- Documented gap: the decoder-state link for `framing` (that the loop feeds exactly the header lines from a header-free state) is deferred; it stays a hypothesis of `es_c2_content_length_request_from_bytes`.
- Not yet proved: body-phase failures (chunk size, trailers; blocked on contract K-EARLY and AF-02/AF-08), Host (AF-04), Transfer-Encoding / Content-Length framing rows (AF-01, AF-07, AF-16), limit rows with status 414/501 (AF-05, AF-18), chunked body at pipeline/machine level (decoder level is `Chunked_Acceptance`), bytes after the head in the same read (the segmentation link assumes nothing follows the empty line) (phase E3; the Content-Length body is done in `Body_Acceptance`). C2 for the head is proved on the decoder for all segmentations (`Head_Completeness`: `es_head_accepted_for_all_segmentations`) with the premise `es_ok_stage_block`, and lifted to the machine (`Conformance_C2_Head`: `es_c2_head_machine`: the next segment makes the decoder emit the request, the pipeline dispatches or holds it, the trace is unchanged and the channel open; premises: the transport lets the request through, i.e. no 413/417/100-continue, and the named `es_ok_*` facts). `Head_From_Spec` derives the line part of `es_ok_stage_block` from `parses_field_line` (`es_ok_stage_block_of_field_lines`); still explicit premises are the end of the block (`es_block_end_ok`: Host, Content-Length and Transfer-Encoding checks) and the budget (`es_header_budget_ok`). The trace-level `well_formed_input_not_rejected_by_syntax` needs the body phase and is not stated.
- Findings recorded as assumed fixes: AF-20..AF-22 (strict-parser deviations: leading CRLF, request-line separators/bare CR, obs-fold; trace theorems in `Conformance_C1_Rows`) and AF-19 (obs-fold continuation lines and `trim` in Netty vs RFC 9110 §5.5) and the others in `conformance/ASSUMED_FIXES.md`; all fixed behaviour is under variant switches and the as-shipped behaviour stays reproducible.
- The REST layer is a black box; what is assumed of it is in `conformance/CONTRACTS.md`. 1xx handling is deferred (the 100-continue write is outside the contract).

- Chunked cut-short is proved per concrete stream (`chunked_cut_short_example`, by evaluating `chunked_decode_exec` on every prefix). Prefix-freeness of `chunked_body_decodes` itself is now general (`Chunked_Prefix_Freeness`: `chunked_body_decodes_prefix_free`, `chunked_body_complete_no_proper_prefix_complete`); a general stream-level cut-short theorem built on it is not yet stated.
- A bare LF in the request line is conclusively malformed without leniency (`Bare_LF_Stream`: `bare_lf_stream_malformed`, from LF-freeness of method / request-target / HTTP-version; `bare_lf_example_malformed`). Under a lenient `bare_LF_terminator` the classification is still shown for examples only.
- Predicates that read `req_body` are not covered by the head-only stream lemma.
- R9110-10.1.1-05 (Expect in HTTP/1.0 must be ignored) is a leniency, not a requirement a request can violate; the Expect check (10.1.1-04a, a MAY) applies to every version.
- R9110-9.3.8-04 (TRACE content) is sender-only and R9112-6.1-13 (close after responding) is a response obligation; both are triaged in `REQUIREMENTS.md` as outside request acceptance and are deliberately not predicates.
- R9110-6.2-06 (505) is a permission and is off in the default selection; default server configuration (limits, known methods/codings) is not modelled.
- Not covered (see `REQUIREMENTS.md`): sender-only requirements, responses, caching, TLS, HTTP/2+, connection management (§9), trailers
  content, and semantic requirements outside request acceptance (RFC 9110 §12-§14 etc.).
- "400 and close" for prose requirements is an extension of RFC 9112 §2.2 unless the RFC says close (`REQUIREMENTS.md` A-12).
- Status: all theories in the session check in jEdit with no errors (bulk check of `ROOT`).

## Design decisions

1. **Rules are Isabelle constants, not a name→rule environment.** Everything in scope is non-recursive
   (the only recursive rule in RFC 9110, `comment`, is not on the request path), so each ABNF rule is a
   `definition` of type `abnf`, referring to other rules by constant name. No fixpoints or fuel.
2. **Names follow the RFC**, with `-` replaced by `_` and case kept: `HTTP_message`, `request_line`,
   `Content_Length`, `obs_text`, `IPv6address`. This deliberately departs from the usual snake_case rule
   for terms in other models, because a reader checking against the RFC must be able to match names by eye.
3. **Core `abnf` datatype** (`ABNF/ABNF.thy`): `Eps`, `Range lo hi` (octet range, `%xLO-HI`), `Alt`, `Seq`,
   `Rep min max` (`min*max`; `max = None` means unbounded). String literals are abbreviations over these
   (`str` for case-sensitive `%s"..."`, `ci` for case-insensitive `"..."`, per RFC 5234 §2.3 / RFC 7405).
   Semantics `lang :: abnf ⇒ octet list set` is defined by direct structural recursion and mirrors RFC 5234
   §3 operator by operator. An executable matcher is proved equivalent so that examples can be proved by
   `eval`, both positive and negative.
4. **Octets** are `char` (Isabelle's 8-bit char); string literals `''GET''` are octet lists, `CHR 0x0D` is CR.
5. **Traceability convention.** For every rule, immediately before its definition, a `text ‹…›` block gives
   (a) the RFC and section, e.g. `RFC 9112 §3 Request Line`, (b) the rule **verbatim** from the RFC, and
   (c) any deviation, expansion or interpretation, labelled `Note:`. The Isabelle term then follows the RFC
   text token by token, one RFC line per Isabelle line, so a reader can compare them side by side.
   Rules that are imported get the originating RFC section too (`RFC 9110 §5.6.2`, `RFC 3986 App. A`).
6. **Deviations are explicit.**
   - `HTTP-message` is specialised to requests (`start-line = request-line`); documented where defined.
   - RFC 9112 §2.3 gives `HTTP-name = %s"HTTP"` while Appendix A gives `%x48.54.54.50`; both denote the same
     language; transcribe §2.3 and record the Appendix A form in a `Note:`.
   - List rules `#element` are expanded as in RFC 9112 Appendix A (sender syntax) **and** as in RFC 9110
     §5.6.1.2 (recipient syntax, empty elements allowed). Both are defined and named distinctly.
7. **Prose requirements** (`Requirements/`): each is a predicate with an id, RFC, section, level
   (`MUST`, `MUST_NOT`, `SHOULD`, `SHOULD_NOT`) and quoted sentence, so the set of enabled requirements can
   be chosen case by case. Default: all MUST/SHOULD requirements that apply to a server receiving a request.
   Allowances (MAY, e.g. bare LF as line terminator) are recorded as explicit leniency options, never silently.
8. **Stream vs message.** The grammar defines one message; framing (Content-Length / chunked) is a function of
   the parsed headers; the stream-level relation separates *malformed*, *incomplete* (a prefix of a
   well-formed request) and *well-formed*.

## Conventions for contributors

- Use Isabelle2025-2 and the Isabelle/jEdit MCP tooling (see the tooling worktree's `CLAUDE.md`).
- `isabelle build -d isabelle/http Elasticsearch_HTTP` must succeed with no `sorry`.
- Quote RFC text verbatim (copy, do not retype). Section numbers must be exact.
- Body-phase defects (invalid chunk size, extension, terminator, trailer): **decision T2, confirmed by the user (streaming APIs such as streaming bulk must answer before the body ends).** `Impl/Elasticsearch_Http_Body_Phase_Rejection` proves at pipeline level that a failed content yields the 400 + close when no response was sent for the request (only the close otherwise) under the assumed fixes, and defines the weaker trace predicate `es_body_defect_closed`; the strong C1 is not claimed for body defects. At machine level (`Impl/Elasticsearch_Http_Conformance_T2`, `es_t2_machine_step`, primary statement) one step in which the decoder emits a failed content while the pipeline is `es_t2_pipeline_ready` produces exactly the bytes received, the 400 with `Connection: close` and the close; `es_body_defect_closed` follows as a corollary. The all-segmentation lift for a chunked body with an invalid chunk-size line or extension is proved in `Impl/Elasticsearch_Http_Chunked_Doom` (decoder emits the failed content) and `Impl/Elasticsearch_Http_Chunked_Defect_Machine` (`es_c1_chunked_defect_machine`: for every segmentation into non-empty reads, in some read the trace gets the 400 with `Connection: close` and the close; `es_body_defect_closed` follows). Premises: the pipeline is held (positive payload before the defect) or streaming with nothing answered (`es_doom_machine_inv`), first request of the connection, and the head link (state after the head) is a premise. Gaps: Content-Length bodies have no body-phase syntax defect (the bytes are opaque); an over-long size line, a bad chunk terminator and a bad trailer are not delimited; a failure of the very first size line while the request is still held (payload 0) is not covered; liveness of the close when the 400 is queued behind earlier responses.
- Framing defects (invalid Content-Length, Transfer-Encoding whose final coding is not chunked) are proved for all segmentations and at trace level (`Impl/Elasticsearch_Http_Framing_Lift`, via the doom locale of `Impl/Elasticsearch_Http_Head_Doom`), for parsed requests (delimited heads). R9112-6.3-02 (Transfer-Encoding with Content-Length) is covered by the same lift (`es_c1_trace_of_transfer_encoding_with_content_length`, conditional on the row being selected); HTTP/1.0 + Transfer-Encoding is a by-eval example only (no spec row). Chunk syntax: only the chunk-size numeric part is proved, at decoder-step level (`Impl/Elasticsearch_Http_Chunk_Size_Agreement`); the extension grammar (AF-08) is proved equal to `chunk_ext` at decoder-step level (`Impl/Elasticsearch_Http_Chunk_Extension_Agreement`); trailers (AF-09): a trailer line outside the field-line grammar makes the decoder throw (`es_read_trailing_headers_throws_on_line_outside_grammar`, `Impl/Elasticsearch_Http_Trailer_Agreement`; rejection direction only, delimited defects), and trace level is K-EARLY-blocked. R9112-6.3-02 is kept out of the default selection: selectable, proved on selection. AF-24 is a new finding (quoted comma in Transfer-Encoding). The header-name/value link is a theorem at handler level (`Impl/Elasticsearch_Http_Header_Accumulation`) and the loop/doom lift is done.
