# Test plan: dynamic checking of the Isabelle models against real Netty and Elasticsearch

## 0. v2 status and the tests to run first (supersedes sections 1-14 where they differ)

Sections 1-14 below are the v1 plan (variants, `Impl/` oracle, `Connection_Trace`); the v2 names are: Netty model with `contract_fixes` (`Netty_Model`), `decoder_sound` / `decoder_sound_proved`,
`dispatch_safe`, `expected_outcome` (profile). v2 proves soundness; the useful dynamic checks are those that confirm that each ASSUMED FIX is really needed (shipped behaviour as described)
and the Java reading behind the ES model. Run against real Netty 4.1.142.Final `EmbeddedChannel` (decoder only) and, for T-ES1 and T-H, a real ES node. Expected result = "ships" column of `ASSUMED_FIXES.md`.

| Test | Input octets | Expected (as shipped) | Confirms |
|---|---|---|---|
| T-ES1 | `POST / HTTP/1.1 CRLF Transfer-Encoding: chunked CRLF CRLF ZZ CRLF`; also `... 3 CRLF abc CRLF ZZ CRLF` | REST layer sees a complete empty body; complete `abc` (EmptyChunk removes TE) | ES-AF1; upstream report |
| T-31 | `POST / HTTP/1.1 CRLF Transfer-Encoding: chunked;a=b, chunked CRLF CRLF 0 CRLF CRLF` | complete chunked request (profile: malformed) | AF-31 / D6; upstream report |
| T-19 | `GET / HTTP/1.1 CRLF X: a CRLF SP CRLF CRLF`; and obs-fold line with control octets | header value `a ` (SP appended); control octets trimmed | AF-19 |
| T-24 | `Transfer-Encoding: x;p="a,chunked` with a body | treated as chunked-last | AF-24 |
| T-03 | request target containing `"`, `<`, `\` | accepted | AF-03 |
| T-06 | `GET / http/1.9`, `GET / FOO/2.0` | accepted | AF-06 |
| T-07 | request with legacy WebSocket headers, no Content-Length | 8-byte body consumed | AF-07 |
| T-08 | chunk extension `1;;`, and an octet >= 0x80 in an extension | accepted / IndexOutOfBounds | AF-08 |
| T-09 | chunked trailer `Content-Length: x`, `Transfer-Encoding: x` | silently dropped | AF-09 |
| T-22 | obs-fold in a trailer | joined | AF-22 |
| T-25 | leading `CR LF CR` / `LF LF` before the request line | skipped | AF-25 |
| T-26 | `CONNECT h:80 HTTP/1.1` with `Content-Length: 5` / chunked | accepted | AF-26 |
| T-27..29 | request line ending in SP; HT before method; chunk size 80000000 | accepted; error; NumberFormatException failure | AF-27/28/29 (D1-D3) |
| T-18 | `CR` at the line limit, LF in the next read vs same read | error vs accepted | AF-18 (netty/netty#19194) |
| T-D5 | header with empty value followed by an obs-fold continuation | Netty rejects (profile accepts) | divergence D5 |
| T-H | `Expect: 100-continue` (+ oversize Content-Length, + unsupported Expect), empty chunk, compressed body | 100 / 417 / 413 drop the request; empty chunk dropped; `Es_altered` | ES handler model Q2, Q4, Q5; P0 |
| T-SEG | every input above, split at every octet and in random segments | same verdict for every segmentation | `decoder_sound_proved` (segmentation) |

Method for decoder tests: feed the octets via `EmbeddedChannel(new HttpRequestDecoder(4096, 8192, 8192))` (ES's three-argument constructor), print the emitted objects and `decoderResult`;
compare to the model by `eval` of `netty_decode_segments contract_fixes ...` (shipped = `netty_all_assumed_fixes` switched off flag by flag). A disagreement is a model bug or a mis-read AF.


Plan step F2. **This is a written plan only.** Per the user's ruling no Java tests, harness code or scripts are written (not even for this plan);
everything below is a design to be executed later, if and when the user approves building it.
Pinned: Netty `4.1.142.Final` (`173ddd58ba`, `~/src/netty`), Elasticsearch `3087140d6f7a` (`~/src/elasticsearch-main`).
Abbreviations as in `ASSUMED_FIXES.md`: **HOD** `HttpObjectDecoder.java`, **HU** `HttpUtil.java`, **N4** `modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/`,
**H** `server/src/main/java/org/elasticsearch/http/`, **R** `server/src/main/java/org/elasticsearch/rest/`. Profile **P0** is that of `IMPLEMENTATION_NOTES_ES.md` §2.2
(plain text, defaults, no security plugin, `http.read_timeout = 0`).

## 1. What is being checked, and by which comparison

Every AF entry and every "fixed" behaviour in the models is a hypothesis read from source, never executed (`ASSUMED_FIXES.md` header). Two different questions need two comparisons:

| Id | Compares | Question | Tells us |
|---|---|---|---|
| **M** (model fidelity) | real Netty / ES **vs** the *as-shipped* model variants (`netty_variant_as_shipped`, `es_variant_as_shipped`, `es_machine_as_shipped`) | Did we transcribe the Java correctly? | a disagreement is a **model bug** (fix the `.thy`), or a mis-read AF entry |
| **S** (specification conformance) | real ES **vs** the *specification* (`stream_malformed` / `stream_well_formed` / `stream_incomplete` of `Framing.thy`; `conforms_C1/C2/C3` of `Connection_Trace.thy`) | Does ES satisfy the RFC rows? | a disagreement is a **real divergence**: confirms/adds an AF entry |
| **F** (fix prediction) | *assumed-fixes* model (`es_machine_assumed_fixes`) **vs** the spec | Is the "proceed as if fixed" model itself conformant? | cross-check of the Isabelle proofs (E1-E3), cheap because the oracle runs both |

M must be passed (zero unexplained disagreements) before S results are believed: S is only meaningful once the model reproduces the as-shipped behaviour,
because AF entries are *predictions of the as-shipped model*. The AF table in §10 is therefore phrased as: "as-shipped model predicts X; real ES gives X (confirmed) or Y (refuted, fix the entry)".

## 2. The executable oracle (from Isabelle `export_code`)

**What is exported.** No `export_code` exists in the session yet (grep of `Impl/`, `Requirements/`, `ABNF/`, `RFC/` finds none); adding it is part of the (later) implementation of this plan.
The entry points, all already executable (the theories use `eval`/`value` on them):

| Oracle function | Isabelle constant | Role |
|---|---|---|
| `decode(variant, segments, input_ended)` | `netty_decode_segments variant netty_elasticsearch_decoder_config segs ended` (`Impl/Netty_Http_Object_Decoder.thy:1703`; `netty_decode_whole_buffer` at L1710) | Tier 1a expected decoder objects |
| `machine(config, events)` | fold of `es_machine_step` (`Impl/Elasticsearch_Http_Connection_Machine.thy:213`) from `es_machine_initial_state` (L130), `config` ∈ {`es_machine_as_shipped` (L116), `es_machine_assumed_fixes`} | Tier 1b / Tier 2 expected trace (rendered bytes via `es_render_response`, close events) |
| `classify(cfg, sel, bytes)` | `stream_well_formed` / `stream_incomplete` / `stream_malformed` (`Requirements/Framing.thy:107,115,119`) with `default_config` and selection `enabled_default` or `enabled_all` (`Requirements/Requirement.thy:62,65`) | spec verdict for comparison S |
| `rows_firing(cfg, bytes)` | `fires cfg raw r` over `requirement_table` (`Requirements/Predicates.thy:~840`) | **requirement-row tags** of an input (§4) |
| `outcome(cfg, sel, bytes)` | `framing_outcome` (`Requirements/Leniency_Divergence.thy:508`) | Outcome_malformed / incomplete / complete(length, parse) |
| `triggers(bytes)` | `triggers_of` (`Leniency_Divergence.thy:875`) | per-flag triggers, for §7 |
| `divergent(bytes)` | `leniency_divergent` over `all_leniencies` (L757, L794) | 128-way divergence, for §7 |

**Target language.** Prefer **Scala** (`export_code ... in Scala`): it runs on the JVM, so the oracle can be called in-process from the Tier 1 JVM and no process boundary or serialisation is
needed; the fallback is SML (ships with Isabelle) as a separate process exchanging JSON lines. Strings in the models are Isabelle `string`/`octet list`; the exported code must be given octets as `Array[Byte]`
(Latin-1 in/out, as Netty's decoder itself treats header text: `IMPLEMENTATION_NOTES_DECODER.md` A1, `langAsciiString` HOD:1163-1175).

**Risks and mitigations.**
1. *Performance.* The ABNF matcher behind `classify`/`fires` is a deep-embedding matcher and may be slow or exponential on long inputs; the Netty decoder model uses fuel loops
   (`IMPLEMENTATION_NOTES_DECODER.md`, "Approximations" 11). Mitigation: keep generated inputs short (≤ 512 octets) except in the dedicated limit experiment, where only `decode`/`machine` (not `classify`) is called;
   use code equations / `code_printing` for `nat`/`int`/`char` to the target language's native types.
2. *Export fidelity.* A defect in code generation (e.g. a non-executable `SOME`, set-comprehension) is itself a finding, not a test failure; step 0 of the first run is a **self-check**: re-run every
   `value`/`eval` example already in the theories (`Netty_Http_Object_Decoder.thy` examples quoting `HttpRequestDecoderTest`, `Netty_Segmentation_Independence.thy` §2) through the exported code and require identical results.
3. *Oracle is not independent of the model.* It cannot validate the model's reading of the Java; only comparison M does. This is why the model is never used to decide M-correctness of itself.
4. Pin: the oracle is regenerated from a recorded session commit; every log record (§8) carries that commit id and the Netty/ES commits.

## 3. Observables and normal forms

**Tier 1a (decoder).** Real: the sequence of objects fired out of `HttpRequestDecoder`. Normalise each to:
`Request{method, uri, version-string, headers (ordered name/value, Latin-1), decoderResult: ok | failure(exceptionClass)}`, `Content{bytes}` (all consecutive `Content` coalesced into one; the model emits partial
content eagerly: `IMPLEMENTATION_NOTES_DECODER.md` "Approximations" 14), `LastContent{trailers, decoderResult}`. Map Java exception classes to `netty_exception` constructors
(`Netty_Decoder_Utilities.thy:305`: `TooLongHttpLineException`→`Too_long_http_line_exception`, `TooLongHttpHeaderException`→`Too_long_http_header_exception`, `InvalidLineSeparatorException`, chunk-extension, `IllegalArgumentException`, `NumberFormatException`).
The synthetic message of a failure before the request line completes (`HTTP/1.0 GET /bad-request`, `HttpRequestDecoder.java:377-381`) is compared as is. Exception *messages* are not compared (model approximation 1).

**Tier 1b (pipeline) and Tier 2 (socket).** Normalise to the *connection trace* of `Connection_Trace.thy`: the list of responses (status code, HTTP version in the status line, presence of
`Connection: close`, `Content-Length`; body only by class: empty / JSON error / other) in order, and the close event, with ordering relative to the responses. Not compared: `Date`, `X-elastic-product`, body text,
`Content-Type`, compression headers (P0 sends no `Accept-Encoding` so the compressor is transparent: `IMPLEMENTATION_NOTES_ES.md` §2.2).

**Close detection (Tier 2).** After the last expected response the client keeps the socket open and reads with timeout *T* (default 3 s, `http.read_timeout` is 0 so the server never times out). Outcomes: `EOF` (orderly FIN),
`RST`, `OPEN` (no EOF within *T*, i.e. the zombie of AF-01). "Closed" means EOF or RST *after all response bytes*. To separate "server closed" from "TCP quirk" the client also sends a probe request
(`GET / HTTP/1.1\r\nHost: a\r\n\r\n`) while `OPEN` and records whether it is answered (a decoder in `BAD_MESSAGE` discards it: HOD:553-557).
Caveat (`IMPLEMENTATION_NOTES_ES.md` §3, question 6): `close()` with unread input may RST and destroy the 4xx at the client. Record `RST_before_response` separately and, for inputs that leave unread data, rerun with the client doing `shutdown(SHUT_WR)` after sending, so that the response is not lost to a reset.

## 4. Input generation, tagged by requirement row

Every generated input is stored with: its octets, its **segmentation** (list of cut points), its **origin** (seed id / grammar production / mutation chain), and its **tags**:
`rows_firing(bytes)` (the requirement ids from `REQUIREMENTS.md` / `REQUIREMENTS_SERVER.md` whose `fires` predicate holds), the oracle's `classify` verdict under `enabled_default` and `enabled_all`, `triggers(bytes)` and the AF ids it targets.
The tags come from the oracle, not from the generator's intention, so a mutation that lands on a different row is tagged correctly; the generator's *intended* row is recorded too and a mismatch is reported (a quick check that the predicate says what we think).

**Sources, in order of preference:**
1. **Seeds** (§9): hand-written, one or more per row and per AF entry; the regression core, run on every build of the oracle.
2. **Grammar-directed.** Derive inputs from the ABNF deep embedding (`HTTP_message_request`, `ABNF/`, `RFC/RFC9112.thy`): a bounded generator expanding rules with depth/repetition limits and a bias towards boundary productions
   (empty `*` repeats, maximal-length tokens, `obs-text`, `obs-fold`, each `request-target` form, `chunk-ext` quoted strings, hex chunk sizes with leading zeros). Output is *positive* (should be `stream_well_formed`: tests C2) and, per row,
   *near-miss negatives*: take a positive and apply the row's violation (the `Lexical`/`Semantic` predicate of the row says what violates it; `Predicates.thy`).
3. **Mutation-based.** From each seed and each positive: single-octet edits (insert/delete/replace with a boundary-octet set {NUL, HT, LF, CR, SP, 0x1F, 0x7F, 0x80, 0xFF, `:` `;` `,` `"` `\` `%`}), line-level edits (delete, duplicate,
   swap, split with bare LF/CR, join), field-level edits (duplicate a header, change case, insert OWS before the colon, fold a value), and framing edits (change/duplicate `Content-Length`, add `Transfer-Encoding`, cut the body short or extend it by one request). Chains of depth ≤ 3; deduplicated by octets; each output is tagged as above.
4. **Coverage steering.** Keep a mutant only if it adds a new `(row, polarity)` pair, a new decoder state transition in the *model* (instrument the oracle's `netty_decode` to emit the state sequence; the states are those of `IMPLEMENTATION_NOTES_DECODER.md` A2:
   `SKIP_INITIAL_LINE_CHARS`, `READ_INITIAL`, `READ_HEADER`, fixed/variable/chunked content states, `READ_CHUNK_SIZE`, `READ_CHUNK_DELIMITER`, `READ_CHUNK_FOOTER`, `BAD_MESSAGE`), a new exception kind, or a new outcome in the pair (model, spec). Informational real coverage: JaCoCo line coverage of `HttpObjectDecoder`, `HttpUtil`, `HttpChunkLineValidatingByteProcessor` during Tier 1a (target: every branch that the model transcribes is hit at least once; unhit branches are listed as *unvalidated transcription*).
5. **Differential-only corpus.** Every input that ever produced a disagreement is kept forever as a regression seed with its resolution.

**Polarity quotas** (per row of Part A of `REQUIREMENTS_SERVER.md` that is `TRACE` and per `PREDICATE`/`LENIENCY` row in `REQUIREMENTS.md` that the models touch): ≥ 3 inputs for which the row fires (violations), ≥ 3 near-misses that do not fire, ≥ 1 for each leniency flag it interacts with.

## 5. Tier 1: in-process `EmbeddedChannel`, configured exactly as ES configures it

**Tier 1a: decoder only.** A Netty `EmbeddedChannel` containing a single handler built as ES builds it (`N4/Netty4HttpServerTransport.java:381-401`):

```java
new HttpRequestDecoder(maxInitialLineLength /*4096*/, maxHeaderSize /*16384*/, maxChunkSize /*8192*/);   // L395-399 (no-validator branch)
decoder.setCumulator(ByteToMessageDecoder.COMPOSITE_CUMULATOR);                                         // L400
```

Values from `H/HttpTransportSettings.java:165-169`, `149-153`, `144-148` via `H/HttpHandlingSettings.java:38-50`. Leave every other `HttpDecoderConfig` option at its default (`IMPLEMENTATION_NOTES_DECODER.md` A1) and do **not** set the two system properties
(`io.netty.handler.codec.http.defaultStrictLineParsing`, `...rfc9112TransferEncoding`); assert their absence in the run header. Input is delivered by `writeInbound(Unpooled.wrappedBuffer(segment))` per segment, then `finish()` / `close()` for the `input_ended` case
(`netty_decode_segments`'s flag; `channelInactive`/`decodeLast`: HOD:574-631). Compare with `decode(variant=as_shipped, segments, ended)` (comparison **M**); for AF-fix predictions compare against `netty_variant_assumed_fixes` only to *list* where fixes change the output (comparison **F**).

**Tier 1b: decoder plus ES handlers.** The same `EmbeddedChannel` with the handlers in ES order, omitting those P0 does not use (`IMPLEMENTATION_NOTES_ES.md` §1.1):

| Order | Handler | Citation | Note |
|---|---|---|---|
| 1 | `HttpRequestDecoder` + composite cumulator | `N4/Netty4HttpServerTransport.java:381-401` | as Tier 1a |
| 2 | `Netty4HttpFlowControlHandler` | L428 | needs explicit `ch.read()` since `setAutoRead(false)` (L331); the harness plays the role of the read at L508 |
| 3 | `HttpContentDecompressor` | L430-450 | kept, transparent for requests without `Content-Encoding` |
| 4 | `HttpResponseEncoder` subclass | L451-461 | renders responses to bytes for comparison |
| 5 | `Netty4HttpContentSizeHandler(maxContentLength)` | L462 | `http.max_content_length` 100 MiB; lowered to 1 KiB in the AF-13/14 experiments |
| 6 | `Netty4EmptyChunkHandler` | L491 | |
| 7 | second `Netty4HttpFlowControlHandler` | L494 | |
| 8 | `Netty4HttpPipeliningHandler(pipeliningMaxEvents 10000, …)` | L495-504 | needs its transport/`HttpPipelinedRequest` consumer: use the real `Netty4HttpServerTransport`'s `HttpChannelHandler` if constructible in-process, otherwise a thin stand-in that calls the real `AbstractHttpServerTransport.handleIncomingRequest` |

Not present: compressor (L464-487, `http.compression=false` for Tier 1b, matching the recommended P0 modelling), TLS, validator, accept-channel, read timeout, leak detection (L488-490).

REST layer: **stubbed to the contracts of `CONTRACTS.md`**: a `RestController`/dispatcher stand-in that (K-STATUS) answers each dispatched request with a configurable status, never adds `Connection` (K-NO-CONNECTION), answers at most once (K-ONCE), and with a mode switch
*immediate* / *after body complete* / *held until released by the harness* (K-EARLY and the pipelining experiments of AF-14). The real `RestController` is used only in Tier 2, where its 405/404/400 behaviour (AF-10, AF-17) is observable.
The harness must also drive `es_rest_request_parse_fails`: left `false` except in the AF-10 runs (use a real `RestRequest.request` failing on a bad percent-escape instead of a flag).

Tier 1b output is compared against `machine(es_machine_as_shipped, events)` where events = `Es_machine_client_bytes` per segment, then `Es_machine_client_input_closed` if used, and `Es_machine_rest_response_ready` events replayed from the stub's actual answers (so the comparison is of *transport* behaviour given identical REST behaviour, as in `CONTRACTS.md`).

Why in-process first: segmentation is exactly controlled (§6), the run is deterministic and fast (10^5-10^6 inputs/hour feasible), and `EmbeddedChannel` is the cheapest place to find transcription errors (comparison **M**) before involving sockets.

## 6. Randomised segmentation (including AF-18)

Segmentation is a first-class input dimension, because the model claims independence only under `netty_limits_ok` (`Netty_Segmentation_Independence.thy:266`) and shows counter-examples beyond it.
For every input of every experiment run in Tier 1 (a) the whole-buffer delivery, (b) byte-by-byte, (c) ≥ 8 random segmentations (cut points i.i.d. with p ∈ {0.5, 0.1, 0.01}), (d) **all two-way splits** for inputs ≤ 64 octets, (e) targeted cuts: before/after each CR, LF, `:`, blank line, chunk-size line, between the CR and LF of every terminator.
Checks:
* **Independence check (model *and* real):** the normalised output (§3) is equal across (a)-(e), *except where `netty_limits_ok` fails* and the model predicts a difference. Inside the limits any difference in real Netty is a finding (the model proves independence, up to content granularity, from the resumability hypothesis `netty_resumable`, whose per-state lemmas are only "argued ... and checked by evaluation": `IMPLEMENTATION_NOTES_DECODER.md` approximation 15). This is the dynamic test of that unproved hypothesis.
* **Model agreement per segmentation:** for each segmentation, `decode(as_shipped, segs)` equals real (comparison M); this includes the over-limit cases, where the model is expected to *reproduce Netty's dependence*, not hide it.
* **AF-18 boundary matrix** (limits: initial line 4096, header section 16384; `HeaderParser.parse` HOD:1319-1360, `LineParser.skipLineChars` HOD:1397-1416):
  * request line of `L` octets (excluding CRLF) for `L` ∈ {4094, 4095, 4096, 4097, 4098}, terminated by CRLF; cuts: whole; between CR and LF; one octet before CR; every position within the last 8 octets; byte-by-byte. Predicted: `L = limit` accepted whole, rejected (`TooLongHttpLineException`) when the read ends between CR and LF (`netty_ex_limit_line`-style examples at `Netty_Segmentation_Independence.thy:235-239`).
  * leading control-character run of `n` octets of CR/LF (every mix: all CRLF pairs, all LF, alternating) with `n` ∈ {1, 2, limit-1, limit, limit+1, 2·limit} before a valid request; deliveries: whole; byte-by-byte; fixed chunk sizes {2, 7, 64, 4096, 4097}. Predicted: `n > limit` rejected whole, skipped when split finely (HOD:1403-1407).
  * header section cumulative size `S` ∈ {limit-2, limit-1, limit, limit+1} with one long field vs many short ones, same cut families.
  * the same three families with the **ES pipeline** (Tier 1b) to see what the client observes: a 400 (+ close?) for one segmentation and a normal answer for another.
* Verdict: AF-18 is **confirmed** if any input of the matrix has two segmentations with different normalised outputs (in real Netty, matching the model's prediction); **refuted** if all are identical.

**Tier 2 segmentation** is best-effort: `TCP_NODELAY`, one `write`+`flush` per segment and a pause (1-20 ms, randomised) so the kernel and server's read (receive predictor 64 KiB: `http.netty.receive_predictor_size`, `IMPLEMENTATION_NOTES_ES.md` §2.1) are likely, but not guaranteed, to see the intended boundaries. A Tier 2 finding that depends on segmentation counts as confirmed only if it is reproduced in Tier 1b with the same segmentation.

## 7. Exhaustive small-alphabet search for `Leniency_Divergence`

Purpose: test the claims of `Requirements/Leniency_Divergence.thy` against the *real* decoder, and look for leniency axes the model does not know about. The theory proves (not tested here): conservativity, "divergent ⇒ strict-malformed",
"divergent ⇒ per-flag trigger present" (`triggers_of`, L875, over-approximation; sound, not complete), and defines the trace predicate `divergent_input_rejected_and_closed` (L1013). Dynamic checking asks: (a) is the exported *code* consistent with the theorems, (b) which leniency profile does real Netty (ES config) implement, (c) do divergent inputs really get 4xx and close from ES.

**Enumerated space.** Not raw bytes (256^n), but a small alphabet of *atoms* composed into streams, chosen so that every one of the seven flags (`record leniency`, `Request_Model.thy:201`: `bare_LF_terminator`, `skip_leading_CRLF`, `bare_CR_to_SP`, `NUL_to_SP`, `ignore_ws_lines_after_start_line`, `lenient_request_line_ws`, `obs_fold_to_SP`) and each `leniency_trigger` constructor (`Leniency_Divergence.thy:853`) can occur:

| Atom class | Atoms (≈ 16 in total) |
|---|---|
| leading junk | ε, `\r\n`, `\n`, `\r` |
| request line | `GET / HTTP/1.1`, `GET\t/ HTTP/1.1` (HT separator), `GET  / HTTP/1.1` (double SP), `GET / HTTP/1.1` with trailing SP |
| field line | `Host: a`, ` Host: a` (WS-led, first header position), `A: b\x00c` (NUL), `A: b\rc` (bare CR), `A: b`, ` c` (fold continuation) |
| terminator | `\r\n`, `\n`, `\r` (bare CR) |
| end | blank line `\r\n`, `\n`, none (unterminated) |

Streams are the compositions `junk? line term (field term){0..3} end` over these atoms: 4·4·3·(6·3)^k·3 for k ≤ 3 gives ≈ 10^5-10^6 streams, enumerated exhaustively, plus all two-way and byte-by-byte segmentations of those with a trigger (so the segmentation axis is crossed with the flags). A second exhaustive pass uses a **true byte alphabet** {`G`, `/`, SP, `H`, `1`, `:`, `a`, CR, LF, HT, NUL} for all strings of length ≤ 7 (11^7 ≈ 1.9·10^7, oracle-only prefilter, see below) wrapped in the fixed frames `GET / HTTP/1.1\r\n<…>\r\n\r\n` and `<…>GET / HTTP/1.1\r\n\r\n`.

**Oracle-only checks (cheap, run over the whole space):**
1. `divergent(s)` (128 configurations of `all_leniencies`) ⇒ `strict-malformed(s)` (conservativity), and ⇒ `triggers(s) ∖ {head_unterminated} ≠ ∅` or `head_unterminated ∈ triggers(s)` (soundness). Any counter-example = export defect or theorem mis-statement (§2 risk 2).
2. Over-approximation rate: the share of streams with a trigger that are *not* divergent, per trigger. Informational; reported so that "sound but loose" is quantified (the theory says the converse is false: the triggers are over-approximations).

**Against real Netty (Tier 1a, whole and byte-by-byte):**
3. **Profile inference.** For each stream let `Real(s)` be the normalised outcome (rejected / incomplete / accepted with parsed method, target, version, headers). Compute for each of the 128 leniency settings the model outcome (`framing_outcome`/`parsed_request`). Netty is **inside the family** for `s` if `Real(s)` equals the outcome of at least one setting. Tabulate, per stream class, the set of settings that match; aggregate into a *Netty leniency profile* (e.g. "bare LF: off; leading CRLF: on up to 4096; bare CR in request line: on (HOD:1263-1265) but off in fields; obs-fold: on; ...") to be compared with the "Not divergences" table of `ASSUMED_FIXES.md`. A stream where Netty is in the family for no setting is an **unmodelled axis** (new finding candidate; AF-03, AF-07 are known such cases).
4. **Trigger soundness against the real decoder.** If real Netty accepts `s` but `s` is strict-malformed, then `triggers(s)` must be non-empty (otherwise Netty's leniency is outside the seven flags; log as `UNMODELLED_LENIENCY`).
5. **Mixed acceptance.** For streams the oracle classes `mixed_acceptance`/`interaction_class` (L1214-1217) verify that real Netty's choice is one of the allowed readings (`accepted_readings`, L1205).

**Against real ES (Tier 1b, then Tier 2 for the ≈ 10^3 divergent streams):**
6. `divergent_input_rejected_and_closed` (L1013) of the *real* trace: a divergent stream must get a 4xx first response and the connection must be closed, independent of the `rq_close` tag. With AF-01 as shipped this is expected to fail for every divergent stream that fails after the request line on HTTP/1.1 (zombie, no close); count and classify.

**Framing axes** (the four "Framing axes" of the theory; each varied separately, the rest fixed; the first request only). Skeleton `POST / HTTP/1.1\r\nHost: a\r\n<framing fields>\r\n\r\n<body>` plus a *second request appended*, so a framing difference shows as a different request count:
* Content-Length syntax (`CL_list_of_equal_values`; `content_length_trigger` L1407): values {`0`, `4`, `04`, `+4`, `-1`, ` 4` (OWS), `4 4`, `4,4`, `4, 5`, `4,`, `,4`, empty, `99999999999999999999`, `9223372036854775807`, `9223372036854775808`}, single and duplicated line.
* Unknown transfer codings (`known_codings`, AF-16; `coding_trigger` L1500): `chunked`, `CHUNKED`, `gzip, chunked`, `foo, chunked`, `chunked, gzip`, `chunked, chunked`, `identity`, `chunked;x=y`, empty, and HTTP/1.0 + TE.
* Chunk extensions (`max_chunk_ext_length`, `chunk_ext_trigger` L1571, AF-08): none, `;a`, `;a=b`, `;a="q"`, `;a="\xe9"`, `;;`, `;"`, `;a b`, extension of length {1, 100, 4096, 5000}.
* TE together with CL (`te_cl_trigger` L1636, `body_framing_cl_first` L1639): both present in both orders, with a chunked body and with a CL-sized body, then the second request: tests which framing Netty used (the model hard-codes TE winning).
For each combination compare `Real` with `framing_outcome` under the model parameter value Netty is believed to use (`allow_duplicate_content_lengths=false`, `use_rfc9112_transfer_encoding=true`: `IMPLEMENTATION_NOTES_DECODER.md` A1).

## 8. Comparator and discrepancy log

**Comparator** (one per tier; pure function of (real normal form, model normal form), no model knowledge inside): returns `AGREE` or a structured diff naming the first differing object/response/field and the position in the input.
Two layers of expected values are compared every time: `as_shipped` (M) and, where defined, the spec verdict (S), so one run produces both.

**Discrepancy log.** One JSON object per line, append-only, keyed by a content hash of (octets, segmentation, tier, settings):

```json
{
  "id": "sha256:…", "when": "2026-12-28T13:30Z",
  "versions": {"netty": "4.1.142.Final@173ddd58ba", "es": "3087140d6f7a", "oracle_session_commit": "<git sha>", "jdk": "…"},
  "settings": {"profile": "P0", "http.max_content_length": "100mb", "http.compression": false},
  "tier": "1a|1b|2", "comparison": "M|S|F",
  "input": {"hex": "474554…", "segments": [12, 40, 7], "origin": "seed:AF-01-a | grammar:… | mut:AF-01-a>dup-header>…"},
  "tags": {"rows_firing": ["R9112-5.1-01"], "intended_rows": ["R9112-5.1-01"], "af": ["AF-01"],
           "spec_class": "malformed", "triggers": [], "netty_state_path": ["READ_INITIAL","READ_HEADER","BAD_MESSAGE"]},
  "expected": {"source": "model:as_shipped", "normal_form": {"…": "…"}},
  "actual":   {"normal_form": {"…": "…"}, "raw_response_hex": "…", "close": "EOF|RST|OPEN"},
  "diff": "response[0].status: expected 400, got 200",
  "repro": {"count": "5/5", "also_in_tier1": true, "segmentation_dependent": false},
  "classification": "UNTRIAGED | MODEL_BUG | AF_CONFIRMED:AF-01 | AF_REFUTED:AF-01 | NEW_FINDING | SPEC_QUESTION | HARNESS_ARTEFACT | FLAKY",
  "resolution": {"kind": "model-fix|assumed-fixes-update|junit|upstream|none", "ref": "commit / AF id", "approved_by_user": false}
}
```

Rules: every record is reproduced ≥ 5 times (Tier 2: fresh connection each time) before triage; `FLAKY` only if < 5/5 and no segmentation explanation; duplicates are collapsed by minimising the input
(delta-debug octets and segments while the diff signature is preserved) and by *signature* = (tier, comparison, diff field, AF/row tags). Triage works on one minimised representative per signature.

## 9. Agreement criteria

A tier is **accepted** (the model is considered a faithful, validated abstraction for that tier) when all of:
1. **M-agreement:** zero `UNTRIAGED`/`MODEL_BUG` signatures remain over (i) all seeds, (ii) ≥ 10^6 grammar/mutation inputs for Tier 1a and ≥ 10^5 for Tier 1b, each with ≥ 10 segmentations, (iii) the full §6 AF-18 matrix and the §7 exhaustive space. Disagreements that are *explained* (AF-18 over-limit dependence, content coalescing) are not failures if the model predicts them (the model's `as_shipped` output is compared segmentation by segmentation).
2. **Coverage:** every `TRACE` row of Part A of `REQUIREMENTS_SERVER.md` and every `PREDICATE` row of `REQUIREMENTS.md` that `requirement_table` holds meets the §4 quotas; all `HttpObjectDecoder` states and every `netty_exception` constructor are exercised in real Netty; the unhit-branch list (JaCoCo) is empty or each entry is justified.
3. **Tier agreement:** Tier 2 and Tier 1b agree on every input of the AF seeds and on a random sample of 10^4; residual differences are `HARNESS_ARTEFACT` with a stated cause (RST, receive-predictor coalescing).
4. **Spec comparison S** is not an acceptance criterion; it produces findings. Its report is the pair (rows with no spec/real disagreement in ≥ quota inputs, signatures that disagree).
5. Tolerances: byte-for-byte equality of normalised forms (no fuzzy matching); close detection by the §3 rules; no timing-based criterion other than "response within 5 s" and "close within *T* if expected".

A **row is validated** when the as-shipped model and real ES agree on all its inputs and the spec verdict is stable; otherwise it is annotated in the README coverage matrix as "validated: yes / no / disagreement (signature id)".

## 10. Seed inputs

Notation: `\r\n` etc. are octets; `…` is a valid head `GET / HTTP/1.1\r\nHost: a\r\n`; `V0 = GET / HTTP/1.1\r\nHost: a\r\n\r\n` (positive control: must be answered, not closed). Each seed is also run segmented (§6) and followed by `V0` as a second request (shows zombie/desync).
Expected = what the *spec* demands; the as-shipped prediction comes from the AF entry (§11).

### 10.1 Per requirement row (ids from `REQUIREMENTS.md`; server-side id from `REQUIREMENTS_SERVER.md` in brackets)

| Row | Seed(s) | Spec expectation |
|---|---|---|
| R9112-2.2-10 [S9112-2.2-01] (anchor) | `\x00\x01\r\n\r\n`; `GET / HTTP/1.1\r\nHost a\r\n\r\n` (no colon); `GET / HTTP/1.1 junk` | 400 + close |
| R9112-2.2-02 (bare LF, leniency) | `GET / HTTP/1.1\nHost: a\n\n` | strict: 400 + close; with flag: V0 equivalent |
| R9112-2.2-04 [S9112-2.2-02] (bare CR) | `GET / HTTP/1.1\r\nA: b\rc\r\nHost: a\r\n\r\n`; `GET\r/ HTTP/1.1\r\nHost: a\r\n\r\n` | 400 + close unless `bare_CR_to_SP` |
| R9112-2.2-07 (leading CRLF) | `\r\n` ×1, ×2, ×4097, then V0 | accept ≥ 1 (SHOULD ignore) |
| R9112-2.2-09 [S9112-2.2-03] | `GET / HTTP/1.1\r\n Host: a\r\nHost: a\r\n\r\n` | 400 + close unless `ignore_ws_lines_after_start_line` |
| R9112-3-01 | `GET\t/\tHTTP/1.1\r\n…`, `GET  /  HTTP/1.1` | strict: 400; `lenient_request_line_ws`: accept |
| R9112-3-02 [S9112-3-01], R9112-3-03 [S9112-3-02], R9112-3-04 | method of 5000 letters; target `/` + 4100 × `a`; target of exactly 4094/4095/4096 | 501 / 414 / ≥ 8000 supported (RECOMMENDED; ES 4096 expected to miss) |
| R9112-3.2-01, -02 [S9112-3.2-01/-02], R9112-NK-05 | `GET /a b HTTP/1.1`, `GET /a"b<c> HTTP/1.1`, `GET /%zz HTTP/1.1`, `GET /a#b`, `GET /\xe9`, `GET  HTTP/1.1` (empty target) | 400 (or 301), never 2xx |
| R9112-3.2.2-06 | `GET http://h/ HTTP/1.1`, `OPTIONS * HTTP/1.1`, `CONNECT h:80 HTTP/1.1` | well-formed: not rejected by syntax (C2) |
| R9110-7.1-01 | `GET * HTTP/1.1`, `GET h:80 HTTP/1.1`, `CONNECT /x HTTP/1.1` | 400 |
| R9112-3.2-06, R9112-NK-11 [S9112-3.2-03] | no `Host`; two `Host` lines; `Host: a b`; `Host: [`; HTTP/1.0 without Host (must be accepted) | 400 (+ close per A-12); HTTP/1.0: accept |
| R9112-5.1-01 [S9112-5.1-01] | `Host : a`; `Host\t: a` | 400 |
| R9112-5.2-02 [S9112-5.2-01] | `A: b\r\n c\r\n` | 400 or fold→SP (`obs_fold_to_SP`) |
| R9110-5.5-04/-05 | `A: b\x00c`, `A: b\x01c`, `A: b\x7fc`, `A: \xe9` (obs-text, must be accepted) | CR/LF/NUL: 400 unless `NUL_to_SP`; obs-text: accept |
| R9110-5.4-02, R9110-17.5-01 | one header line of 16 KiB; 20 000 one-octet headers; a 100 000-octet value | 4xx, not truncated |
| R9112-6.1-01 [S9112-6.1-01] (positive) | valid chunked POST, trailers, zero-length chunk, hex digits upper/lower | accept (C2) |
| R9112-6.1-09 [S9112-6.1-07] | `Transfer-Encoding: gzip, chunked`, `foo, chunked`, `foo` | 501 (+ close) |
| R9112-6.1-12 [S9112-6.1-09], R9112-6.1-13 [S9112-6.1-10], R9112-6.3-02 [S9112-6.3-01] | `Content-Length: 4` + `Transfer-Encoding: chunked` (both orders) | reject (400) or TE alone; **close** |
| R9112-6.1-14 [S9112-6.1-11] | `POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\nContent-Length: 4\r\n\r\n…` | faulty framing, close |
| R9112-6.3-04 [S9112-6.3-02] | `Transfer-Encoding: chunked, gzip`; `Transfer-Encoding: gzip` | 400 + close |
| R9112-6.3-05, -06 [S9112-6.3-03/-04], R9112-NK-10 | `Content-Length`: `-1`, `+4`, `abc`, ``, `4 4`, `4, 4`, `4, 5`, two lines `4`/`4`, two lines `4`/`5` | 400 + close (identical list: either, MAY) |
| R9110-8.6-08 [S9110-8.6-01] | `Content-Length: 99999999999999999999`, `9223372036854775808` | exact or 4xx, never wrap |
| R9112-6.3-09 [S9112-6.3-05] | `Content-Length: 10` and 4 body octets then FIN; headers cut off then FIN | incomplete: no processing as complete; close |
| R9112-NK-08, -09 [S9112-6.3-06] | `GET` with no CL/TE followed by 8 octets and V0; `Sec-WebSocket-Key1/2` request | body length 0; the 8 octets begin the next request |
| R9112-7.1-02, R9112-7.1-03 [S9112-7.1-01] | chunk size `zz`, `-1`, ``, `0x4`, `7fffffff`, `80000000`, `ffffffffffffffffff`; missing CRLF after data; extra octet after data | exact or 400 |
| R9112-7.1-04 | `Transfer-Encoding: chunked;x=y` | error |
| R9112-7.1.1-01 [S9112-7.1.1-01], R9112-7.1.1-02 [S9112-7.1.1-02] | extensions `;a=b`, `;a="x"`, `;a="\xe9"`, `;;`, 5000-octet extension | ignored; over-long: 4xx |
| R9112-7.1.2-01 | trailers `X: y`; `Content-Length: \x00`; `Transfer-Encoding: x\x01` | valid retained/dropped; invalid: 400 |
| R9112-7.2-01 | `Transfer-Encoding: …` with `gzip;q=1` parameters | per row |
| R9110-6.2-06/-07 [S9110-6.2-01] | `HTTP/1.9`, `HTTP/1.2` (+ chunked), `HTTP/2.0`, `HTTP/0.9`, `http/1.1`, `HTTP/1.10` | 1.x: as 1.1; major ≠ 1: 505 + close (A-15); malformed: 400 |
| R9110-9.1-02 [S9110-9.1-01], R9112-NK-04 | `FOO / HTTP/1.1`, `get / HTTP/1.1`, method with `@` | valid token unknown: 501; non-token: 400 |
| R9110-9.3.6-02 [S9110-9.3.6-01] | `CONNECT h: HTTP/1.1`, `CONNECT h:99999 HTTP/1.1` | 400 |
| R9110-10.1.1-04a/-05/-08 [S9110-10.1.1-01/-02/-04/-05] | `Expect: foo`; `Expect: 100-continue` on 1.0; on 1.1 with `Content-Length: 4` and no body yet; on 1.1 with no body | 417 allowed; ignored on 1.0; 100 immediately when body follows |
| R9112-9.6-03/-05 (close handling, deferred part B; included because AF-12 depends on it) | `Connection: close`, `Connection: keep-alive, close`, `Connection: TE, close`, two lines, `CLOSE` | close after the response |

### 10.2 Per AF entry (as-shipped prediction in brackets; see §11 for the confirming experiment)

| AF | Seed(s) |
|---|---|
| AF-01 | (a) `…Bad Name: x\r\n\r\n` + V0; (b) same with `Connection: close` *before* the bad header; (c) same as HTTP/1.0; (d) failure in the request line (`GET / HTTP/1.1 x`); (e) `Content-Length: 1\r\nContent-Length: 2`; (f) `Transfer-Encoding: gzip`; (g) `Content-Length: 4` + `Transfer-Encoding: chunked` [400 on (a),(e),(f),(g) but **OPEN**; (b),(c),(d) close] |
| AF-02 | `POST /_bulk HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\nZZ\r\n`; chunk without trailing CRLF; trailer `Bad Name: x`; chunk size over-long line [REST answer for a truncated body, no 400, then OPEN] |
| AF-03 | the R9112-3.2-01 targets above [accepted by Netty, REST-layer outcome] |
| AF-04 | the Host seeds above [accepted] |
| AF-05 | target `/` + 4100 × `a`; method of 5000 letters [400, close (synthetic HTTP/1.0)] |
| AF-06 | `GET / http/1.1`; `GET / HTTP/2.0`; `POST … HTTP/1.2` + chunked; `GET / HTTP/1.9` [accepted / 400 for 1.2+TE; response echoes raw version] |
| AF-07 | `GET / HTTP/1.1\r\nHost: a\r\nSec-WebSocket-Key1: x\r\nSec-WebSocket-Key2: y\r\n\r\nGET /a H` `TTP/1.1\r\nHost: a\r\n\r\n` [8 octets eaten; second request mangled] |
| AF-08 | `1;a="\xe9"\r\nx\r\n0\r\n\r\n`; `1;;\r\nx\r\n…`; `1;"\r\n…`; `1;a b\r\n…` [first rejected; others accepted] |
| AF-09 | trailer `Content-Length: \x00`; `Transfer-Encoding: x\x01`; `Trailer: \x01` [accepted] |
| AF-10 | `GET /_search?q=%zz`; `GET /index%zz/_search`; `Content-Type: ;;;` [400 no close; 405; 400 no close] |
| AF-11 | any 400 / 413 / 417: inspect `Connection` header [absent on 400; present on 413/417] |
| AF-12 | `Connection: keep-alive, close`; `TE, close`; two `Connection` lines; `CLOSE`; HTTP/1.0 `keep-alive, X` [not closed except `CLOSE`] |
| AF-13 | `http.max_content_length=1kb`; chunked POST with 4 × 600-octet chunks in separate segments; lying `Content-Length: 5000` with 4 segments [> 1 × 413] |
| AF-14 | R1 held by the REST stub (Tier 2: `GET /_cluster/health?wait_for_status=green&timeout=5s` on a yellow cluster), R2 `Expect: foo` [417 first, then close, R1 never answered] |
| AF-15 | `GET / HTTP/1.0` + `Expect: 100-continue`; same with `Expect: foo`; `GET / HTTP/1.1` + `Expect: 100-continue` and no body [100 / 417 / 100] |
| AF-16 | `Transfer-Encoding: foo, chunked`; `gzip, chunked` with a real gzip body and with garbage [accepted by decoder; ES behaviour via `HttpContentDecompressor` unknown] |
| AF-17 | `FOO / HTTP/1.1`, `get / HTTP/1.1` [405 with `Allow`] |
| AF-18 | §6 matrix |

## 11. AF entry → confirming/refuting experiment

Experiments: **X1** Tier 1a decoder replay (§5); **X2** Tier 1b pipeline replay with REST stub (§5); **X3** Tier 2 socket on a real node (§3, close detection); **X4** segmentation matrix (§6); **X5** exhaustive small-alphabet search (§7); **X6** framing axes (§7); **X7** mutation/grammar campaign (§4).

| AF | Prediction under test | Confirm / refute experiment | Confirmed if | Refuted if |
|---|---|---|---|---|
| AF-01 | 400 written, **no** close for header-phase failure on HTTP/1.1 w/o `Connection: close`; later requests unanswered | X3 seeds (a)-(g) (primary), X2 | (a),(e),(f),(g): 400 then `OPEN`, probe unanswered; (b),(c),(d): EOF | EOF in (a) |
| AF-02 | invalid chunk → no 400, truncated body dispatched, zombie | X2 (stub records dispatched body), X3 with a body-echo endpoint | REST sees truncated body, answer ≠ 400, then `OPEN` | a 400 is produced |
| AF-03 | decoder accepts non-ABNF targets | X1 (decoderResult OK for each seed); X3 for the ES answer | `decoderResult.isSuccess()` | `Request` failure |
| AF-04 | no Host check anywhere | X3 (200/404 for no/duplicate/invalid Host), X5 | non-4xx answer | 400 |
| AF-05 | long target/method → 400, close, never 414/501 | X1 (`TooLongHttpLineException`), X3 (status, EOF) | status 400 + EOF | 414 or 501 seen |
| AF-06 | version leniencies; 1.2+TE → 400; raw version echoed | X1, X3 (inspect status-line version) | as listed | e.g. `http/1.1` rejected |
| AF-07 | 8-octet WebSocket body swallow | X1 (content bytes `GET /a H`), X6 (request count) | first request carries 8 content octets | zero-length body |
| AF-08 | `\xe9` in quoted ext rejected; `;;`, `;"` accepted | X1 (+ X6) | as listed | opposite |
| AF-09 | forbidden trailer names unvalidated | X1 | decoder success with control octets in trailer | failure |
| AF-10 | query escape 400 no close; path escape 405 | X3 (real `RestController`) only (not reproducible in stubbed X2) | 400+`OPEN`; 405 | 400+EOF / 400 for path |
| AF-11 | no `Connection: close` on 400; present on 413/417 | X2, X3 | header absent/present as listed | header on 400 |
| AF-12 | whole-value, first-line `Connection` match | X2, X3 (EOF vs `OPEN` after a normal response) | `CLOSE` closes; list/2-line do not | list form closes |
| AF-13 | repeated 413 | X2 (`max_content_length=1kb`, count responses), X3 | > 1 `413` before close | exactly 1 |
| AF-14 | 417 jumps the queue, drops R1 | X2 (held REST stub), X3 (slow health request) | 417 precedes R1 and R1 never arrives | R1 answered first |
| AF-15 | 100 for 1.0; 417 for `Expect: foo` on 1.0 | X2, X3 | `100`/`417` seen | ignored |
| AF-16 | unknown coding before `chunked` accepted, no 501 | X1 (decoder success), X3 (ES answer, including decompressor errors) | no 501 | 501 |
| AF-17 | unknown method → 405 | X3 | 405 | 501 |
| AF-18 | verdict depends on segmentation at the limits | X4 (primary), X5 (cross with flags) | two segmentations differ, as the model predicts | all identical |

Also required by the plan but not an AF: the "Not divergences" table of `ASSUMED_FIXES.md` (each row is a one-line X1 seed: expected as-shipped acceptance/rejection as stated there) is replayed as regression; a disagreement turns the row into a new AF.

## 12. From a confirmed discrepancy to a resolution

Triage order for each minimised signature (reproduced 5/5, tier-consistent):

1. **Compare M first.** Real ≠ as-shipped model ⇒ `MODEL_BUG` (or a mis-read AF). Action: correct the transcription in the `.thy` (with the Java quote and `file:line`), re-run `value` examples, re-run the proofs affected, add the input to the `Netty_Http_Object_Decoder`/pipeline *examples* (cite this log id), commit. No change to `ASSUMED_FIXES.md` unless the AF text made a wrong claim; then fix the text and mark the AF entry's "Status".
2. **M agrees, S disagrees** (real ES deviates from the RFC row as the model predicted) ⇒ `AF_CONFIRMED`. Action: change the AF entry's **Status** from SUSPECTED to CONFIRMED with the log id, minimal input and observed bytes; leave the model as is (it already encodes the fix). If the prediction was only partly right update *Implementation* and *Severity*.
3. **M agrees, S agrees** with an AF that predicted a deviation ⇒ `AF_REFUTED`: set the entry to REFUTED (keep the text for the record), remove the corresponding switch default from `…_assumed_fixes` or mark the switch as a no-op, and update the "Touching C1" counts in the summary. Proofs that used the fix as hypothesis are simplified.
4. **Real disagrees with both** the model and the spec in a way no AF covers ⇒ `NEW_FINDING`: draft a new `AF-19…` entry in the standard format (rows, RFC quote, implementation `file:line`, assumed fix, severity) with status CONFIRMED, add the switch to the variant records and the model, extend `Requirements/Leniency_Divergence.thy`'s inventory if it is a new axis (§7 step 3/4), and add a row to the README matrix.
5. **Spec question** (the RFC row is ambiguous, e.g. close origin A-12, status A-11, incomplete-input handling A-18): record in `REQUIREMENTS.md` ambiguities; no model change.
6. **Harness artefacts and flaky results** are fixed in the harness, not logged as findings.

**Downstream artefacts (each only with explicit user approval, never automatic):**
* **JUnit test.** For a CONFIRMED AF, a minimal failing test in the Elasticsearch or Netty test suites (`Netty4HttpServerTransportTests`-style for ES; `HttpRequestDecoderTest`-style for Netty) containing exactly the minimised input and the RFC-demanded outcome. Written only after approval, and kept separate from this repository's models (this repository holds no Java tests, per the ruling).
* **Upstream report.** An issue draft per CONFIRMED AF (title, RFC quote, minimal request, observed vs required, affected versions, severity incl. smuggling relevance for AF-07/AF-18), reviewed by the user; nothing is sent upstream without approval (`PLAN.md` F3). Security-sensitive entries (AF-01 zombie connections, AF-07, AF-18 smuggling-adjacent) go through the project's security-reporting route rather than public issues: the user decides.
* **Model update.** After any confirmed AF whose fix is *not* adopted upstream, the model keeps the as-shipped variant as the default for conformance claims and the README states which AF entries remain open.

## 13. Order of execution (when approved)

1. Oracle export and self-check (§2 risk 2); record the session commit.
2. Tier 1a on seeds (§10) and the existing `HttpRequestDecoderTest` examples; fix `MODEL_BUG`s until M-agreement on seeds.
3. §6 AF-18 matrix and §7 small-alphabet search in Tier 1a (cheapest, largest finding yield: AF-18, profile inference).
4. Tier 1b with the REST stub; AF-11/13/14/15 and the fixed/as-shipped pipeline variants.
5. Tier 2 on a real single node (P0) for AF-01, 02, 04, 10, 12, 16, 17 and the closing behaviour.
6. Grammar/mutation campaign (§4) with coverage steering; then agreement criteria (§9) and a coverage report appended to the README matrix.
7. Triage (§12); update `ASSUMED_FIXES.md` statuses; report to the user for the JUnit/upstream decisions.

## 14. Open questions

1. **Real pipeline in-process.** Can `Netty4HttpPipeliningHandler` (and `AbstractHttpServerTransport.handleIncomingRequest`) be driven from an `EmbeddedChannel` without a full node, or must Tier 1b use the node's transport with a test `HttpServerTransport.Dispatcher`? Decides how much of Tier 1b is real (to be settled by reading `Netty4HttpServerTransportTests` before building).
2. **Oracle language and the ABNF matcher's executability.** Does `export_code` of `stream_malformed`/`fires` (deep ABNF matcher) generate and run fast enough, and is the generated code free of non-executable constructs such as `SOME`? Fallback if not: use the oracle only for `decode`/`machine`/`framing_outcome` and rely on `rows_firing` computed in Isabelle by `value` for the seed set only.
3. **Selection for S.** Which selection is "the" spec under test: `enabled_default` (MUST/SHOULD, includes SHOULD rows such as AF-05/AF-16/AF-17) or only MUST? The log records both verdicts; the user should say which counts for the headline.
4. **Node for Tier 2.** A single-node ES from the pinned commit started under P0 (`xpack.security.enabled=false`, `http.compression=false`), run by the user, or an in-JVM `ESIntegTestCase`-style node? Affects AF-10/17 (real `RestController` routes).
5. **Compression.** `http.compression` defaults to true; P0 is stated with it off. Run Tier 2 additionally with it on (and with `Accept-Encoding: gzip`) to check the "transparent" assumption (`IMPLEMENTATION_NOTES_ES.md` S9)?
6. **Scale and resources.** Are the 10^6/10^5-input targets of §9 acceptable, and may Tier 2 run against a node on this machine?
7. **Disclosure.** For smuggling-adjacent AF entries (AF-07, AF-18, AF-01), whom to contact and when (§12)?
