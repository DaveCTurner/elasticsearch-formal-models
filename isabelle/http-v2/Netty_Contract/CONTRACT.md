# Netty decoder contract (stage S5)

**Current status (end of S7/S8).**
* PROVED: `decoder_sound_proved : decoder_sound_contract` (`Decoder_Sound.thy`) for every segmentation (non-empty reads), both `ended` values, `within_limits`, under the twelve assumed
  fixes (`contract_fixes`; table in `conformance/ASSUMED_FIXES.md`). Soundness is all that `dispatch_safe` (ES_Model) uses.
* NOT PROVED (`oops` in `Contract_Statement.thy`): completeness `decoder_complete_holds`, the combined `decoder_contract_holds`, the classes K1-K7, `segmentation_independence_holds`,
  `restart_after_complete_holds`, `phase_decomposition_holds`, `contract_from_classes`, `decoder_contract_first`, `contract_malformed_reported`. Completeness is open, including divergence **D5**
  (empty-valued header followed by an obs-fold continuation: profile accepts, Netty rejects; not fixed). D4 (late malformed report) is a liveness gap only.
* `netty_resumable` (A7) is unproved but not needed: `Segmentation_Reduction.thy` derives segmentation independence from it (evidence by evaluation only); soundness is proved directly for every segmentation.
* D1-D3 resolved by profile narrowing (AF-27..29); D6 resolved by AF-31 (a soundness counterexample). AF-18(b) is not modelled (limits out of scope).
* The text below is historical ("phase 1: statements only"); the Phase sections at the end record what was proved.

Session `Netty_Contract`: `Contract_Statement.thy` (statements, sanity instances, counterexamples) and `Assumptions.thy` (premises by name).
Statements of the contract are closed with `oops` (no proofs yet, no `sorry`). Everything marked "proved" below is checked.

## The contract in one paragraph

For an input within the decoder's limits, for every segmentation into reads, for both values of `ended` (channel inactive after the
last read), with all twelve assumed fixes on (`contract_fixes = netty_all_assumed_fixes`) and the Elasticsearch configuration,
the objects emitted by `netty_decode_segments`, grouped into messages (`msgs_of`), agree with the profile:

* `expected_outcome` complete: each profile request of the pipelined stream (`profile_stream`) is matched by a decoded
  message with the same method, target, version, fields and body (`message_matches`; chunked bodies compared decoded, trailers
  compared after Netty's dropping of Content-Length/Transfer-Encoding/Trailer), complete (LastHttpContent) and not failed.
* malformed: the messages before the first malformed point are as expected, then at most one failed message, and nothing after
  it (BAD_MESSAGE discards); no complete message is emitted for the malformed request (safety). Liveness (that the failure is
  *reported*) is only conjectured, under CRLF CRLF padding (`contract_malformed_reported`), see D4.
* incomplete: no failure and no LastHttpContent for the pending request (`pending_ok`).

## Key definitions (Contract_Statement.thy)

| name | meaning |
|---|---|
| `decode_reads cfg segs ended` | `netty_decode_segments contract_fixes cfg segs ended` |
| `is_segmentation segs raw` | reads are non-empty, concatenate to `raw` |
| `within_limits raw` | ES-config decoding equals decoding with initial-line and header limits 2^64, for every segmentation and both `ended` |
| `decoded_message`, `group_objects`, `msgs_of` | group the object stream (head, contents, last) into messages; content cuts are read dependent, so the contract talks about grouped messages |
| `decoded_request dm` | the explicit abstraction: Netty head/data to a profile `req` record (examples proved by `eval`) |
| `message_matches dm req` | decoded message equals profile request (unchunked: body equal; chunked: decoded body, trailer agreement) |
| `decoder_agrees` / `decoder_contract` | the sequence/pipelining contract over `profile_stream`; `decoder_contract_holds` is the (oops) theorem |
| `contract_first` | single-request version (first message vs `expected_outcome raw`); `decoder_contract_first` (oops) |
| `failure_is_last` | after a failure object nothing more is emitted |

End of input: `ended = True` is `netty_channel_input_closed`: an incomplete head then yields a `Premature_channel_closure_exception` failure
(Netty reports, the profile says incomplete); the contract's (c) part is stated for `ended = False` strictly, and for `ended = True` only
"no LastHttpContent for the pending request" (`pending_ok ended`).

## Per-class sub-statements and the implication

| class | what | profile rows | Netty methods |
|---|---|---|---|
| K1 `class_leading_lines` | leading CRLFs | AF-25 / R9112-2.2 | `skipControlCharacters`, `LineParser` |
| K2 `class_request_line` | method SP target SP version | R9112-3, 3.1, 3.2 | `splitInitialLine`, `createMessage`, `isValidTarget`, version fix |
| K3 `class_header_fields` | field syntax, obs-fold, whitespace | R9112-5, 5.1, 5.2 | `readHeaders`, `splitHeader` |
| K4 `class_framing_selection` | CL/TE selection, 0 body for GET, CONNECT | R9112-6.1, 6.2, 6.3 | `isContentAlwaysEmpty`, `contentLength`, `isTransferEncodingChunked` |
| K5 `class_content_length_body` | exact body of CL octets | R9112-6.2 | `READ_FIXED_LENGTH_CONTENT` |
| K6 `class_chunked_body` + `class_chunk_extensions` | chunks, extensions | R9112-7.1, 7.1.1 | `READ_CHUNK_SIZE`, `getChunkSize`, `READ_CHUNKED_CONTENT` |
| K7 `class_trailers` | trailer section | R9112-7.1.2 | `READ_CHUNK_FOOTER`, `readTrailingHeaders` |

`segmentation_independence`: the result of any segmentation (grouped) equals that of the whole buffer (archive idea
`netty_decode_segments_whole_buffer`); `restart_after_complete`: decoding the rest after a complete request equals decoding fresh;
`phase_decomposition`: the whole-buffer result splits into head and body phases (`head_framing`, `body_view`).
`contract_from_classes` (oops): K1..K7 + `segmentation_independence` + `restart_after_complete` + `phase_decomposition` imply `decoder_contract`.

## Premises (Assumptions.thy)

A1 within limits; A2 all twelve fixes (`all_twelve_fixes_on`, proved); A3 leading-CRLF caveat; A4 Netty only decodes, never responds or closes;
A5 Elasticsearch uses the 3-argument decoder (`es_config_options`, proved); A6 reads are non-empty, any segmentation possible, `ended` after the last read.

## Leading CRLFs (AF-25) caveat

Profile accepts any number of CRLF before the request line. Shipped Netty skips any run of CR/LF in `skipControlCharacters`, per read
(state-dependent), and counts the run against the initial-line limit. With the AF-25 fix (CRLF pairs only) all probes (1, 2 and 4100 pairs,
whole buffer and byte by byte, both `ended`) gave identical results; bare LF / bare CR first are rejected identically. So the caveat is: the fix is
assumed, and K1 quantifies over all segmentations including cuts inside the run; a run longer than the initial-line limit is outside `within_limits`
only if the model charges it (observed: no effect at 4100, so it is not charged under the fix).

## Sanity (all proved, by `eval` on the real decoder)

GET+Host, POST with Content-Length 3, chunked POST (`0 CRLF CRLF`), malformed (`GET / HTTP/1.2`), incomplete (`GET / HTTP/1.1 CRLF`),
each under whole buffer, byte-by-byte, and (for complete ones) a two-way cut, for both `ended`. Profile side by the real `expected_outcome`
(`example_basic`, `example_content_length`, `example_chunked`, `profile_malformed_of_bad_version`, `profile_complete_prefix_unique`).
Non-triviality: `contract_first_not_trivial_*` show that wrong decoder outputs are rejected.

## Divergences found (the contract is FALSE as stated on these)

| # | stream | Netty (all fixes, ES config, any segmentation) | profile | NETTY_DIFFS / source | proposed resolution |
|---|---|---|---|---|---|
| D1 | `GET / HTTP/1.1<SP> CRLF CRLF` | head failure, `IllegalArgumentException` (HttpObjectDecoder L1121-1129) | complete GET / | "profile wider" (over-approximation, PROFILE.md section 2) | narrow profile: request line must not end in SP/HT (and see D2); proved: `d1_profile`, `d1_netty`, `d1_contract_false` |
| D2 | `HT GET / HTTP/1.1 CRLF CRLF` (also VT, FF) | `InvalidLineSeparatorException` (L1412-1413) | complete GET / | same | narrow profile: request line must not start with control whitespace; proved: `d2_profile`, `d2_netty` |
| D3 | `POST / HTTP/1.1`, `Transfer-Encoding: chunked`, CRLF CRLF, `80000000 CRLF` | `NumberFormatException` failure (`Integer.parseInt`, getChunkSize) | incomplete (chunk-size has no bound) | not in NETTY_DIFFS | add profile conjunct: chunk-size < 2^31 (like CL < 2^63), or treat as size limit in `within_limits`; Netty side proved: `d3_netty_fails` |
| D4 | chunk-size line `zz` without CRLF (also CL+TE head awaiting blank line) | no output (waits for the line terminator; with `ended` a premature-closure failure) | malformed (early detection) | profile semantic (extension-based) | keep safety; liveness only under CRLF CRLF padding (`contract_malformed_reported`); `counter_malformed_not_yet_reported` proved |

No divergence found (probed on the Netty side; consistent with profile): CL via obs-fold, CL with trailing SP, CL `03`, `Transfer-Encoding: Chunked`,
TE across two lines, `gzip, chunked`, quoted-string chunk extension, trailers `X: y`, 8-bit octet in a field value, huge CL waits; Netty rejects
(as the profile does): CL `+3`, `-0`, `0x3`, `3, 3`, empty CL, chunk size `+3` / `3 `, TE in HTTP/1.0, CONNECT + CL, CL + TE, 4-word request line,
header without colon, HTTP/1.2, lowercase `http/1.1`.

## Open questions

* A structural (decidable) `within_limits` instead of the semantic definition.
* `Peer_Reading.es_chain` could not be imported (stale heap, "Bad theory import"): `profile_stream` is defined locally; unify later.
* AF-18(b) (only the CR-at-limit part is modelled).
* The profile side of some probed candidates (VT, TE variants) was not evaluated, only the Netty side.
* Trailer comparison: only trailers present in the profile are compared after dropping; check against R9112-7.1.2 in phase 2.
* Liveness of (b) (needs `contract_malformed_reported` or a weaker profile notion of malformed-at-line-end).

## Phase 2 status

* D1-D3 are resolved on the profile side (AF-27..29); `d1_profile`/`d2_profile` (profile not complete) and `d1_netty`/`d2_netty`/`d3_netty_fails` (decoder fails) are proved. D4 unchanged.
* `HTTP_Profile.Peer_Reading` imports fine now (`Contract_Statement` imports it); `profile_stream` is still local, a bridge to `es_chain` is not yet proved.
* `Segmentation_Reduction.thy`: the reduction `segmentation independence <= netty_resumable P` is proved (ported from the archive). The hypothesis
  `netty_resumable` (one-read resumability of the decoder under the limit invariant) is NOT proved; evidence by evaluation only
  (`two_way_cuts_resumable_on_probes`: full-state equality and coalesced objects for every two-way cut of six probe inputs).

## Phase 2b: per-class proofs

* `Leading_Lines.thy` (checked): the decoder half of K1. `skip_crlf_rep_done` (any number of CRLF pairs are consumed and the skip stops at the first other octet),
  `skip_crlf_rep_empty`, `skip_crlf_rep_bare_lf` / `skip_crlf_rep_bare_cr` (rejected, buffer unconsumed from the offending octet), `skip_crlf_rep_lone_cr` (waits),
  `decode_read_initial_bare_lf_fails` and `..._independent_of_pairs` (the failure does not depend on the number of pairs).
  The profile half (`expected_outcome` of `crlf_rep n @ r` via `strip_leading`) and the assembly into `class_leading_lines` are not done.
* K2-K7 as stated quantify over ALL request lines, field lists and bodies: each is a full equivalence of Netty's checks with the profile grammar. The archive's analogous
  per-line agreement theories are 4.7k lines (Request_Line 751, Field_Line 589, Framing 590, Chunk_Extension 1177, Chunk_Size 446, Trailer 318, Line_Terminator 266) for the v1 model, plus
  the Head_*/Chunked_* machinery. They are not attempted in this session; they stay `oops`.
* `Assumptions.thy` now names A7, the resumability hypothesis.

## Phase 2c: soundness work (decoder emits => profile reads the same)

* `Contract_Statement.thy`: `decoder_agrees` is split into `decoder_sound` (every complete, unfailed decoded message is the profile's request at that position, nothing complete beyond)
  and `decoder_complete` (every profile request is delivered, the pending tail has the right shape); `decoder_sound_contract` / `decoder_complete_contract` / `decoder_contract`
  (the conjunction). `decoder_agrees_imp_sound`, `decoder_agrees_imp_complete`, `decoder_agrees_if_sound_and_complete` are proved. The two contract theorems stay `oops`.
* `Line_Parser.thy` (proved): `header_parser_parse_line_sound`: an accepted line is `line CRLF rest` with no LF inside `line`.
* `Request_Line.thy` (proved): decomposition of `splitInitialLine`, the grammar facts for the three words, `request_line_words_sound`.
* `Initial_Stage.thy` (proved): `decode_read_initial_sound`, the stage theorem for READ_INITIAL under AF-25/AF-03/AF-06 and strict line parsing:
  input = `crlf_rep k @ l @ CRLF @ rest`, `l` starts with a non-ISO-control octet and ends in a non-control non-whitespace octet, `words_aux [] l = [w0,w1,w2]` with
  method/target/version in the grammar, and the new decoder state holds the request with that line. These are the premises of the profile's `es_profile_head_ok` and of `profile_complete_via_normal`
  for the first line.
* Not yet done: header-field soundness (`netty_read_headers`), framing selection, Content-Length body, chunked body, trailers, the K1 profile half, assembly of `decoder_sound`.

## Phase 2d: AF-19 extension and divergence D5

* AF-19 (b), committed in Netty_Model: a continuation line that trims to empty is rejected (shipped Java appends a SP: `X: a` + blank line decodes to `a ` while the profile gives `a`; three streams in `Netty_Examples.thy`). Soundness of header values depends on it.
* **D5 (completeness gap, known, not fixed).** `X:` (empty value) followed by a continuation, e.g. `X:` CRLF `  c`: the profile accepts (value `c`, or empty for a blank continuation), Netty rejects because the folded value starts with SP and fails the first-character check of the value validator. So `decoder_complete` holds only after a narrowing, to be decided: either the profile rejects an obs-fold continuation of an empty-valued line, or an assumed fix skips the leading SP. Soundness is unaffected.

## Phase 3: header block proved; divergence D6 (soundness FALSE)

* Proved: `header_loop_sound` (Header_Loop), `finish_sound` (Header_Finish): the headers Netty hands on are the profile's folded field lines; ES's config does not rewrite them.
* **D6 (soundness counterexample, found while planning the framing bridge).** Stream
  `POST / HTTP/1.1` CRLF `Transfer-Encoding: chunked;a=b, chunked` CRLF CRLF `0` CRLF CRLF.
  Netty (shipped logic, all 11 fixes on): complete request. `isLastTransferEncodingChunked` and `containsCommaSeparatedTrimmed` compare whole trimmed list members with `chunked`, so the member `chunked;a=b`
  is not chunked and the second member is the only one: chunked seen once, accepted (checked by `eval` on `msgs_of`).
  Profile: `coding_name` of `chunked;a=b` is `chunked`, so two chunked codings (`es_profile_request_ok`) and a chunked coding with parameters (R9112-7.1-04, selected): malformed.
  Same family: `chunked ;x, chunked`, `chunked x, chunked`.
  Proposed resolution (needs a decision): an assumed fix AF-31 in `netty_read_headers_transfer_encoding`: reject when some member of a Transfer-Encoding value has coding name `chunked` (as `coding_name`) and is not exactly `chunked`
  (RFC 9112 7.1: chunked has no parameters; 7.1-04 SHOULD treat as error). Alternative: widen the profile (count exact `chunked` members, unselect 7.1-04), which creates the opposite gap for `gzip, chunked;x`.

D6 resolved by AF-31 (`netty_fix_transfer_encoding_chunked_parameters`, Netty_Model; checked, examples in Netty_Examples). The Contract theories mentioning the fixes record still need rechecking (Assumptions text edited unchecked).

## Phase 5: decoder_sound PROVED

* `Decoder_Sound.thy`: `decoder_sound_proved : decoder_sound_contract` (no sorry, no oops): for EVERY segmentation (list of non-empty reads), either value of the
  end-of-input flag, with the 12 fixes (`contract_fixes`) and the ES config, every complete unfailed message the decoder emits is, in order, the profile's request at that position
  (`message_matches`, trailers included), objects are well shaped, and nothing is complete beyond the profile's requests. `within_limits` is not needed, and neither is
  `netty_resumable` (the invariant is maintained read by read, so segmentation independence is not used for soundness).
* Proof structure: `INV` (Decoder_Pend) = closed profile messages ++ message in progress (`pend_inv`) ++ buffer. One `netty_decode` call is `post` (fall through / finished) per state:
  `Step_Simple` (BAD_MESSAGE, fixed length), `Step_Initial`, `Step_Header`, `Step_Chunk` (size, content, delimiter), `Step_Footer` (trailers; closes the message via
  `head_ctx_matches_chunked`); lifted over the call loop, channelRead, read_all, decodeLast and input_closed in `Decoder_Sound`.
* Still `oops` (Contract_Statement): `decoder_complete_holds` / `decoder_contract_holds` (completeness; conditional on narrowing D5), `class_*` K1-K7 statements as stated
  (their soundness halves are the `*_Stage`/`*_Bridge` theorems), `segmentation_independence_holds`, `restart_after_complete_holds`, `phase_decomposition_holds`,
  `contract_from_classes`, `decoder_contract_first`, `failure_is_last`, `contract_malformed_reported`.
* Divergences: D1-D3 narrowed in the profile; D4 safety only; D5 open (`X:` + continuation: profile accepts, Netty rejects); D6 resolved by AF-31.
