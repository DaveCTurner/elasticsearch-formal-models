# Netty decoder contract

Session `Netty_Contract`: `Contract_Statement.thy` (statements, sanity instances, divergence examples), `Assumptions.thy` (premises by name), and the soundness proof theories ending in `Decoder_Sound.thy`.
Statements closed with `oops` are not proved; everything marked "proved" below is checked.

## Status

* **Proved:** `decoder_sound_proved : decoder_sound_contract` (`Decoder_Sound.thy`) for every segmentation (non-empty reads), both `input_closed` values, under the twelve assumed
  fixes (`contract_fixes`; table in `docs/ASSUMED_FIXES.md`). Soundness is all that `dispatch_safe` (ES_Model) uses.
* **Not proved** (closed with `oops` in `Contract_Statement.thy`): completeness `decoder_complete_holds`, the combined `decoder_contract_holds`, the contract parts, `segmentation_independence_holds`,
  `restart_after_complete_holds`, `stagewise_decomposition_holds`, `contract_from_parts`, `decoder_contract_first`, `failure_is_last`, `contract_malformed_reported`. Completeness is blocked by divergence **D5**
  (see Divergences). Each contract part is a full equivalence of Netty's checks with the profile grammar for all request lines, field lists and bodies; only their soundness halves are proved (see Proved).
* `segmentation_resumable` (A7) is unproved and not needed: `Segmentation_Reduction.thy` derives segmentation independence from it (evidence by evaluation only); soundness is proved directly for every segmentation.
* D1-D3 are resolved by profile narrowing (AF-27..29); D6 by AF-31. D4 is a liveness gap only. AF-18(b) is not modelled (limits are out of scope).

## The contract in one paragraph

For an input within the decoder's limits, for every segmentation into reads, for both values of `input_closed` (channel inactive after the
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
| `decode_reads cfg segs input_closed` | `netty_decode_segments contract_fixes cfg segs input_closed` |
| `is_segmentation segs raw` | reads are non-empty, concatenate to `raw` |
| `within_limits raw` | ES-config decoding equals decoding with initial-line and header limits 2^64, for every segmentation and both `input_closed` |
| `decoded_message`, `group_objects`, `msgs_of` | group the object stream (head, contents, last) into messages; content cuts are read dependent, so the contract talks about grouped messages |
| `decoded_request dm` | the explicit abstraction: Netty head/data to a profile `req` record (examples proved by `eval`) |
| `message_matches dm req` | decoded message equals profile request (unchunked: body equal; chunked: decoded body, trailer agreement) |
| `decoder_agrees` / `decoder_contract` | the sequence/pipelining contract over `profile_stream`; `decoder_contract_holds` is the unproved (oops) theorem |
| `contract_first` | single-request version (first message vs `expected_outcome raw`); `decoder_contract_first` (oops) |
| `failure_is_last` | after a failure object nothing more is emitted |

End of input: `input_closed = True` is `netty_channel_input_closed`: an incomplete head then yields a `Premature_channel_closure_exception` failure
(Netty reports, the profile says incomplete); the contract's (c) part is stated for `input_closed = False` strictly, and for `input_closed = True` only
"no LastHttpContent for the pending request" (`pending_ok input_closed`).

## Per-part sub-statements and the implication

| part | what | profile rows | Netty methods |
|---|---|---|---|
| `contract_part_leading_lines` | leading CRLFs | AF-25 / R9112-2.2 | `skipControlCharacters`, `LineParser` |
| `contract_part_request_line` | method SP target SP version | R9112-3, 3.1, 3.2 | `splitInitialLine`, `createMessage`, `isValidTarget`, version fix |
| `contract_part_header_fields` | field syntax, obs-fold, whitespace | R9112-5, 5.1, 5.2 | `readHeaders`, `splitHeader` |
| `contract_part_framing_selection` | CL/TE selection, 0 body for GET, CONNECT | R9112-6.1, 6.2, 6.3 | `isContentAlwaysEmpty`, `contentLength`, `isTransferEncodingChunked` |
| `contract_part_content_length_body` | exact body of CL octets | R9112-6.2 | `READ_FIXED_LENGTH_CONTENT` |
| `contract_part_chunked_body` + `contract_part_chunk_extensions` | chunks, extensions | R9112-7.1, 7.1.1 | `READ_CHUNK_SIZE`, `getChunkSize`, `READ_CHUNKED_CONTENT` |
| `contract_part_trailers` | trailer section | R9112-7.1.2 | `READ_CHUNK_FOOTER`, `readTrailingHeaders` |

`segmentation_independence`: the result of any segmentation (grouped) equals that of the whole buffer ; `restart_after_complete`: decoding the rest after a complete request equals decoding fresh;
`stagewise_decomposition` (decomposition by decoder state): the whole-buffer result splits into head and body phases (`head_selects_framing`, `message_bodies`).
`contract_from_parts` (oops): the contract parts + `segmentation_independence` + `restart_after_complete` + `stagewise_decomposition` imply `decoder_contract`.

## Premises (Assumptions.thy)

A1 within limits; A2 all twelve fixes (`all_twelve_fixes_on`, proved); A3 leading-CRLF caveat; A4 Netty only decodes, never responds or closes;
A5 Elasticsearch uses the 3-argument decoder (`es_config_options`, proved); A6 reads are non-empty, any segmentation possible, `input_closed` after the last read.

## Leading CRLFs (AF-25) caveat

Profile accepts any number of CRLF before the request line. Shipped Netty skips any run of CR/LF in `skipControlCharacters`, per read
(state-dependent), and counts the run against the initial-line limit. With the AF-25 fix (CRLF pairs only) all probes (1, 2 and 4100 pairs,
whole buffer and byte by byte, both `input_closed`) gave identical results; bare LF / bare CR first are rejected identically. So the caveat is: the fix is
assumed, and the leading-lines part quantifies over all segmentations including cuts inside the run; a run longer than the initial-line limit is outside `within_limits`
only if the model charges it (observed: no effect at 4100, so it is not charged under the fix).

## Sanity (all proved, by `eval` on the real decoder)

GET+Host, POST with Content-Length 3, chunked POST (`0 CRLF CRLF`), malformed (`GET / HTTP/1.2`), incomplete (`GET / HTTP/1.1 CRLF`),
each under whole buffer, byte-by-byte, and (for complete ones) a two-way cut, for both `input_closed`. Profile side by the real `expected_outcome`
(`example_basic`, `example_content_length`, `example_chunked`, `profile_malformed_of_bad_version`, `profile_complete_prefix_unique`).
Non-triviality: `contract_first_not_trivial_*` show that wrong decoder outputs are rejected.

## Divergences

Streams on which the contract would be false as first stated, and how each is resolved.

| # | stream | Netty (all fixes, ES config, any segmentation) | profile | resolution |
|---|---|---|---|---|
| D1 | `GET / HTTP/1.1<SP> CRLF CRLF` | head failure, `IllegalArgumentException` (HttpObjectDecoder L1121-1129) | complete GET / | profile narrowed (AF-27): request line must not end in SP/HT; proved: `trailing_sp_request_line_profile`, `trailing_sp_request_line_netty`, `trailing_sp_request_line_*` |
| D2 | `HT GET / HTTP/1.1 CRLF CRLF` (also VT, FF) | `InvalidLineSeparatorException` (L1412-1413) | complete GET / | profile narrowed (AF-28): no ISO control octet before the method; proved: `leading_ht_request_line_profile`, `leading_ht_request_line_netty` |
| D3 | `POST / HTTP/1.1`, `Transfer-Encoding: chunked`, CRLF CRLF, `80000000 CRLF` | `NumberFormatException` failure (`Integer.parseInt`, getChunkSize) | incomplete (chunk size unbounded) | profile narrowed (AF-29): chunk size < 2^31; Netty side proved: `chunk_size_over_int_max_netty_fails` |
| D4 | chunk-size line `zz` without CRLF (also CL+TE head awaiting blank line) | no output (waits for the line terminator; with `input_closed` a premature-closure failure) | malformed (early detection) | safety kept; liveness only under CRLF CRLF padding (`contract_malformed_reported`, unproved); `counter_malformed_not_yet_reported` proved |
| D5 | `X:` (empty value) CRLF `  c` (obs-fold continuation) | rejected: the folded value starts with SP and fails the first-character check of the value validator | accepted (value `c`, or empty for a blank continuation) | **open**: completeness holds only after a narrowing, either the profile rejects an obs-fold continuation of an empty-valued line, or an assumed fix skips the leading SP. Soundness is unaffected |
| D6 | `POST / HTTP/1.1` CRLF `Transfer-Encoding: chunked;a=b, chunked` CRLF CRLF `0` CRLF CRLF | complete request: `isLastTransferEncodingChunked` / `containsCommaSeparatedTrimmed` compare whole trimmed members with `chunked`, so only the second member is chunked | malformed: `coding_name` of `chunked;a=b` is `chunked`, so two chunked codings, and chunked with parameters (R9112-7.1-04) | resolved by AF-31 (`netty_fix_transfer_encoding_chunked_parameters`): reject when a member has coding name `chunked` and is not exactly `chunked`. Same family: `chunked ;x, chunked`, `chunked x, chunked`. D6 was a soundness counterexample |

AF-19(b) (a continuation line that trims to empty is rejected; shipped Java appends a SP, so `X: a` + blank line decodes to `a ` while the profile gives `a`) is also needed for soundness of header values.

No divergence (probed on the Netty side; consistent with profile): CL via obs-fold, CL with trailing SP, CL `03`, `Transfer-Encoding: Chunked`,
TE across two lines, `gzip, chunked`, quoted-string chunk extension, trailers `X: y`, 8-bit octet in a field value, huge CL waits; Netty rejects
(as the profile does): CL `+3`, `-0`, `0x3`, `3, 3`, empty CL, chunk size `+3` / `3 `, TE in HTTP/1.0, CONNECT + CL, CL + TE, 4-word request line,
header without colon, HTTP/1.2, lowercase `http/1.1`.

## Proved

* `Decoder_Sound.thy`: `decoder_sound_proved : decoder_sound_contract` (no sorry, no oops): for EVERY segmentation (list of non-empty reads), either value of the
  end-of-input flag, with the 12 fixes (`contract_fixes`) and the ES config, every complete unfailed message the decoder emits is, in order, the profile's request at that position
  (`message_matches`, trailers included), objects are well shaped, and nothing is complete beyond the profile's requests. `within_limits` is not needed, and neither is
  `segmentation_resumable` (the invariant is maintained read by read).
* Proof structure: `soundness_invariant` (Decoder_Pend) = closed profile messages ++ message in progress (`soundness_pending_invariant`) ++ buffer. One `netty_decode` call is `post` (fall through / finished) per state:
  `Step_Simple` (BAD_MESSAGE, fixed length), `Step_Initial`, `Step_Header`, `Step_Chunk` (size, content, delimiter), `Step_Footer` (trailers; closes the message via
  `soundness_head_context_matches_chunked`); lifted over the call loop, channelRead, read_all, decodeLast and ended in `Decoder_Sound`.
* `decoder_agrees` is split into `decoder_sound` (every complete, unfailed decoded message is the profile's request at that position, nothing complete beyond)
  and `decoder_complete` (every profile request is delivered, the pending tail has the right shape); `decoder_sound_contract` / `decoder_complete_contract` / `decoder_contract`
  (the conjunction). `decoder_agrees_imp_sound`, `decoder_agrees_imp_complete`, `decoder_agrees_if_sound_and_complete` are proved.
* `Leading_Lines.thy`: the decoder half of the leading-lines part. `skip_crlf_rep_done` (any number of CRLF pairs are consumed and the skip stops at the first other octet),
  `skip_crlf_rep_empty`, `skip_crlf_rep_bare_lf` / `skip_crlf_rep_bare_cr` (rejected, buffer unconsumed from the offending octet), `skip_crlf_rep_lone_cr` (waits),
  `decode_read_initial_bare_lf_fails` and `..._independent_of_pairs`. The profile half (`expected_outcome` of `repeated_crlf n @ r` via `strip_leading`) and the assembly into `contract_part_leading_lines` are not proved.
* `Line_Parser.thy`: `header_parser_parse_line_sound`: an accepted line is `line CRLF rest` with no LF inside `line`.
* `Request_Line.thy`: decomposition of `splitInitialLine`, the grammar facts for the three words, `request_line_words_sound`.
* `Initial_Stage.thy`: `decode_read_initial_sound`, the stage theorem for READ_INITIAL under AF-25/AF-03/AF-06 and strict line parsing:
  input = `repeated_crlf k @ l @ CRLF @ rest`, `l` starts with a non-ISO-control octet and ends in a non-control non-whitespace octet, `split_words_acc [] l = [w0,w1,w2]` with
  method/target/version in the grammar, and the new decoder state holds the request with that line. These are the premises of the profile's `es_profile_head_ok` and of `profile_complete_via_normal`.
* `Header_Loop.thy`, `Header_Finish.thy`: `header_loop_sound`, `finish_sound`: the headers Netty hands on are the profile's folded field lines; ES's config does not rewrite them.
* `Segmentation_Reduction.thy`: the reduction `segmentation independence <= segmentation_resumable P` is proved. The hypothesis
  `segmentation_resumable` (one-read resumability of the decoder under the limit invariant) is not proved; evidence by evaluation only
  (`two_way_cuts_resumable_on_probes`: full-state equality and coalesced objects for every two-way cut of six probe inputs).
* The statements of D1-D3 are closed: `trailing_sp_request_line_profile`/`leading_ht_request_line_profile` (profile not complete) and `trailing_sp_request_line_netty`/`leading_ht_request_line_netty`/`chunk_size_over_int_max_netty_fails` (decoder fails).

## Open problems

* Completeness (`decoder_complete_holds`, `decoder_contract_holds`): open because of D5, and because contract parts as stated are full equivalences of Netty's checks with the profile grammar, which are not proved.
* `segmentation_independence_holds`, `restart_after_complete_holds`, `stagewise_decomposition_holds` (the whole-buffer result splits into head and body parts that depend only on the head and on the selected framing), and `contract_from_parts` (their conjunction with contract parts implies `decoder_contract`) are unproved.
* `decoder_contract_first`, `failure_is_last`, `contract_malformed_reported` (liveness of the failure report, see D4) are unproved.
* A structural (decidable) `within_limits` instead of the semantic definition.
* AF-18(b) (only the CR-at-limit part is modelled).
* The profile side of some probed candidates (VT, TE variants) was not evaluated, only the Netty side.
* `profile_stream` is defined locally in `Contract_Statement`; a bridge to `Peer_Reading.es_chain` is not proved.
* Trailer comparison: only trailers present in the profile are compared after dropping; this has not been checked against R9112-7.1.2.
