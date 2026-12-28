# F1 — Fidelity review of the Netty models

Scope: `Impl/Netty_Decoder_Utilities.thy`, `Impl/Netty_Http_Object_Decoder.thy`, `Impl/Netty_Segmentation_Independence.thy` (skim),
against Netty 4.1.142.Final (commit 173ddd58ba). Reviewer did not edit any `.thy` file. Examples sections (`Utilities` 2458+,
`Decoder` 1790+) were not reviewed line by line (they are `by eval` lemmas, so they are checked mechanically).

## Result

**No DISCREPANCY that invalidates the C1 proofs was found.** 1 trivial citation error, 4 undocumented-approximation/coverage items
(all low severity), 0 untagged assumed fixes.

| Verdict | Count (groups below) |
|---|---|
| faithful | 40 |
| approximation-documented | 11 |
| undocumented-approximation | 4 (all Low/Info) |
| DISCREPANCY | 0 (1 citation nit) |

## Mechanical quote check

Every `[File.java:a-b]` + `@{verbatim ...}` quote in both main theories was compared with the Netty source by script:
96 quotes, 95 verbatim matches. The one mismatch is `DefaultHeaders.java:326-335` (Utilities ≈ line 1253): the quote starts
at `public T add(...)`, which is line 327 (`@Override` at 326 is not quoted). The `HttpVersion.java:126-165` quote (Utilities ≈ 1816)
uses a non-standard header and was checked by eye only.

## Table

| Definition (Isabelle) | Java location | Verdict | Details |
|---|---|---|---|
| `netty_header_parser_parse` | HttpObjectDecoder.HeaderParser.parse | faithful | `maxBodySize+2`, `size > maxLength` check ok |
| `netty_line_parser_skip_line_chars`, `netty_line_parser_parse` | LineParser | faithful | strict `isISOControl(b&0xFF)`, skipBytes-before-throw, processor choice ok |
| `netty_find_non_sp_lenient`, `netty_find_sp_lenient`, `netty_find_non_whitespace`, `netty_find_end_of_string` | findNonSPLenient etc. | faithful | `findEndOfString` never checks index `start` (returns 0) — modelled |
| `netty_split_initial_line`, `netty_split_header` | splitInitialLine / splitHeader | faithful | last-byte check, empty line → IOOBE, empty name left to validator |
| continuation-line append | readHeaders | faithful | `trim` = chars ≤ 32; AF-19 (no validation) is as shipped |
| Whitespace/ISO-control tables | HttpUtil / HttpHeaderValidationUtil | faithful | index 255 (byte 127) false, matches `b < Byte.MAX_VALUE` loop |
| token masks, `isValidTokenChar`, `validateCharSequenceToken`, `verifyValidHeaderValueCharSequence` | HttpUtil / HttpHeaderValidationUtil | faithful | |
| default name/value/trailer validators | DefaultHttpHeaders | faithful | |
| `isLastTransferEncodingChunked`, `normalizeAndGetContentLength`, `getWebSocketContentLength` | HttpUtil | faithful | trailing comma → empty piece, allowDuplicate path ok |
| `HttpMethod.valueOf`/ctor, `HttpVersion` strict, `version0` | HttpMethod / HttpVersion | faithful | lowercase `http/1.0` gives fresh object with keepAliveDefault=true — modelled |
| `createMessage` | HttpRequestDecoder.createMessage | faithful | order: version, method, URI |
| `getChunkSize`, `decodeHexNibble` | getChunkSize | faithful | skipBws, overflow ok |
| chunk-extension state tables, `checkChunkExtensions`, `finish` | HttpChunkLineValidatingByteProcessor | faithful | negative byte ⇒ IOOBE (AF-08 obs-text finding) |
| `netty_read_headers_*`, `handleTransferEncodingChunkedWithContentLength`, `readTrailingHeaders`, `isPermittedTrailingHeader`, `invalidMessage`/`invalidChunk`, `resetNow` | HttpObjectDecoder | faithful | CL `headers.set` re-order condition, TE order of checks, `== HTTP_1_1` identity check ok |
| `netty_decode_read_initial` | decode L385-392 | faithful | |
| `netty_decode_read_header` | decode L393-444 | faithful | SKIP_CONTROL_CHARS / READ_CHUNK_SIZE / `CL==0 ∨ (CL==-1 ∧ request)` / chunkSize set for fixed |
| `netty_decode_read_variable_length_content`, `…fixed_length_content` | decode L445-483 | faithful | |
| `netty_decode_read_chunk_size` | decode L488-506 | faithful | uses `Invalid_chunk_extension_exception` strict runnable, not the `defaultStrictCRLFCheck` (verified); order `checkChunkExtensions` → `getChunkSize`; size 0 → FOOTER, no fall-through |
| `netty_decode_read_chunked_content`, `…chunk_delimiter`, `…chunk_footer`, `…bad_message` | decode L507-557 | faithful | |
| `netty_decode` dispatch (fall-through chain) | decode | faithful | |
| `netty_decode_last`, `netty_decode_last_by_state` | decodeLast | faithful | requests: prematureClosure always true ⇒ reset only |
| `netty_channel_read`, `netty_channel_input_closed` | ByteToMessageDecoder | faithful | |
| `netty_call_decode` | callDecode | approximation-documented | `DecoderException` ("did not read anything but decoded a message") modelled as a stop; fuel = length+1 (argued, not proved) |
| exception messages | — | approximation-documented | |
| ASCII-only `toUpperCase`/`isWhitespace` (≤255) | String / Character | approximation-documented | checked that no Latin-1 char upper-cases into ASCII |
| non-strict HttpVersion branch; method-subclass branch of `validateRequestLineTokens` | | approximation-documented | not reachable by the configuration |
| `containsValue` via comma pieces | HttpUtil / DefaultHeaders | approximation-documented | trailing empty piece harmless for "chunked" |
| slices as copies; `HttpMessageDecoderResult` sizes; `isContentAlwaysEmpty` false for requests | | approximation-documented | verified: `HttpRequestDecoder.isContentAlwaysEmpty` returns false for `DefaultHttpRequest.class`; `createMessage` builds exactly that class |
| AF-03/04/06/07/08/09/16 definitions (`*_assumed_fix_af_NN`) | | faithful to the tagged fix | all carry AF tags |
| header order (`headers @ [(n,v)]`) | DefaultHeaders.add0/getAll | faithful | verified: bucket insertion is newest-first and `getAll` uses `addFirst`, so `getAll` is in insertion order |
| `contentConsumed`, `resetRequested`/`reset()`, `userEventTriggered` (Expect-100 handling), `UPGRADED` | HttpObjectDecoder L636-660, 719-735 | undocumented-approximation (Low) | Only `contentConsumed` and the `reset()` flag are mentioned as omitted; `userEventTriggered` → `reset()` (HttpExpectationFailedEvent) is a state transition outside the byte stream and is not modelled. Not reachable in C1 (no user events); suggest adding one sentence to "Approximations" |
| `netty_decode_last_by_state` READ_HEADER clears the buffer | decodeLast L592 | undocumented-approximation (Info) | Java uses `Unpooled.EMPTY_BUFFER` and does not skip the cumulation; model empties it. No observable effect (decodeLast is terminal). |
| `netty_decode_read_header`: IAE case sets state before invalid_message | decode L407 | faithful (Info) | final state BAD_MESSAGE in both |
| `DefaultHeaders.java:326-335` citation | Utilities ≈1253 | citation nit (Trivial) | change to `327-335` or include the `@Override` line |
| `AsciiString` case-insensitive comparison assumed A-Z only | AsciiString.contentEqualsIgnoreCase | undocumented-approximation (Low) | I did not independently verify that the model's A–Z folding equals `AsciiString.toLowerCase` for all bytes 128–255 (Java `AsciiString` folds only A–Z, so this should hold); add a note |
| `netty_limits_ok` / `netty_resumable` hypotheses | — | proof-assurance gap (not a transcription issue) | C1's `es_limits_hypothesis` depends on `netty_resumable`, which is unproved (documented items 14–15). Checked only by evaluation. `sorry`/`oops` grep over the Netty and C1 theories: none. |

## Items that could affect C1

* None found in the decode path: the three most risky areas — strict-check argument in READ_CHUNK_SIZE, decodeLast reset semantics, and
  CL/TE ordering — all match Java.
* C1 relies on `netty_resumable` (unproved): that remains the main assurance gap, independent of this fidelity review.
* `callDecode` stop-on-no-progress hides the Java `DecoderException`; no decode state outputs objects without consuming bytes except
  states already covered by `Netty_decode_done` with an empty buffer, so this is unreachable in C1 scope (argument only, not proved).

## Suggested fixes

1. Utilities ≈1253: cite `DefaultHeaders.java:327-335`.
2. Add to IMPLEMENTATION_NOTES_DECODER.md "Approximations": `userEventTriggered`/`reset()` (Expect: 100-continue) not modelled; READ_HEADER in
   `decodeLast` clears the buffer.
3. Add a note on ASCII-only case folding of header names (A–Z).
