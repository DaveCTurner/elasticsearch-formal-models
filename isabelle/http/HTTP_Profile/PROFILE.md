# The opinionated profile

The profile is the exact set of request streams Elasticsearch/Netty is to accept. It is defined in
`Profile_Choices.thy` (`es_profile_leniency`, `es_profile_config`, `es_profile_selection`) and
`Expected_Outcome.thy` (`es_profile_request_ok`, `expected_outcome`). This file is the traceability table.
Java references: Netty 4.1.142.Final (`~/src/netty`, 173ddd58ba), `codec-http/.../http/`; `HOD` = `HttpObjectDecoder.java`.
ES: `modules/transport-netty4/.../Netty4HttpServerTransport.java` L394-398 builds the decoder with defaults
(`strictLineParsing = true`, `allowDuplicateContentLengths = false`, `useRfc9112TransferEncoding` default).
Length limits are OUT OF SCOPE: every `max_*` is `None`.

Rule: if the RFC permits what Netty does as shipped, the profile accepts it with Netty's reading. If Netty accepts what the RFC
forbids or what makes boundaries ambiguous, the profile rejects it and the Netty model must carry an assumed fix (AF).
"Profile" = accepted/rejected by the profile; AF ids refer to `docs/ASSUMED_FIXES.md` (AF-25 to AF-29 are described in section 3).

## 1. Feature table

| Feature | RFC rows | Netty/ES source | As shipped | Profile choice | AF |
|---|---|---|---|---|---|
| HTTP version | R9112-NK-02, R9110-6.2-06/07, R9112-6.1-14 | `HttpVersion.java` L124-135 (`text.toUpperCase(Locale.US)`), `valueOf` L60-64 (non-strict); ES `Netty4HttpRequest.java` L142-148 maps only 1.0/1.1 | any case, any digits accepted by the decoder | exactly `HTTP/1.0` and `HTTP/1.1` (conjunct `es_profile_request_ok`; others: malformed) | AF-06 (lowercase, other versions) |
| Leading empty lines | R9112-2.2-07 | HOD L1395-1416, `strictCRLFCheck == null ? SKIP_CONTROL_CHARS_BYTES : ByteProcessor.FIND_NON_CRLF` (L1402) | skips any run of CR/LF octets, any order | any number of leading CRLF pairs (`skip_leading_CRLF = True`), counted in `n` | AF-25 (leading bare LF / bare CR rejected) |
| Bare LF terminator | R9112-2.2-02 (MAY accept; R9112-2.2-03 is the sender MUST NOT) | HOD L1346-1348 `if (strictCRLFCheck != null) { strictCRLFCheck.run(); }`; L168 `THROW_INVALID_LINE_SEPARATOR` | rejected | `bare_LF_terminator = False` | - |
| Bare CR | R9112-2.2-04 | request line: `SP_LENIENT_BYTES[128 + 0x0D] = true;` L1255-1265; header: value validator `b < 0x20 && b != 0x09 \|\| b == 0x7F`, `HttpHeaderValidationUtil.java` L133-135 | CR = whitespace in request line, rejected in headers | `bare_CR_to_SP = False`; request-line CR via `lenient_request_line_ws`; header CR rejected (R9110-5.5-04, Grammar) | - (row left out: O-1) |
| NUL in value | R9110-5.5-04 | `HttpHeaderValidationUtil.java` L133-135 | rejected | `NUL_to_SP = False` | - |
| Whitespace line after start-line | R9112-2.2-09 | HOD L796 `if (name != null && (firstChar == ' ' \|\| firstChar == '\t'))`; `splitHeader` L1181 takes the line as a name; name validator rejects | rejected | `ignore_ws_lines_after_start_line = False` | - |
| obs-fold | R9112-5.2-02 | HOD L798-800 `.trim()`, `value = valueStr + ' ' + trimmedLine` | replaced by one SP | `obs_fold_to_SP = True` (request headers) | AF-19 (control octets silently trimmed), AF-22 (fold in trailers) |
| Request-line whitespace | R9112-3-01 (MAY whitespace-delimited), R9112-2.2-04 | HOD `splitInitialLine` L1133-1165, `findNonSPLenient`/`findSPLenient`; trailing ws rejected L1121-1129 | runs of SP/HT/VT/FF/CR separate the 3 words | `lenient_request_line_ws = True` (superset of Netty, see 2) | AF-21 as accepted (v1 "strict policy" now off) |
| Request-target forms | R9112-3.2-01, R3986-2.1-01 | `HttpUtil.java` L105-117 (only `ch <= ' ' \|\| ch == 0x7F` rejected) | any octets above SP | must satisfy the spec grammar (Grammar row R9112-2.2-10 stays selected) | AF-03 |
| Method characters | R9110-9.1-01 | `HttpMethod.valueOf` -> `new HttpMethod(name)`, `validateToken` | any token | any `method` token; `known_methods = None` | AF-17 (405 vs 501, status only) |
| Field name chars | R9112-5.1-01 | `DefaultHttpHeadersFactory.java` L30-43, `validateToken` | token; trailing space rejected | spec `field_name` | - |
| Field value chars | R9110-5.5-04, R9110-5.5-01 | `HttpHeaderValidationUtil.java` L133-135 | CTL other than HT, and DEL, rejected; obs-text accepted | spec `field_value` | - |
| Content-Length list / repeats | R9112-6.3-05/-06 | `HttpUtil.java` L656-698 `multipleContentLengths = contentLengthFields.size() > 1 \|\| firstField.indexOf(COMMA) >= 0` then `throw` | rejected (also equal values) | `CL_list_of_equal_values = False`: a list or repeated field is Unframed | - |
| Content-Length sign/empty/non-digit | R9112-6.3-05 | `HttpUtil.java` `!Character.isDigit(firstField.charAt(0))` then throw | rejected | spec digits only | - |
| Content-Length >= 2^63 | none | `Long.parseLong(firstField)` | rejected | conjunct `es_profile_request_ok` (< 2^63) | open question Q2 |
| Legacy WebSocket body | R9112-NK-09, R9112-NK-08 | HOD (Hixie-76 8-byte body without Content-Length) | 8 octets read as a body | not in profile: body by spec framing only | AF-07 |
| Transfer-Encoding, HTTP/1.0 | R9112-6.1-14 | HOD L858-864 `message.protocolVersion() != HttpVersion.HTTP_1_1 && useRfc9112TransferEncoding` -> `TRANSFER_ENCODING_NOT_ALLOWED` | rejected | Unframed (same) | - |
| Transfer-Encoding with Content-Length | R9112-6.3-02 (OUGHT), R9112-6.1-12 (MAY) | HOD L989-995 `ContentLengthNotAllowedException(...)`, from L886 | rejected | rows added to the selection (`es_profile_enforced_extra`) | - |
| `chunked` not final / absent | R9112-6.3-04 | HOD L868-870 `"The final transfer coding must be chunked for HTTP requests"`; L897-931 `isLastTransferEncodingChunked` | rejected | row kept | - |
| `chunked` twice | R9112-6.1-02 (sender MUST NOT) | HOD L897-931 `"chunked transfer coding must not be applied more than once"` | rejected | conjunct `es_profile_request_ok` | open question Q2 |
| TE quoted parameters, comma split | R9112-6.1, R9110-5.6.1.1 | HOD L897-931 `value.indexOf(',', start)` ignores quotes | `x;p="a,chunked` accepted as chunked | spec parsing (quotes respected) | AF-24 |
| `chunked;ext=1` | R9112-7.1-04 | `HttpUtil.isTransferEncodingChunked` does not see it; L868 rejects | rejected | row kept | - |
| Unknown coding before `chunked` | R9112-6.1-09 | HOD L897-931 (last member only) | accepted, no 501 | `known_codings = None` | AF-16 (status only) |
| Chunk size | R9112-7.1-01/-02 | HOD L1073-1110 `getChunkSize`, `StringUtil.decodeHexNibble`; L495 | hex, must fit int | spec `chunk-size` (a size > int is Netty-stricter, see 2) | - |
| Chunk extensions | R9112-7.1.1-01/-02 | HOD L161, L489 `THROW_INVALID_CHUNK_EXTENSION` | own checker: rejects valid obs-text, accepts invalid names | spec `chunk-ext` | AF-08 |
| Chunk terminator | R9112-7.1-02 | HOD L528-537 | exactly CRLF | spec | - |
| Trailers | R9112-7.1.2-01 | HOD L1030-1032 (folding); `Content-Length`/`Transfer-Encoding`/`Trailer` trailers dropped | folded and forbidden trailers accepted | spec `trailer-section` (no fold, no forbidden fields) | AF-09, AF-22 |
| Host | R9112-3.2-06 | none (ES never checks) | missing/repeated/invalid accepted | row not selected | known deviation O-2 (section 4; AF-04) |
| Length limits | R9112-3-02/-03, R9110-5.4-02 | `maxInitialLineLength` 4096, `maxHeaderSize` 8192, `maxChunkSize` 8192; ES `http.max_initial_line_length`, `http.max_header_size` | enforced, verdict depends on segmentation | out of scope; all `max_*` `None` | AF-05, AF-18 |

## 2. Where the profile differs from Netty as shipped (profile wider or narrower)

Classification of AF-25..29 (and the other items): what the profile does relative to Netty as shipped.

| Id | Netty as shipped | Profile | Kind |
|---|---|---|---|
| AF-25 leading bare LF / CR | accepts (skips any CR/LF run) | rejects | **real Netty fix assumed** (Netty accepts what the profile rejects) |
| AF-26 CONNECT with body framing | accepts | rejects | **real Netty fix assumed** |
| AF-27 request line ending in SP/HT | rejects (HOD L1121-1129) | rejects | profile narrowing only: Netty already rejects, so the profile (spec + `lenient_request_line_ws`) is cut down to Netty; **no Netty fix** |
| AF-28 control octet before the method | rejects (HOD L1398-1416) | rejects | profile narrowing only; **no Netty fix** |
| AF-29 chunk size > 2^31-1 | rejects (NumberFormatException) | rejects | profile narrowing only; **no Netty fix** |
| AF-03/06/07/08/09/19/22/24/31 | accept (see table) | reject | real Netty fixes assumed |

The twelve Netty fixes of `contract_fixes` are AF-03, 06, 07, 08, 09, 18(a)(c), 19, 22, 24, 25, 26, 31; AF-27..29 are not among them.

Profile WIDER than Netty (Netty rejects, the profile accepts; harmless for the soundness theorem because Netty then does not emit the message, but it is the reason completeness
is open):
- D5: a header with an empty value followed by an obs-fold continuation (Netty rejects; completeness gap);
- a Content-Length given through an obs-fold with leading/trailing space;
- possible residue of `lenient_request_line_ws` for request-line separators not covered by AF-27/AF-28 (e.g. 0x1C-0x1F inside the line): not re-verified octet by octet.
The cases where the profile would otherwise be wider (trailing whitespace on the request line, leading HT/VT/FF, chunk size larger than int) are rejected by the profile (AF-27..29).

Profile NARROWER than Netty (Netty accepts, the profile rejects): the real fixes in the table above.

## 3. Assumed fixes and narrowings (details)

- AF-25: Netty skips any run of CR/LF octets before the request line (`FIND_NON_CRLF`, HOD L1402), including a bare LF and a bare CR. The
  `skip_leading_CRLF` flag expresses only CRLF pairs; the profile takes the narrower reading. A stream starting with a bare LF or CR is outside the profile.
- AF-26 (anti-smuggling): RFC 9110 9.3.6: "A CONNECT request message does not have content." RFC 9112 6.3 frames a request by Content-Length / Transfer-Encoding for every method, so a peer that ignores them on CONNECT and one that honours them disagree on the boundary. The profile rejects CONNECT with Content-Length > 0 or any Transfer-Encoding (`es_profile_request_ok`).
- AF-27: a request line that ends in SP or HT (any octet 0x00-0x20) before the CRLF, e.g. `GET / HTTP/1.1 ` CRLF CRLF. Netty's `splitInitialLine` (HOD L1121-1129) throws IllegalArgumentException when the last octet of the line satisfies `isControlOrWhitespaceAsciiChar` (table L1427-1446: ISO control or whitespace, i.e. 0x00-0x20). RFC 9112 2.3 / 3: request-line = method SP request-target SP HTTP-version, no trailing whitespace; lenient parsing of it is only a MAY. Profile: rejected (`es_profile_head_ok`).
- AF-28: a control octet before the method (HT, VT, FF, ...). Netty `skipLineChars` (HOD L1398-1416) skips CR/LF, then fails with Invalid_line_separator when the next octet satisfies `Character.isISOControl` (0x00-0x1F, 0x7F-0x9F); a leading SP is not rejected there. RFC 9112 2.2: only empty lines (CRLF) may be ignored before the request line. Profile: rejected (`es_profile_head_ok`, `netty_iso_control`).
- AF-29: a chunk-size above 2^31-1 (e.g. `80000000`). Netty `getChunkSize` (HOD L1073-1107) accumulates in a long and throws NumberFormatException above Integer.MAX_VALUE (incremental check, so leading zeros are fine). RFC 9112 7.1 only says recipients MUST anticipate large numerals; it permits limits. Profile: rejected (`chunk_sizes_bounded`, like the Content-Length < 2^63 conjunct).
- AF-24 (smuggling-relevant): Transfer-Encoding is split at commas ignoring quotes (HOD L897-931); the profile uses the quote-aware spec grammar.
- AF-07, AF-19, AF-22, AF-03, AF-06, AF-08, AF-09: see the table.

## 4. Observations and known deviations (rows left out of `es_profile_selection`)

**Known deviations from RFC 9110/9112 (the profile is NOT RFC-conformant here).** O-2, O-5 and O-6 are MUST-level rejections that the profile ACCEPTS, because ES does not enforce them:
a request with a missing, duplicate or invalid `Host` (R9112-3.2-06), a CONNECT target with an empty port (R9110-9.3.6-02), and an http/https absolute-form target with an empty host
(R9110-4.2.1-02, R9110-4.2.2-02). This is a deliberate SCOPE LIMIT: these rows do not affect message framing (the subject of the anti-smuggling theorems), but they do affect
resource routing (which host or resource a request is taken to address). They are not "harmless"; they are future profile-narrowing candidates (each would need an assumed ES/Netty fix
and a decoder or REST-layer check). O-1, O-3, O-4 and O-7 are milder (see the table).

| Id | Row | Level | Status |
|---|---|---|---|
| O-1 | R9112-2.2-04 (bare CR) | MUST (or replace with SP) | CR in the request line is replaced (the RFC option); elsewhere still rejected by R9110-5.5-04 / Grammar |
| O-2 | R9112-3.2-06 (Host missing/repeated/invalid) | MUST reject | **DEVIATION**: ES never checks Host (AF-04). Not framing; affects routing |
| O-3 | R9112-7.2-01 (parameters on a compression coding) | MUST | accepted as an unknown coding before `chunked`; framing is decided by `chunked` alone |
| O-4 | R9110-7.1-01 (`*`/authority form with wrong method) | MUST | Netty checks only target octets (`HttpUtil.java` L105-117); target content not inspected |
| O-5 | R9110-9.3.6-02 (CONNECT empty port) | MUST reject | **DEVIATION**: target content not inspected; affects routing |
| O-6 | R9110-4.2.1-02, R9110-4.2.2-02 (empty host in http/https URI) | MUST reject | **DEVIATION**: target content not inspected; affects routing |
| O-7 | R9110-4.2.4-02 (userinfo) | SHOULD-level | target content not inspected |

**Deliberate deviation, R9110-6.2-07:** a recipient SHOULD process an HTTP/1.x request with a higher minor version (e.g. HTTP/1.2) as HTTP/1.1. The profile REJECTS every version other than
exactly `HTTP/1.0` and `HTTP/1.1` (conjunct `es_profile_request_ok`; Netty with AF-06 as well). This row is therefore not enforced (see COVERAGE_MATRIX).

Also not selected (optional "may reject" rows Netty does not take): R9112-3.3-01, R9112-6.3-11, R9110-6.2-06 (covered by the version conjunct),
R9110-9.3.1-01, R9110-9.3.2-03, R9110-9.3.5-01, R9110-10.1.1-04a, R9112-7.1.1-02, R9112-C.1-01. Exact list: `es_profile_observations`, `es_profile_enforced_extra`.

## 5. Open questions

- Q1: `lenient_request_line_ws` alone would make the profile wider than Netty on request-line whitespace; AF-27/AF-28 cut it down to Netty's behaviour for trailing whitespace and leading control octets (section 2). Possible residue for other separators (0x1C-0x1F) is not re-verified; a precise flag in the spec would remove the question.
- Q2: two profile-level conjuncts have no requirement row: `chunked` at most once (Netty 4.1.142 rejects it; R9112-6.1-02 is a sender MUST NOT) and Content-Length < 2^63. Add rows to the spec?
- Q3: O-2, O-4..O-7 constrain Host and the target content and could affect which resource is dispatched (not the boundary). Section 4 lists O-2/O-5/O-6 as known deviations; whether to narrow the profile is open.
- Q4: ES `Netty4HttpRequest.protocolVersion` (L141-148) handles only 1.0/1.1; behaviour for other versions was not re-read beyond the decoder. The profile rejects them anyway.
- Q5: HTTP_Spec lemmas `head_lines_append` and relatives are stated only for `skip_leading_CRLF = False`; `Expected_Outcome.thy` re-proves generalised versions locally (`head_lines_append_gen`, `normalise_append_gen`). Consider generalising in HTTP_Spec.
