# The opinionated profile (stage S2)

The profile is the exact set of request streams Elasticsearch/Netty is to accept. It is defined in
`Profile_Choices.thy` (`es_profile_leniency`, `es_profile_config`, `es_profile_selection`) and
`Expected_Outcome.thy` (`es_profile_request_ok`, `expected_outcome`). This file is the traceability table.
Java references: Netty 4.1.142.Final (`~/src/netty`, 173ddd58ba), `codec-http/.../http/`; `HOD` = `HttpObjectDecoder.java`.
ES: `modules/transport-netty4/.../Netty4HttpServerTransport.java` L394-398 builds the decoder with defaults
(`strictLineParsing = true`, `allowDuplicateContentLengths = false`, `useRfc9112TransferEncoding` default).
Length limits are OUT OF SCOPE: every `max_*` is `None`.

Rule: if the RFC permits what Netty does as shipped, the profile accepts it with Netty's reading. If Netty accepts what the RFC
forbids or what makes boundaries ambiguous, the profile rejects it and the Netty model must carry an assumed fix (AF).
"Profile" = accepted/rejected by the profile; AF ids refer to `conformance/ASSUMED_FIXES.md` (AF-25 to AF-29 are new, see below).

## 1. Feature table

| Feature | RFC rows | Netty/ES source | As shipped | Profile choice | AF |
|---|---|---|---|---|---|
| HTTP version | R9112-NK-02, R9110-6.2-06/07, R9112-6.1-14 | `HttpVersion.java` L124-135 (`text.toUpperCase(Locale.US)`), `valueOf` L60-64 (non-strict); ES `Netty4HttpRequest.java` L142-148 maps only 1.0/1.1 | any case, any digits accepted by the decoder | exactly `HTTP/1.0` and `HTTP/1.1` (conjunct `es_profile_request_ok`; others: malformed) | AF-06 (lowercase, other versions) |
| Leading empty lines | R9112-2.2-07 | HOD L1395-1416, `strictCRLFCheck == null ? SKIP_CONTROL_CHARS_BYTES : ByteProcessor.FIND_NON_CRLF` (L1402) | skips any run of CR/LF octets, any order | any number of leading CRLF pairs (`skip_leading_CRLF = True`), counted in `n` | AF-25 (leading bare LF / bare CR rejected) |
| Bare LF terminator | R9112-2.2-03 (MAY accept) | HOD L1346-1348 `if (strictCRLFCheck != null) { strictCRLFCheck.run(); }`; L168 `THROW_INVALID_LINE_SEPARATOR` | rejected | `bare_LF_terminator = False` | - |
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
| Host | R9112-3.2-06 | none (ES never checks) | missing/repeated/invalid accepted | row not selected | AF-04 (observation O-2) |
| Length limits | R9112-3-02/-03, R9110-5.4-02 | `maxInitialLineLength` 4096, `maxHeaderSize` 8192, `maxChunkSize` 8192; ES `http.max_initial_line_length`, `http.max_header_size` | enforced, verdict depends on segmentation | out of scope; all `max_*` `None` | AF-05, AF-18 |

## 2. Where the profile differs from Netty as shipped (profile wider or narrower)

Profile WIDER than Netty (harmless for the boundary theorem: Netty rejects, so it cannot mis-frame):
- request line with trailing whitespace/CR, leading HT/VT/FF, or 0x1C-0x1F separators (`lenient_request_line_ws` over-approximates);
- a Content-Length given through an obs-fold with leading/trailing space; chunk size larger than `int`.

Profile NARROWER than Netty (assumed fixes, section 3): AF-25 to AF-29 and the AF-3/6/7/8/9/19/22/24 items above.

## 3. Assumed fixes (new or relevant)

- AF-25 (NEW): Netty skips any run of CR/LF octets before the request line (`FIND_NON_CRLF`, HOD L1402), including a bare LF and a bare CR. The
  `skip_leading_CRLF` flag expresses only CRLF pairs; the profile takes the narrower reading. A stream starting with a bare LF or CR is outside the profile.
- AF-26 (NEW, anti-smuggling): RFC 9110 9.3.6: "A CONNECT request message does not have content." RFC 9112 6.3 frames a request by Content-Length / Transfer-Encoding for every method, so a peer that ignores them on CONNECT and one that honours them disagree on the boundary. The profile rejects CONNECT with Content-Length > 0 or any Transfer-Encoding (`es_profile_request_ok`).
- AF-27 (NEW): a request line that ends in SP or HT (any octet 0x00-0x20) before the CRLF, e.g. `GET / HTTP/1.1 ` CRLF CRLF. Netty's `splitInitialLine` (HOD L1121-1129) throws IllegalArgumentException when the last octet of the line satisfies `isControlOrWhitespaceAsciiChar` (table L1427-1446: ISO control or whitespace, i.e. 0x00-0x20). RFC 9112 2.3 / 3: request-line = method SP request-target SP HTTP-version, no trailing whitespace; lenient parsing of it is only a MAY. Profile: rejected (`es_profile_head_ok`).
- AF-28 (NEW): a control octet before the method (HT, VT, FF, ...). Netty `skipLineChars` (HOD L1398-1416) skips CR/LF, then fails with Invalid_line_separator when the next octet satisfies `Character.isISOControl` (0x00-0x1F, 0x7F-0x9F); a leading SP is not rejected there. RFC 9112 2.2: only empty lines (CRLF) may be ignored before the request line. Profile: rejected (`es_profile_head_ok`, `netty_iso_control`).
- AF-29 (NEW): a chunk-size above 2^31-1 (e.g. `80000000`). Netty `getChunkSize` (HOD L1073-1107) accumulates in a long and throws NumberFormatException above Integer.MAX_VALUE (incremental check, so leading zeros are fine). RFC 9112 7.1 only says recipients MUST anticipate large numerals; it permits limits. Profile: rejected (`chunk_sizes_bounded`, like the Content-Length < 2^63 conjunct).
- AF-24 (smuggling-relevant): Transfer-Encoding is split at commas ignoring quotes (HOD L897-931); the profile uses the quote-aware spec grammar.
- AF-07, AF-19, AF-22, AF-03, AF-06, AF-08, AF-09: see the table.

## 4. Observations (rows left out of `es_profile_selection`)

Each: Netty/ES does not enforce it, it cannot change a message boundary, and it is an RFC deviation the profile tolerates.

| Id | Row | Justification |
|---|---|---|
| O-1 | R9112-2.2-04 (bare CR) | CR in the request line is replaced (the RFC option); elsewhere still rejected by R9110-5.5-04 / Grammar |
| O-2 | R9112-3.2-06 (Host missing/repeated/invalid) | ES never checks Host (AF-04); Host does not delimit a message |
| O-3 | R9112-7.2-01 (parameters on a compression coding) | accepted as an unknown coding before `chunked`; framing is decided by `chunked` alone |
| O-4 | R9110-7.1-01 (`*`/authority form with wrong method) | Netty checks only target octets (`HttpUtil.java` L105-117) |
| O-5 | R9110-9.3.6-02 (CONNECT port) | target content not inspected |
| O-6 | R9110-4.2.1-02, R9110-4.2.2-02 (empty host in http/https URI) | target content not inspected |
| O-7 | R9110-4.2.4-02 (userinfo) | target content not inspected |

Also not selected (optional "may reject" rows Netty does not take): R9112-3.3-01, R9112-6.3-11, R9110-6.2-06 (covered by the version conjunct),
R9110-9.3.1-01, R9110-9.3.2-03, R9110-9.3.5-01, R9110-10.1.1-04a, R9112-7.1.1-02, R9112-C.1-01. Exact list: `es_profile_observations`, `es_profile_enforced_extra`.

## 5. Open questions for the owner

- Q1: `lenient_request_line_ws` makes the profile a superset of Netty on request-line whitespace (section 2). Acceptable, or add a precise flag to the spec?
- Q2: two profile-level conjuncts have no requirement row: `chunked` at most once (Netty 4.1.142 rejects it; R9112-6.1-02 is a sender MUST NOT) and Content-Length < 2^63. Add rows to the spec?
- Q3: O-4..O-7 constrain the target content; for absolute-form targets they could affect which resource is dispatched (not the boundary). Keep as observations?
- Q4: ES `Netty4HttpRequest.protocolVersion` (L141-148) handles only 1.0/1.1; behaviour for other versions was not re-read beyond the decoder. The profile rejects them anyway.
- Q5: HTTP_Spec lemmas `head_lines_append` and relatives are stated only for `skip_leading_CRLF = False`; `Expected_Outcome.thy` re-proves generalised versions locally (`head_lines_append_gen`, `normalise_append_gen`). Consider generalising in HTTP_Spec.
