# Netty_Model: differences from the archive and assumed fixes

Session `Netty_Model` (theories `Netty_Decoder_Utilities`, `Netty_Http_Object_Decoder`, `Netty_Examples`) transcribes Netty
4.1.142.Final `HttpRequestDecoder` / `HttpObjectDecoder` (commit 173ddd58ba) as Elasticsearch uses it
(`new HttpRequestDecoder(maxInitialLineLength, maxHeaderSize, maxChunkSize)`, all other settings default).

It was copied from the v1 archive (git tag `http-v1-archive`: `isabelle/http/Impl/Netty_Decoder_Utilities.thy` and `Netty_Http_Object_Decoder.thy`).
By default the model is the **as-shipped** decoder (`netty_no_assumed_fixes`). A record `netty_assumed_fixes`
holds the few named assumed fixes; each is a boolean field, off by default. `netty_all_assumed_fixes` turns all on.
Names are exported as `netty_fix_*` fields.

## 1. Changes from the archive

| What | Why |
|---|---|
| The `variant` record (many flags, `netty_fix_*` functions, `no_leniency`) replaced by `netty_assumed_fixes` (11 fields, see section 2). | One decoder: as shipped plus named fixes. |
| Removed the as-fixed alternatives that are not in the list below: AF-16 (501 for unsupported Transfer-Encoding), AF-04 (Host header check), AF-21 (request-line whitespace), v1 AF-20 (reject all leading CR/LF). | The profile does not need them (see section 3), or Netty already matches the profile. |
| `Http_version_not_supported_exception`, `Transfer_coding_not_implemented_exception` removed. | They only served AF-16 / the v1 AF-06. |
| AF-06 simplified: with the fix only exactly `HTTP/1.0` / `HTTP/1.1` are accepted, any other version is `Illegal_argument_exception` (v1 answered 505). | Matches the profile; the status code is not part of the decoder. |
| v1 AF-22 split: AF-19 (control octets in an obs-fold continuation line, headers and trailers) and AF-22 (obs-fold in trailers only). Obs-fold in headers is accepted as shipped. | Profile accepts obs-fold in headers (ES re-serialises); Netty replaces it by SP. |
| AF-25 (new, replaces v1 AF-20): only CR LF pairs are skipped before the request line. | v1 AF-20 rejected a leading CRLF, which RFC 9112 2.2 allows. |
| AF-26 (new): CONNECT with a body is rejected. | RFC 9110 9.3.6. |
| `C4` wording, v1 examples sections, v1 proof scaffolding (equivalence/refinement lemmas against the variant record, dead helper lemmas) removed. | Not about the transcription. Termination proofs and simple equations are kept. |
| Constants renamed from `*variant*` to `*assumed_fixes*` / `fixes`. | Naming. |
| New `Netty_Examples.thy` (Netty's own tests, segmentations, shipped vs fixed). | Evidence. |

### Corrections of transcription errors

None found in the code. One Java reference was wrong: `DefaultHeaders.java:327-335` is now `328-336`. All other Java quotes (95
checked mechanically against the source files) match.

Observations made while writing the examples that are *not* errors: HttpUtil.setKeepAlive writes the lowercase header name
`connection` (`HttpHeaderNames.CONNECTION`); `HttpMessageDecoderResult` sizes are not modelled; the Java `reset()`/`resetNow()`
entry points and `HttpObjectDecoder` response mode are not modelled (the code only decodes requests).

## 2. Assumed fixes: AF id -> Java line -> effect

All lines are in `codec-http/src/main/java/io/netty/handler/codec/http/` of the Netty commit above. "No Java" means the fix has no
Java counterpart (the Java omits the check).

| Field | AF | Java line(s) | Effect of the fix |
|---|---|---|---|
| `netty_fix_request_target` | AF-03 | `HttpRequestDecoder.java:218-221` (`createMessage`), `HttpUtil.java:105-117` (`isEncodingSafeStartLineToken` rejects only octets `<= ' '` and DEL) | The request-target must match RFC 9112 3.2 `request_target`; else `Illegal_argument_exception`. |
| `netty_fix_http_version` | AF-06 | `HttpRequestDecoder.java:221`, `HttpVersion.java:60-64` (`valueOf(text, true)`: any `<proto>/<d>.<d>`, case-insensitive) | Only exactly `HTTP/1.0`, `HTTP/1.1`. |
| `netty_fix_websocket_content_length` | AF-07 | `HttpObjectDecoder.java:847` (`HttpUtil.getWebSocketContentLength`) | A request with `Sec-WebSocket-Key1/2` and no Content-Length gets no 8-byte body. |
| `netty_fix_chunk_extension` | AF-08 | `HttpObjectDecoder.java:494`, `756-` (`checkChunkExtensions`) | Chunk extensions checked with RFC 9112 7.1.1 grammar (shipped: byte `>= 0x80` indexes a BitSet negatively -> `IndexOutOfBounds`, names not validated, `1;;` accepted). |
| `netty_fix_trailer_validation` | AF-09 | `HttpObjectDecoder.java:1035`, `1049` | Trailer lines for names Netty drops (Content-Length, Transfer-Encoding, Trailer) are still validated. |
| `netty_fix_cr_at_limit` | AF-18 (a)(c), netty/netty#19194 | `HttpObjectDecoder.java:1332` (`HeaderParser.parse`) | No `TooLong...Exception` when readable == max+1 and the extra byte is CR (the LF may follow in the next segment). (AF-18(b), `skipLineChars` cumulative, is NOT modelled as fixed.) |
| `netty_fix_obs_fold_control_octets` | AF-19 | `HttpObjectDecoder.java:795-800` (headers), `1027-1032` (trailers) | A continuation line that contains a control octet (< SP other than HTAB, or DEL), or that trims to empty (AF-19 (b)), is rejected (shipped: trimmed; a blank line still appends a SP, so `X: a` + a line of three SP has the value `a ` where the profile has `a`; examples in `Netty_Examples.thy`). |
| `netty_fix_trailer_obs_fold` | AF-22 | `HttpObjectDecoder.java:1027-1032` | Obs-fold in a trailer is rejected (shipped: joined). |
| `netty_fix_quoted_transfer_coding` | AF-24 | `HttpObjectDecoder.java:897-` (`isLastTransferEncodingChunked`, split at every comma) | Quote-aware split of Transfer-Encoding list (RFC 9110 5.6.1.2); `x;p="a,chunked` is then not chunked-last. |
| `netty_fix_leading_empty_lines` | AF-25 | `HttpObjectDecoder.java:376-404`, `1391` (`skipLineChars`, strict mode) | Only whole CR LF pairs before the request line; a lone first LF, or CR followed by non-LF, is rejected. |
| `netty_fix_connect_with_body` | AF-26 | none (checked after the headers, `HttpObjectDecoder.java:~855` `readHeaders` end) | CONNECT with Transfer-Encoding or Content-Length > 0 is `Illegal_argument_exception`. |
| `netty_fix_transfer_encoding_chunked_parameters` | AF-31 | `HttpObjectDecoder.java:897-931` (`isLastTransferEncodingChunked`), `HttpUtil.java:359-361` (`isTransferEncodingChunked`): whole trimmed members are compared with `chunked` | A Transfer-Encoding member whose coding name (up to SP, HTAB, `;`) is `chunked` ignoring case but that is not exactly `chunked` is `Illegal_argument_exception`. Shipped: `chunked;a=b, chunked` is one chunked coding and a complete request; the profile has two chunked codings (and R9112-7.1-04): malformed. |

Dropped from the archive without a replacement: AF-04 (Host check), AF-16, AF-20, AF-21 (see section 3).

## 3. As-shipped Netty vs the ES profile (`HTTP_Profile/PROFILE.md`)

Each "wider" item needs the named fix; the default stays as shipped. Examples for each are in `Netty_Examples.thy`.

### Netty accepts more than the profile (fix needed)

* Version: any case and digits, e.g. `http/1.1`, `HTTP/1.2`, `HTTP/2.0` (AF-06).
* Leading bare LF or CR before the request line (AF-25).
* Request-target octets: only `<= ' '` and DEL rejected, `foo`, `/a|b`, `/a"b` accepted (AF-03).
* Chunk extensions: `1;;` accepted, invalid names accepted, obs-text path is dead code (AF-08).
* Trailers: obs-fold joined (AF-22); forbidden trailers (Content-Length etc.) dropped unvalidated (AF-09).
* Control octets trimmed from obs-fold lines, and blank obs-fold lines appending a SP (AF-19).
* Quoted comma in Transfer-Encoding (AF-24).
* Legacy WebSocket body of 8 bytes without Content-Length (AF-07).
* CONNECT with a body (AF-26).
* `Transfer-Encoding: chunked;a=b, chunked` (a chunked member with parameters is not seen as chunked) (AF-31).
* Segmentation: a CR at exactly the line limit followed by LF in the next segment throws `TooLong...` but the same bytes in one
  segment are accepted (AF-18(a)(c), netty/netty#19194); `skipLineChars` is cumulative across segments (AF-18(b), open).

### Netty accepts less than the profile (harmless, no fix)

* Trailing whitespace or CR in the request line.
* Chunk size larger than `int` (`NumberFormatException`).
* Content-Length >= 2^63; a comma list of equal Content-Length values.
* `chunked` twice; `chunked;ext`.
* Bare LF line ends (strict line parsing is the default).
* Non-OWS whitespace after the colon (VT, CR, FF).

## 4. Examples (`Netty_Examples.thy`)

All pass (`eval` / `unfolding ... by eval` on small terms). They reproduce `HttpRequestDecoderTest` expectations by test name:
whole request at once (CRLF; LF and mixed with `strictLineParsing` off, failing under strict), byte-by-byte and all two-way cuts,
multi-line headers, empty values, header-value bracketing, order of headers, pipelined requests split in a header name,
invalid header names (0x1c-0x1f, 0x0c), whitespace before the colon, missing colon, multiple Content-Length variants, the
Transfer-Encoding framing tests, rfc9112 on/off, Content-Length with chunked (HTTP/1.0 and 1.1), trailers, chunk extensions and
chunk-size failures (non-hex, non-ASCII, overflow, whitespace), limits (initial line, header size, total header limit, WS/CRLF-only
prefixes), NUL / control bytes before the request line and in the request line, invalid versions, premature close, and
shipped-vs-fixed pairs for AF-03, 06, 07, 08, 09, 18, 19, 22, 24, 25, 26.
