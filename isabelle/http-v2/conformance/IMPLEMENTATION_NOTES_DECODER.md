# Implementation notes: Netty `HttpRequestDecoder` as configured by Elasticsearch

Read-only recon (plan steps A1, A2). Pinned versions: Netty `4.1.142.Final`, Elasticsearch `3087140d6f7a`.
Unless a path is given, `File.java:N` means `~/src/netty/codec-http/src/main/java/io/netty/handler/codec/http/File.java`
(`HttpObjectDecoder.java` is abbreviated **HOD**, `HttpUtil.java` **HU**). ES paths are relative to `~/src/elasticsearch-main`.
Everything below was read from source, nothing was executed. Items marked SUSPECTED are hypotheses for later testing, not conclusions.

---

## A1. Decoder configuration

### How ES builds the decoder

`modules/transport-netty4/.../http/netty4/Netty4HttpServerTransport.java:381-400`:

```java
decoder = new HttpRequestDecoder(handlingSettings.maxInitialLineLength(), handlingSettings.maxHeaderSize(), handlingSettings.maxChunkSize());
...
decoder.setCumulator(ByteToMessageDecoder.COMPOSITE_CUMULATOR);
ch.pipeline().addLast("decoder", decoder);
```

When `httpValidator != null` (L382-393) an anonymous subclass overrides only `createMessage` to call
`HttpHeadersAuthenticatorUtils.wrapAsMessageWithAuthenticationContext(super.createMessage(initialLine))`
(`modules/transport-netty4/.../internal/HttpHeadersAuthenticatorUtils.java:66-78`). That re-creates a `DefaultHttpRequest` with the same
version/method/uri and the same headers object wrapped; the 4-arg `(version, method, uri, HttpHeaders)` constructor runs
`validateRequestLine=true` again (`DefaultHttpRequest.java:78-99`), which is idempotent here. No decoding behaviour changes.
`COMPOSITE_CUMULATOR` (`codec/.../ByteToMessageDecoder.java:123`) only changes how partial reads are buffered; it has no effect on parse semantics.

The 3-arg constructor: `HttpRequestDecoder.java:146-152` → `new HttpDecoderConfig().setMaxInitialLineLength(a).setMaxHeaderSize(b).setMaxChunkSize(c)`;
every other option keeps the `HttpDecoderConfig` field default (`HttpDecoderConfig.java:28-38`), which come from `HttpObjectDecoder` constants (HOD:146-159).
The config is consumed in the `HttpObjectDecoder(HttpDecoderConfig)` constructor (HOD:344-359).

### Effective value of every option

| Option | Effective value for ES | Source |
|---|---|---|
| `maxInitialLineLength` | ES setting `http.max_initial_line_length`, **default 4 KB = 4096** (`Math.toIntExact(...getBytes())`) | `server/.../http/HttpTransportSettings.java:165-169`; `server/.../http/HttpHandlingSettings.java:43`. Netty default would be 4096 (HOD:147) – same. |
| `maxHeaderSize` | ES setting `http.max_header_size`, **default 16 KB = 16384** | `HttpTransportSettings.java:149-153`; `HttpHandlingSettings.java:42`. Netty default 8192 (HOD:148) is **overridden**. |
| `maxChunkSize` | ES setting `http.max_chunk_size`, **default 8 KB = 8192** | `HttpTransportSettings.java:144-148`; `HttpHandlingSettings.java:41`. Same as Netty default (HOD:151). Not a rejection limit, only a slice size (see A2). |
| `chunkedSupported` | `true` (`DEFAULT_CHUNKED_SUPPORTED`) | HOD:149, `HttpDecoderConfig.java:29`; used at HOD:408 |
| `allowPartialChunks` | `true` | HOD:150, `HttpDecoderConfig.java:30`; used at HOD:510 (emit partial chunk data as it arrives) |
| `validateHeaders` | effectively `true`: `headersFactory`/`trailersFactory` are the validating defaults; the `protected final boolean validateHeaders` field is computed by `isValidating(headersFactory)` = `true` (HOD:355, 361-367) | HOD:152; `HttpDecoderConfig.java:31-32` |
| `headersFactory` | `DefaultHttpHeadersFactory.headersFactory()` = `DEFAULT` (name validator `DEFAULT_NAME_VALIDATOR`, value validator `DEFAULT_VALUE_VALIDATOR`, `combiningHeaders=false`) | `DefaultHttpHeadersFactory.java:73-74, 108-110`; `HttpDecoderConfig.java:31` |
| `trailersFactory` | `DefaultHttpHeadersFactory.trailersFactory()` = `DEFAULT_TRAILER` (name validator additionally rejects `content-length`, `transfer-encoding`, `trailer`; same value validator) | `DefaultHttpHeadersFactory.java:54-65, 75-76, 118-120`; `HttpDecoderConfig.java:32` |
| `allowDuplicateContentLengths` | `false` | HOD:154, `HttpDecoderConfig.java:33`; used HOD:835-836 |
| `initialBufferSize` | `128` (size of the scratch `Unpooled.buffer`; it grows, no semantic effect) | HOD:153, 347 |
| `strictLineParsing` | `true` unless sysprop `io.netty.handler.codec.http.defaultStrictLineParsing` is set false. ES does not set it (grep of ES `distribution/src/config`, `distribution/src/main`, `build-tools-internal/src`, `build-conventions` found no reference; the whole-tree grep was not completed, so SUSPECTED-default) | HOD:155-156, `HttpDecoderConfig.java:37`; HOD:348 `defaultStrictCRLFCheck = THROW_INVALID_LINE_SEPARATOR` |
| `useRfc9112TransferEncoding` | `true` unless sysprop `io.netty.handler.codec.http.rfc9112TransferEncoding` is false; same "ES does not set it" caveat | HOD:157-159 (`PROP_RFC9112_TRANSFER_ENCODING`), `HttpDecoderConfig.java:38`; used HOD:860, 991 |
| `isSingleDecode`, `cumulator` | single-decode false; cumulator = `COMPOSITE_CUMULATOR` | ES L400 |

Header validators (all values for the default factories):

- **Name validator** `DEFAULT_NAME_VALIDATOR` (`DefaultHttpHeadersFactory.java:30-43`): rejects `null`/empty name (`"empty headers are not allowed"`), then
  `HttpHeaderValidationUtil.validateToken(name)` (→ `HttpUtil.validateToken`, HU:714-753) which accepts only RFC tchar: `0-9 a-z A-Z ! # $ % & ' * + - . ^ _ \` | ~`
  (bit masks `TOKEN_CHARS_HIGH/LOW`, HU:833-844). Any byte `>= 0x80`, any control char, SP, HT, `:` `(` `)` etc. ⇒ `IllegalArgumentException`.
- **Value validator** `DEFAULT_VALUE_VALIDATOR` (`DefaultHttpHeadersFactory.java:44-53`) → `HttpHeaderValidationUtil.validateValidHeaderValue` (`HttpHeaderValidationUtil.java:104-163`):
  empty value OK; first char must be `>= 0x21` and `!= 0x7F` (so no leading SP/HT/ctl); remaining chars must not be `< 0x20` other than HT, and not `0x7F`. Bytes `0x80-0xFF` (obs-text) accepted.
  Decoder values are `String` (Latin-1, `langAsciiString` HOD:1163-1175) so the `CharSequence` variant (L141-163) applies.
- Validation fires inside `DefaultHeaders.addObject` (`codec/.../DefaultHeaders.java:329-330`, `validateName` L1013) when the decoder calls `headers.add(name, value)` (HOD:803, 817, 1035, 1049). Violations throw `IllegalArgumentException`.

System properties that can alter behaviour at 4.1.142: only the two above (`...defaultStrictLineParsing`, `...rfc9112TransferEncoding`); both default `true`. No ES-side override was found.

---

## A2. Decoder walk-through

All lines are `HttpObjectDecoder.java` unless noted. `ByteToMessageDecoder.callDecode` (`codec/.../ByteToMessageDecoder.java:464-516`) calls `decode` repeatedly while bytes remain and progress is made.

### Message-level shape of results

- Success: `HttpRequest` (`DefaultHttpRequest` with `HttpMessageDecoderResult`, L825-826), then `HttpContent`… , then `LastHttpContent` (or `LastHttpContent.EMPTY_LAST_CONTENT`).
- Failure: **never an exception out of `decode`** for the parse errors below; instead an object with `DecoderResult.failure(cause)`:
  - `invalidMessage(message, buffer, e)` (L739-754): sets `currentState = BAD_MESSAGE`, `message = null`, `trailer = null`, **discards all readable bytes** (`in.skipBytes(in.readableBytes())`), and returns `current` (the partly built request, if any) else `createInvalidMessage()` = `DefaultFullHttpRequest(HTTP_1_0, GET, "/bad-request")` (`HttpRequestDecoder.java:377-381`), with `setDecoderResult(failure(cause))`.
    - From `READ_INITIAL` (L389-392): `message == null` ⇒ the synthetic `GET /bad-request HTTP/1.0` full request with failure.
    - From `READ_HEADER` (L441-444): `message` is the real request line (method/uri/version already parsed) with headers parsed so far, with failure.
  - `invalidChunk(buffer, e)` (L766-778): same state change and discard; returns `DefaultLastHttpContent(EMPTY_BUFFER)` with failure. Used from `READ_CHUNK_SIZE`, `READ_CHUNK_DELIMITER`, `READ_CHUNK_FOOTER`.
- Exceptions thrown by `decode` outside the `try` blocks would surface as `DecoderException` via `callDecode` (L512-515). The only such code paths are the content states, which do not throw by themselves (assertions aside).

### State enum and resting states

`enum State` (L224-237): `SKIP_INITIAL_LINE_CHARS, SKIP_CONTROL_CHARS, READ_INITIAL, READ_HEADER, READ_VARIABLE_LENGTH_CONTENT, READ_FIXED_LENGTH_CONTENT, READ_CHUNK_SIZE, READ_CHUNKED_CONTENT, READ_CHUNK_DELIMITER, READ_CHUNK_FOOTER, BAD_MESSAGE, UPGRADED`. Initial: `SKIP_INITIAL_LINE_CHARS` (L239).
`SKIP_CONTROL_CHARS` is **not a resting state in this version**: `readHeaders` returns it as a sentinel for "no body" (L855), `decode` sets it (L398) and immediately calls `resetNow()` (L405) which sets `SKIP_INITIAL_LINE_CHARS` (L736). Its leading-skip role is now done by `SKIP_INITIAL_LINE_CHARS`.
`resetNow()` (L719-737): clears message/name/value/content length/chunked/contentConsumed/line+header parser sizes/trailer; goes to `SKIP_INITIAL_LINE_CHARS` (or `UPGRADED` if `isSwitchingToNonHttp1Protocol`, which is only ever set for responses, L849-852 ⇒ unreachable for the server decoder). `reset()` (L715-717) is only a lazy flag checked at the top of `decode` (L371-373).

### Line parsers (shared by READ_INITIAL, READ_HEADER, READ_CHUNK_SIZE, READ_CHUNK_FOOTER)

`HeaderParser.parse(buffer, strictCRLFCheck)` (L1319-1366), `LineParser extends HeaderParser` (L1377-1426).

- Looks for the first **LF** (`buffer.indexOf(readerIndex, toIndexExclusive, LF)`, L1330) within at most `maxLength - size + 2` bytes (`maxBodySize + 2L`, L1326-1328).
- No LF found: if `readableBytes > maxBodySize` ⇒ throws `TooLongHttpHeaderException("HTTP header is larger than N bytes.")` (L1331-1338, 1372-1374); for `LineParser` the exception is `TooLongHttpLineException("An HTTP line is larger than N bytes.")` (L1423-1425). Else returns `null` (need more bytes; nothing consumed).
  Both extend `TooLongFrameException`. Note the check is "readable bytes exceed the remaining budget", so a line of exactly `max` content bytes plus CRLF is fine, `max+1` content bytes without an LF in the first `max+2` bytes throws; a line `max` bytes + CR with LF not yet arrived is also rejected once `readable > max` (SUSPECTED off-by-one-ish conservativeness, not a conformance issue).
- LF found: if the byte before it is CR (and the LF is not at `readerIndex`, `indexOfLf > readerIndex`, L1342) the CR is dropped (CRLF pair). **Otherwise (bare LF, including an empty line consisting of a lone LF)** with `strictCRLFCheck != null` (default) ⇒ `strictCRLFCheck.run()` throws:
  - start-line / headers / trailers: `THROW_INVALID_LINE_SEPARATOR` ⇒ `InvalidLineSeparatorException` (L168-173; extends `DecoderException`);
  - `READ_CHUNK_SIZE`: `THROW_INVALID_CHUNK_EXTENSION` ⇒ `InvalidChunkExtensionException` (L161-166; extends `CorruptedFrameException`).
  - With `strictLineParsing=false` a bare LF would be accepted (not ES's configuration).
- A **bare CR inside a line** (CR not immediately before the LF) is **kept** in the line content; it is then caught later (header-name/value validators, request-line checks) rather than by the parser. A line ending `\r\r\n` keeps one CR as content.
- Size accounting: `newSize = bytes before the CR/LF`; empty line (`newSize==0`) returns the empty buffer without changing `size` (L1352-1356); else `size += newSize` and `size > maxLength` ⇒ throws (L1357-1361). The CRLF is **not** counted.
  `LineParser.parse` calls `reset()` first (L1386) so the start-line / chunk-size line budget is **per line**: `maxInitialLineLength`. `HeaderParser.size` is **cumulative across all header lines and also all trailer lines** of one message (it is only reset by `resetNow()`, L727); budget `maxHeaderSize`.
- `LineParser` additionally, while `currentState == SKIP_INITIAL_LINE_CHARS`, runs `skipLineChars` (L1398-1420) — see next section.
- Returns the shared scratch `seq` (copy of the line bytes without terminator).

### SKIP_INITIAL_LINE_CHARS (L376-392 falls through to READ_INITIAL)

- `decode` case L376-378 shares code with `READ_INITIAL`: `lineParser.parse(buffer, defaultStrictCRLFCheck)` (L379).
- `LineParser.parse` L1384-1396: empty buffer ⇒ `null`. If state is `SKIP_INITIAL_LINE_CHARS`, `skipLineChars(...)` runs first:
  - `maxToSkip = min(maxLength, readableBytes)` (L1400); `forEachByte` with `ByteProcessor.FIND_NON_CRLF` (strict mode, L1402; `value == CR || value == LF`, `common/.../ByteProcessor.java:116-121`) — i.e. it skips **any run of CR and LF bytes in any mix, including bare CR, bare LF, LFLF…** (lenient mode would use `SKIP_CONTROL_CHARS_BYTES`, all ISO control+whitespace, L1437-1442; not ES).
  - Everything skipped is consumed. If the whole examined window was CR/LF (`firstNonLineIndex == -1`): `skipBytes(maxToSkip)`; if `readableBytes > maxLength` ⇒ `TooLongHttpLineException` (L1403-1408); else return `true` (= "need more", `parse` returns `null`, state unchanged). So **at most `maxInitialLineLength` (4096) leading CR/LF bytes** are tolerated, then `TooLongHttpLineException`.
  - Else, in strict mode, the first non-CR/LF byte `b = getByte & 0xFF`: `Character.isISOControl(b)` (0x00-0x1F, 0x7F-0x9F; so also 0x80-0x9F) ⇒ `strictCRLFCheck.run()` ⇒ `InvalidLineSeparatorException` (L1410-1415). Note **SP (0x20) and bytes ≥ 0xA0 are not ISO control** and pass; HT is control ⇒ rejected.
  - Then `readerIndex = firstNonLineIndex`, `currentState = READ_INITIAL`, continue with normal parsing (L1417-1419).
- Failure ⇒ `invalidMessage(null→synthetic GET /bad-request, ...)` ⇒ `BAD_MESSAGE`.

### READ_INITIAL (L378-392)

Consumes one line (up to and including its CRLF). Checks, in order, all inside `try`; any `Exception` ⇒ `invalidMessage(message=null, buffer, e)` (L389-392) ⇒ state `BAD_MESSAGE`, remaining bytes dropped:

1. Line-length / bare-LF checks of `LineParser` (above): `TooLongHttpLineException`, `InvalidLineSeparatorException`.
2. `splitInitialLine(line)` (L1111-1146):
   - **Last byte** of the line: `isControlOrWhitespaceAsciiChar` (table `ISO_CONTROL_OR_WHITESPACE`, L1428-1435, which is `Character.isISOControl(b) || Character.isWhitespace(b)` for bytes −128..126; **0x7F is missed because the loop uses `b < Byte.MAX_VALUE`**, and bytes ≥ 0x80 are negative ⇒ false) and request decoding ⇒ `IllegalArgumentException("Illegal character in request line: 0x..")` (L1120-1131). So a request line cannot end in SP, HT, CR (bare CR before CRLF), any C0 control; it can end in DEL or a high byte (those fail later).
   - Words: `aStart=findNonSPLenient(start)`, `aEnd=findSPLenient(aStart)`, `bStart=findNonSPLenient(aEnd)`, `bEnd=findSPLenient(bStart)`, `cStart=findNonSPLenient(bEnd)`, `cEnd=findEndOfString(...)` (L1133-1140). 
   - `isSPLenient` (table L1255-1265, 1273-1276): **SP, HT (0x09), VT (0x0B), FF (0x0C), CR (0x0D)** all count as word separators, any number of them in a row, and also at the start of the line (so leading SP before the method is skipped; leading HT/VT/FF/CR are blocked earlier by the skip-chars strict check or are separators if they appear after SP).
   - `findNonSPLenient` (L1230-1244): after the separators, if it meets a byte with `Character.isWhitespace` true that is not one of the five (i.e. 0x1C-0x1F; LATIN_WHITESPACE L1256-1270) ⇒ `IllegalArgumentException("Invalid separator")`. Such bytes **inside** a word are not examined here.
   - Result is always 3 strings (assert L384): method, target, version. Missing parts become `""`. The **third word extends to the end of the line**, so `GET / HTTP/1.1 x` gives version `"HTTP/1.1 x"`. A target is any run of non-separator bytes (no syntax check here). Words are Latin-1 decoded (`new String(bytes, 0, start, len)`, L1163-1175).
   - `HttpRequestDecoder` overrides only add fast paths for `GET`, `POST`, `HTTP/1.0`, `HTTP/1.1` (`HttpRequestDecoder.java:343-375`); same semantic result.
3. `createMessage(initialLine)` (`HttpRequestDecoder.java:217-223`):
   ```java
   new DefaultHttpRequest(HttpVersion.valueOf(initialLine[2], true), HttpMethod.valueOf(initialLine[0]), initialLine[1], headersFactory);
   ```
   - **Method** `HttpMethod.valueOf(String)` (`HttpMethod.java:99-122`): exact (case-sensitive) match against GET POST PUT CONNECT OPTIONS HEAD PATCH DELETE TRACE QUERY, else `new HttpMethod(name)` (L142-154) ⇒ non-empty and `HttpHeaderValidationUtil.validateToken(name) == -1`, i.e. **any RFC tchar string is accepted as a method** (arbitrary custom/unknown methods allowed, `get` accepted as a distinct method); empty ⇒ `IllegalArgumentException("name cannot be empty")`; non-token char ⇒ `IllegalArgumentException("Illegal character in HTTP Method: 0x..")`.
   - **Version** `HttpVersion.valueOf(text, strict=true)` (`HttpVersion.java:64-92, 126-165`): identity fast path for the two interned constants; empty ⇒ `IllegalArgumentException("text is empty (possibly HTTP/0.9)")`; `HTTP_1_1_STRING.equals`/`HTTP_1_0_STRING.equals` ⇒ constants; otherwise `new HttpVersion(text, true, true)`: `text.toUpperCase(Locale.US)` (**so lowercase `http/1.1` is accepted**), then strict: length must be exactly 8, `startsWith("HTTP/")`, `charAt(6)=='.'`, major = `toDecimal(charAt(5))`, minor = `toDecimal(charAt(7))` where `toDecimal` accepts only `'0'..'9'` (L189-195). So **any single-digit `HTTP/d.d` is accepted** (`HTTP/0.9`, `HTTP/1.2`, `HTTP/2.0`, `HTTP/9.9`). Everything else ⇒ `IllegalArgumentException("invalid version format")`/"Invalid version number". The non-constant instances get `keepAliveDefault = true` (L126, L162-164) even for `http/1.0`/`HTTP/0.9`.
   - **Request target**: `DefaultHttpRequest` ctor → `HttpUtil.validateRequestLineTokens(method, uri)` (`DefaultHttpRequest.java:90-99`; HU:78-91) ⇒ `isEncodingSafeStartLineToken(uri)` (HU:105-117) rejects any char `<= 0x20` or `0x7F` ⇒ `IllegalArgumentException("The URI contain illegal characters")`. (Method check at HU:81-86 only runs for `HttpMethod` subclasses.) **No other URI syntax validation**: bytes ≥ 0x80, `"`, `<`, `>`, `\`, `{`, `}`, `^`, `` ` ``, `|`, `#`, `[` `]` etc. are all accepted, as are empty targets and any of the four request-target forms.
4. `currentState = READ_HEADER`; fall through (L387-388).

### READ_HEADER (L393-444 → `readHeaders` L780-895)

`readHeaders` returns `null` (need more bytes; partial `name`/`value` and `headerParser.size` are retained in fields) or the next `State`.

Line loop (L786-813): `headerParser.parse(buffer, defaultStrictCRLFCheck)` repeatedly until an empty line.
- Empty line (`lineLength == 0`, i.e. exactly `CRLF`; a lone LF throws `InvalidLineSeparatorException`) ends the header section.
- **Continuation (obs-fold)**: if `name != null` (a previous header line exists) and the first byte is SP or HT (L795-800): `value = value + ' ' + langAsciiString(line).trim()` — the folded line is `String.trim()`med (strips all chars `<= 0x20` at both ends) and appended after a single SP. So obs-fold is **accepted and replaced by SP** (not rejected). Edge: if the previous value was empty, the new value starts with SP and is later rejected by the value validator (first char `< 0x21`); if the fold line is all whitespace the value gets a trailing SP.
- Otherwise: the previous header, if any, is committed (`headers.add(name, value)`, L802-804 — **this is where the name/value validators run**), then `splitHeader(...)`.
- At end (L816-818) the last header is committed, `name`/`value` reset.
- A leading-whitespace line as the **first** header line (name == null) is not a fold: it goes to `splitHeader`; the name then contains the whitespace and fails the name validator (whitespace between start-line and first header ⇒ rejected, 400-equivalent).

`splitHeader` (L1177-1224):
- Scans for the first `:` (for requests it does **not** stop at whitespace, L1182-1201, so `Name : v` yields name `"Name "` which the token validator rejects ⇒ **whitespace before colon rejected**; for responses OWS would be skipped). No colon in the line ⇒ `IllegalArgumentException("No colon found")` (L1204-1207).
- `name = splitHeaderName(bytes)` (`HttpRequestDecoder.java:225-252` interns Host/Accept/Connection/Content-Type/Content-Length only when **byte-exact capitalisation**; otherwise `new AsciiString(sb,start,len,true)`). Empty name (line starting with `:`) is created here and rejected at commit by the name validator (`"empty headers are not allowed"`).
- Value: `valueStart = findNonWhitespace(line, colonEnd, end)` (L1282-1294): skips SP/HT; any other `Character.isWhitespace` byte (VT, FF, CR, 0x1C-0x1F) before the value ⇒ `IllegalArgumentException("Invalid separator, only a single space or horizontal tab allowed…")`. If nothing remains ⇒ value `""`. Else `valueEnd = findEndOfString` trims **trailing SP/HT only** (L1296-1303); trailing other controls stay and fail the value validator. Value bytes are not otherwise inspected until commit (CR, NUL, other C0, DEL ⇒ rejected by `DEFAULT_VALUE_VALIDATOR`; obs-text accepted).

After the section ends (L824-895), in order:
1. `message.setDecoderResult(new HttpMessageDecoderResult(lineParser.size, headerParser.size))` (L825-826).
2. **Content-Length** (L828-848): `contentLengthFields = headers.getAll("content-length")`; if non-empty → `HttpUtil.normalizeAndGetContentLength(fields, isHttp10OrEarlier, allowDuplicate=false)` (HU:636-699):
   - more than one field line, **or** the first value contains a comma (even `"42, 42"`) ⇒ `IllegalArgumentException("Multiple Content-Length values found")` (since `allowDuplicateContentLengths=false`; the "all identical" branch at HU:661-677 is dead for ES);
   - empty value, or first char not `Character.isDigit` ⇒ `IllegalArgumentException("Content-Length value is not a number")` — **signs `+`/`-` are rejected**, internal/trailing whitespace is rejected by `Long.parseLong`; leading zeros accepted;
   - `Long.parseLong` failure (non-digits, overflow beyond 2^63−1) ⇒ `IllegalArgumentException("Content-Length value is not a number")`;
   - value is normalised back into the header if it differs textually (L837-843; e.g. `007` → `7`, whitespace trimmed).
   This runs **before** Transfer-Encoding is examined, so an invalid/duplicated CL is rejected even when TE is present.
   No CL ⇒ `contentLength = getWebSocketContentLength(message)` (L845-848): for a `GET` carrying both `Sec-WebSocket-Key1` and `Sec-WebSocket-Key2` the length is **8** (HU:262-271), otherwise `-1`.
3. `isContentAlwaysEmpty(message)` (L853): for requests `HttpRequestDecoder.java:388-397` returns false for `DefaultHttpRequest` (and `HttpObjectDecoder.isContentAlwaysEmpty` L669-695 only handles responses), so never taken for ES requests.
4. **Transfer-Encoding** (L857-890):
   - `hasTransferEncoding = headers.contains("transfer-encoding")` (any field line, even empty).
   - If present **and** `message.protocolVersion() != HttpVersion.HTTP_1_1` (**reference inequality**, so any non-interned version object such as lowercase `http/1.1`, `HTTP/1.0`, `HTTP/1.2`, `HTTP/2.0`) **and** `useRfc9112TransferEncoding` (true) ⇒ throws the static `TransferEncodingNotAllowedException("The Transfer-Encoding header is only allowed in HTTP/1.1 or newer")` (L174-177, 863) — despite the message text, newer versions are rejected too.
   - `isTransferEncodingChunked = HttpUtil.isTransferEncodingChunked(message)` = `headers.containsValue("transfer-encoding", "chunked", ignoreCase=true)` (HU:359-361; `HttpHeaders.containsValue` splits each field value on commas, trims, case-insensitive compare).
   - Request with TE present but not chunked (including empty TE value, `chunked;x=y`, `gzip`) ⇒ `IllegalArgumentException("The final transfer coding must be chunked for HTTP requests")` (L868-870).
   - If chunked: `chunked = true`; `isLastTransferEncodingChunked(headers.getAll("transfer-encoding"))` (L897-931): walks all field lines and comma elements (trims SP/HT, skips empty elements), tracks whether the **last non-empty element** equals `chunked` (case-insensitive, exact); a second `chunked` element ⇒ `IllegalArgumentException("chunked transfer coding must not be applied more than once")`; last element not chunked ⇒ `IllegalArgumentException("chunked must be the last encoding present in the Transfer-Encoding header")` (L880-883). **Other codings (e.g. `gzip, chunked`, unknown names) are not rejected by the decoder.**
   - If `protocolVersion() == HTTP_1_1` (identity) and there is any Content-Length field ⇒ `handleTransferEncodingChunkedWithContentLength` (L884-888, 989-1000) ⇒ with `useRfc9112TransferEncoding=true` throws `ContentLengthNotAllowedException("Content-Length are not allowed in HTTP/1.1 messages that contains a Transfer-Encoding header.")`. (The `else` branch that strips CL and sets keep-alive false is not ES's configuration.)
   - Return `READ_CHUNK_SIZE`.
5. No TE: `contentLength >= 0` ⇒ `READ_FIXED_LENGTH_CONTENT`; else `READ_VARIABLE_LENGTH_CONTENT` (L891-894).

Back in `decode` (L398-440): all exceptions ⇒ `invalidMessage(message, buffer, e)` (the real, partly built request with failure; L441-444), `BAD_MESSAGE`.
- `READ_CHUNK_SIZE`: if `!chunkedSupported` throws (not ES); else `addCurrentMessage(out)` (emit `HttpRequest`) and return (L407-413).
- default (L414-439): `contentLength == 0 || contentLength == -1 && isDecodingRequest()` ⇒ emit request + `LastHttpContent.EMPTY_LAST_CONTENT`, `resetNow()` (**requests with neither CL nor TE have an empty body**, so `READ_VARIABLE_LENGTH_CONTENT` is unreachable for requests); else emit request, set `chunkSize = contentLength` for fixed length, return so the next iteration decodes content.
- (`SKIP_CONTROL_CHARS` branch L400-406: unreachable for requests.)

### READ_FIXED_LENGTH_CONTENT (L454-483)

Consumes `min(readable, maxChunkSize, remaining chunkSize)` bytes per call as `readRetainedSlice` (zero-copy) and emits `DefaultHttpContent`; no bytes ⇒ return. `contentConsumed = true`. When `chunkSize` reaches 0: emits `DefaultLastHttpContent(content, trailersFactory)` and `resetNow()` ⇒ `SKIP_INITIAL_LINE_CHARS`. No validation, no exceptions. `maxChunkSize` is a slice size only, never a rejection limit. Body length is bounded only by `Long` (CL up to 2^63−1 accepted).

### READ_VARIABLE_LENGTH_CONTENT (L445-453)

Emits up to `maxChunkSize` readable bytes as `DefaultHttpContent`; never terminates by itself. Unreachable for requests (see above). `decodeLast` (L586-592) would add `EMPTY_LAST_CONTENT` if `!chunked && !in.isReadable()`.

### READ_CHUNK_SIZE (L488-506)

- `lineParser.parse(buffer, THROW_INVALID_CHUNK_EXTENSION)` (L489): one line, same line-length budget as the start-line (`maxInitialLineLength`; `TooLongHttpLineException`), bare LF ⇒ `InvalidChunkExtensionException`. Because `currentState != SKIP_INITIAL_LINE_CHARS` no leading CR/LF skipping happens: an empty line ⇒ `getChunkSize` on length 0 ⇒ `NumberFormatException("Empty chunk size")`.
- `contentConsumed = true` (L493).
- `checkChunkExtensions(line)` (L756-764): only if the line contains `;` (`bytesBefore((byte)';')`), runs `HttpChunkLineValidatingByteProcessor` over the **whole line** and `finish()`:
  - state machine (`HttpChunkLineValidatingByteProcessor.java:96-153`): `Size` accepts `0-9a-fA-F`, SP, HT and moves to ext-name on `;`; `ChunkExtName` accepts `0x21-0x7E` minus `( ) , / : < = > ? @ [ \ ] { }` plus SP/HT (note `;` and `"` are **allowed** in a name, SP/HT inside a name too; empty name allowed), `=` ⇒ value-start; `ChunkExtValStart`: SP/HT, `"` (quoted) or token chars; token value: `0x21-0x7E` minus delimiters and `;`; `;` ⇒ next ext; quoted-string with `\` escapes and `qdtext` incl. `0x80-0xFF`, then SP/HT and `;`. Any other byte ⇒ `NumberFormatException("Invalid chunk size")` in `Size`, else `InvalidChunkExtensionException("Invalid chunk extension")` (L141-152). `finish()` rejects a line that ends inside a quoted value, escape, or right after `=` (L165-171).
  - **SUSPECTED bug**: `process(byte)` calls `Match.get(value)` (a `BitSet`) with a **negative `byte`** for any byte ≥ 0x80 ⇒ `IndexOutOfBoundsException` rather than the intended acceptance of `range(0x80,0xFF)` in quoted strings (L119, L124). It is still a failure (caught by `catch (Exception)`), so bytes ≥ 0x80 in a chunk-extension line are effectively always rejected.
- `getChunkSize(line.array(), …)` (L1073-1109): hex digits only (`StringUtil.decodeHexNibble`), **no sign, no `0x`**, leading zeros fine; at the first non-hex byte: skip SP/HT (BWS) then it **must** be `;` (and not at position 0) — else `NumberFormatException` (`"Invalid character in chunk size"`, `"Invalid chunk size; expected extensions"` for trailing whitespace with no `;`, `"Empty chunk size"`). Overflow: value `> Integer.MAX_VALUE` ⇒ `NumberFormatException("Chunk size overflow")` (L1104-1106). Everything after the first `;` is ignored by this function (extensions are only syntax-checked above, never interpreted; no cap on extension length except the line limit).
- Any exception ⇒ `invalidChunk(buffer, e)` ⇒ `BAD_MESSAGE` (L503-506).
- `chunkSize == 0` ⇒ `READ_CHUNK_FOOTER`, return (L497-500); else `READ_CHUNKED_CONTENT`, fall through.

### READ_CHUNKED_CONTENT (L507-527)

`toRead = min(chunkSize, maxChunkSize)`; with `allowPartialChunks=true` emits whatever is readable up to that (`min(toRead, readable)`), `0` ⇒ return; emits `DefaultHttpContent(readRetainedSlice)`; `chunkSize -= toRead`; if chunk not finished, return; else `READ_CHUNK_DELIMITER` (fall through). No exceptions.

### READ_CHUNK_DELIMITER (L528-540)

Needs **2** readable bytes (else returns, waiting). Requires exactly `CR LF` at the reader index (L531-532) then skips 2 and returns to `READ_CHUNK_SIZE`; anything else (bare LF, other bytes) ⇒ `invalidChunk(buffer, new InvalidChunkTerminationException())` ⇒ `BAD_MESSAGE`. No tolerance of bare LF or extra whitespace here (independent of `strictLineParsing`). Note: after a **zero-size** chunk the CRLF is not parsed here but by the footer parser.

### READ_CHUNK_FOOTER (L541-552, `readTrailingHeaders` L1006-1058)

Parses the trailer section with the same `HeaderParser` (same `maxHeaderSize` budget, **cumulative with the request's header lines**; strict CRLF ⇒ `InvalidLineSeparatorException`; `TooLongHttpHeaderException`). Empty first line (`CRLF`) ⇒ emit `EMPTY_LAST_CONTENT`, `resetNow()`. Otherwise builds a `DefaultLastHttpContent(EMPTY_BUFFER, trailersFactory)` and parses fields exactly like headers (including **obs-fold continuation**, `splitHeader`, whitespace/colon rules). Differences: a field whose name is `Content-Length`, `Transfer-Encoding` or `Trailer` (`isPermittedTrailingHeader`, L1063-1067) is **silently dropped without any validation of its name or value**; all other trailers are added through `trailersFactory` (name/value validators; failure ⇒ `IllegalArgumentException`). Any exception ⇒ `invalidChunk` ⇒ `BAD_MESSAGE`. On success emits the trailer `LastHttpContent` and `resetNow()` ⇒ next request. The terminating CRLF is thus consumed by the footer parser.

### BAD_MESSAGE (L553-557)

After any failure above: **every subsequent byte is discarded** (`buffer.skipBytes(readableBytes)`) and no further objects are produced, until the channel goes away. The decoder does **not** close the channel or write a response itself; it only emits the failed object (whose `decoderResult().isFailure()` is true, cause = the exception) downstream, once. Whether/when ES responds and closes is for the ES-handler notes. `decodeLast` does nothing in this state (L624).
Because `invalidMessage` discards `in` (L746), bytes after the bad line, including any pipelined requests in the same read, are never examined.

### UPGRADED (L558-568)

Forwards remaining bytes as raw `ByteBuf` and stays. Reachable only if `isSwitchingToNonHttp1Protocol` (L849-852), which is only computed for `HttpResponse`; **unreachable in the ES request decoder**.

### Other state effects

- `userEventTriggered(HttpExpectationFailedEvent)` (L633-660): in `READ_FIXED_LENGTH_CONTENT`/`READ_CHUNK_SIZE`, resets to `SKIP_INITIAL_LINE_CHARS` (via the lazy `reset()` flag) only if no body byte has been consumed or buffered; in `READ_VARIABLE_LENGTH_CONTENT` always resets; otherwise keeps decoding (the body is discarded by the aggregator). Whether ES's pipeline fires that event is not examined here.
- `contentConsumed` (L201) is set only in the fixed-length and chunk-size states.

### channelInactive / decodeLast with a truncated message

`ByteToMessageDecoder.channelInactive` (`codec/.../ByteToMessageDecoder.java:391-440`) → `callDecode` on remaining cumulation, then `decodeLast`. `HttpObjectDecoder.decodeLast` (L574-631) calls `super.decodeLast` (decodes leftover bytes if any), applies a pending reset, then by state:

| State at close | Result |
|---|---|
| `SKIP_INITIAL_LINE_CHARS`, `READ_INITIAL`, `BAD_MESSAGE`, `UPGRADED`, `SKIP_CONTROL_CHARS` | nothing emitted (L621-627). A **half-received request line is silently dropped**. |
| `READ_HEADER` | emits `invalidMessage(message, EMPTY_BUFFER, PrematureChannelClosureException("Connection closed before received headers"))`, i.e. the partly built request with a failure, then `resetNow()` (L593-599). |
| `READ_FIXED_LENGTH_CONTENT`, `READ_CHUNK_SIZE`, `READ_CHUNKED_CONTENT`, `READ_CHUNK_DELIMITER`, `READ_CHUNK_FOOTER` | for requests `prematureClosure = true` (L607-609), so **no `LastHttpContent` is emitted** and the decoder resets (L600-620). Downstream sees a `HttpRequest` + partial `HttpContent`s and then only `channelInactive`. |
| `READ_VARIABLE_LENGTH_CONTENT` | would emit `EMPTY_LAST_CONTENT` (L586-592); unreachable for requests. |

---

## Observations vs RFC 9112 (all SUSPECTED; for later testing)

Row ids refer to `isabelle/http/REQUIREMENTS.md`. "Stricter"/"more lenient" are relative to what the RFC requires or permits a server to accept.

**Line terminators and leading junk**
1. SUSPECTED stricter: bare LF is rejected in start-line, header lines, trailers (`InvalidLineSeparatorException`, HOD:1346-1348, 168-173) and chunk-size lines (`InvalidChunkExtensionException`, HOD:489, 161-166); chunk-data terminator needs exact CRLF (HOD:529-537). RFC allows but does not require acceptance of bare LF: R9112-2.2-02.
2. SUSPECTED more lenient: any mix of CR/LF bytes (including bare CR, LF-only lines) before the request line is skipped, up to `maxInitialLineLength` bytes (HOD:1398-1409). RFC only says a server SHOULD ignore **at least one** empty line (CRLF) before the request-line: R9112-2.2-07. Bare CR outside CRLF should make the element invalid or be replaced by SP: R9112-2.2-04 (here it is silently skipped in this position).
3. SUSPECTED more lenient: leading SP before the method is tolerated (HOD:1133, 1230-1244); not an RFC-sanctioned leniency (R9112-3-01 covers only separators between request-line elements).
4. SUSPECTED stricter: a first byte after the skipped CR/LF that is an ISO control char (incl. HT and 0x80-0x9F bytes) is rejected (HOD:1410-1415). Not an RFC requirement; harmless.
5. Bare CR inside a start-line/field line is not rejected by the parser (HOD:1342-1350). SUSPECTED: in the start-line it acts as a word separator (HOD:1255-1265, 1273-1276), i.e. lenient for R9112-2.2-03/04 and R9112-3-01; in field lines it is caught later by the value/name validators (rejected, consistent with R9110-5.5-04).

**Request line**
6. SUSPECTED more lenient: element separators may be any run of SP, HT, VT, FF or CR (HOD:1255-1265), and extra separators between elements are accepted; R9112-3-01 permits only "one or more SP". Separator bytes 0x1C-0x1F at a separator position ⇒ rejected (HOD:1237-1240).
7. SUSPECTED more lenient: method may be any token and is case-sensitive; unknown methods pass the decoder (`HttpMethod.java:142-154`). OK per R9112-NK-04; the 501 for unknown/too-long is an ES-layer matter (R9112-3-02).
8. SUSPECTED more lenient: request-target is only checked for `<= 0x20` and `0x7F` (HU:105-117); no URI grammar (RFC 3986), no form distinction (origin/absolute/authority/asterisk), bytes ≥ 0x80, `"`, `<`, `>`, `\`, `^`, `` ` ``, `{`, `|`, `}` and `#` accepted. Cf. R9112-3.2-01 (invalid request-line SHOULD be 400), R9112-NK-05, R9112-3.2.2-06. Over-long target ⇒ `TooLongHttpLineException` at 4096 bytes for the whole line (R9112-3-03, expects 414 via ES layer).
9. SUSPECTED more lenient: HTTP-version is case-insensitive (`toUpperCase`, `HttpVersion.java:135`) whereas HTTP-name is case-sensitive (R9112-NK-02); any single-digit major/minor accepted (`HTTP/0.9`, `1.2`, `2.0`, `9.9`) (`HttpVersion.java:137-147`); non-constant versions get `keepAliveDefault=true` (L126, 162-164; used by `HttpUtil.isKeepAlive`, HU:125-130) so `http/1.0` or `HTTP/0.9` would be treated as keep-alive by default. R9112-2.3-*, R9112-NK-02, R9112-C.1-01 (HTTP/0.9 itself is not parsed as a simple-request: an empty version is rejected).
10. SUSPECTED quirk: `message.protocolVersion() != HttpVersion.HTTP_1_1` is a reference comparison (HOD:859, 884); lowercase `http/1.1` is a distinct object, so a lowercase-version request with Transfer-Encoding is rejected (HOD:858-864) and with CL+TE would not hit the HTTP/1.1 CL+TE branch (moot, TE already rejected). Versions >1.1 with TE are rejected too (R9112-6.1-14 only covers 1.0).

**Header fields**
11. Same as RFC (rejected): whitespace between field name and colon (name keeps the whitespace ⇒ token validator; HOD:1182-1201, `DefaultHttpHeadersFactory.java:30-43`) — R9112-5.1-01. Whitespace between start-line and first field rejected via invalid name — R9112-2.2-09 (one of the two allowed outcomes).
12. SUSPECTED lenient-by-choice: obs-fold accepted and replaced with one SP (HOD:795-800) — the "replace" alternative of R9112-5.2-02 (also applies to trailers, HOD:1027-1032). Quirks: replacement uses `String.trim()` (all chars ≤ 0x20 trimmed), an empty first line followed by a fold yields a value starting with SP which then fails validation.
13. SUSPECTED stricter: leading value whitespace other than SP/HT (VT, FF, CR, 0x1C-0x1F) ⇒ `"Invalid separator"` (HOD:1282-1294); any CTL/DEL/NUL in a value ⇒ rejected (`HttpHeaderValidationUtil.java:141-163`). R9110-5.5-04 requires CR/LF/NUL handling; R9110-5.5-05 lets recipients retain other CTLs (MAY), so Netty is stricter there.
14. Field names: token only, empty rejected, ≥0x80 rejected (HU:833-844) — consistent with R9110-5.1 / R9112-NK-06.
15. SUSPECTED gap (decoder level): no Host checks at all (missing, duplicate, malformed); R9112-3.2-06 and R9110-7.4-01 must be enforced above Netty (ES handler notes).
16. Header section limit: counts line content bytes without CRLF, cumulative over headers **and trailers**, default 16 KB (HOD:1357-1361; `HttpTransportSettings.java:149-153`); exceeding ⇒ `TooLongHttpHeaderException` ⇒ BAD_MESSAGE. R9110-5.4-02 (431 etc.) depends on ES's reaction.

**Message framing**
17. Content-Length: SUSPECTED stricter than RFC's MAY for identical duplicates / `42, 42` lists: rejected (HU:657-682 with `allowDuplicateContentLengths=false`). R9112-6.3 item for invalid CL → NK-10, R9112-6.3-05/06 (400 + close is an ES-layer matter). Leading `+`/`-` rejected, leading zeros accepted, overflow beyond `Long.MAX_VALUE` rejected, up to 2^63−1 accepted (HU:686-698).
18. Transfer-Encoding: CL+TE in HTTP/1.1 ⇒ rejected (`ContentLengthNotAllowedException`, HOD:884-888, 989-993) — one of the two options in R9112-6.1-12; the connection-closing R9112-6.1-13 is not done by the decoder. TE with HTTP/1.0 (and any non-1.1 version) rejected — R9112-6.1-14. TE present without a final `chunked` ⇒ rejected as a generic `IllegalArgumentException` (HOD:868-870) — R9112-6.3-04 (400 expected; unknown codings R9112-6.1-09 would want 501, decoder does not distinguish) ; `chunked` not last or repeated ⇒ rejected (HOD:880-883, 918-920) — R9112-6.1-02/6.3-04.
19. SUSPECTED more lenient: `gzip, chunked` and any other unknown/misspelt coding **before** the final `chunked` passes the decoder (HOD:897-931); R9112-6.1-09 expects a 501 for coding it does not understand. ES later installs a `HttpContentDecompressor` in the pipeline (`Netty4HttpServerTransport.java:430`), not examined here. Also `chunked;q=1` is not treated as chunked ⇒ rejected.
20. SUSPECTED deviation: a `GET` with `Sec-WebSocket-Key1` and `Sec-WebSocket-Key2` and no Content-Length is given an **8-byte body** (HOD:845-848, HU:262-271; legacy Hixie-76). RFC 9112 §6.3 item 7 (NK-08/NK-09): request without CL/TE has body length 0; this would allow request-smuggling-style desynchronisation if a front proxy disagrees. Needs test.
21. Requests without CL/TE ⇒ empty body, no read-until-close (HOD:421); matches NK-09.
22. maxChunkSize (8192) is not a limit: larger bodies/chunks are delivered in slices (HOD:467-470, 509); request size limits must come from ES's aggregator/handlers (R9112-7.1.1-02 on chunk-extension length is bounded only by `maxInitialLineLength`).

**Chunked coding**
23. Chunk size: hex only, size `> Integer.MAX_VALUE` rejected (HOD:1104-1106) — consistent with R9112-7.1-03; chunk size ≥ `maxChunkSize` is split not rejected. BWS before `;` accepted, trailing whitespace without `;` rejected (HOD:1086-1096). Empty chunk-size line rejected.
24. Chunk extensions: syntax-checked leniently — SUSPECTED more lenient than the `chunk-ext` grammar: empty ext name (`5;`), SP/HT and `;` inside names accepted (`HttpChunkLineValidatingByteProcessor.java:100-105`); unknown extensions ignored (R9112-7.1.1-01 satisfied). Bytes ≥ 0x80 ⇒ `IndexOutOfBoundsException` (see walk-through; rejects, but by accident). R9112-7.1-04 (parameters on chunked SHOULD be an error) not implemented.
25. Trailers: forbidden names (`Content-Length`, `Transfer-Encoding`, `Trailer`) are silently dropped and **never validated** (HOD:1034, 1048, 1063-1067); other trailer fields are validated and failures abort the connection state; trailer bytes share the header budget. R9110-6.5.1-02, R9112-7.1.2-01 (discarding trailers is allowed).

**Failure and close behaviour**
26. After a decoder failure the decoder swallows all further input (BAD_MESSAGE, HOD:553-557) and never closes the channel itself, so R9112-6.3-06 / R9112-6.1-13 (close after the 400) are entirely ES-layer questions (plan §4 open question).
27. Truncated message at EOF: half-received request line silently dropped; truncated headers ⇒ failed request object (`PrematureChannelClosureException`); truncated body ⇒ **no** `LastHttpContent` (HOD:585-620). R9112-8-01 (MAY discard/handle incomplete request) and R9112-6.3-09 depend on ES.
28. Pipelining: after each complete request `resetNow()` returns the decoder to start-state so any following bytes are parsed as the next request (HOD:424, 477-478, 547); the RFC-mandated "MUST NOT preface with extra CRLF" (R9112-2.2-05, sender-only) is therefore tolerated (see item 2) also **between** pipelined requests.

## Approximations in the model

Where the Isabelle transcription (`Impl/Netty_Decoder_Utilities.thy`, step C1, and `Impl/Netty_Http_Object_Decoder.thy`, step C2) deliberately differs from the Java of Netty 4.1.142.Final:

1. Exception messages are shortened; only the exception kind (a constructor of `netty_exception`) is modelled.
2. `Character.isWhitespace` is restricted to code points <= 255 (the input is octets), and `toUpperCase` is ASCII-only.
3. The non-strict `HttpVersion` constructor branch is not transcribed (the request decoder always uses strict version checking).
4. The `validateRequestLineTokens` branch for `HttpMethod` subclasses is skipped.
5. `containsValue` is modelled through the comma-separated pieces of the field values.
6. The sizes of `HttpMessageDecoderResult` are omitted.
7. `contentConsumed`, `reset()`/`resetRequested` and the `UPGRADED` state are omitted; `isContentAlwaysEmpty` is constantly false for requests.
8. The `DecoderException` of `callDecode` ("decode() did not read anything but decoded a message") is treated as "stop decoding".
9. Header validation is always on (as in Netty's default and in ES).
10. ByteBuf slices are modelled as copies; `LastHttpContent.EMPTY_LAST_CONTENT` and an empty `DefaultLastHttpContent` are the same object.
11. Loops (header lines, trailer lines, `callDecode`) are fuel-based `primrec`s with fuel `length buffer + 1`; every iteration that continues consumes at least one byte, so the fuel is never exhausted (argued in the theory text, not proved).
12. AF-05 (414 versus 400) is only an exception-kind distinction (`Too_long_http_line_exception`), not a decoder switch.
13. AF-04 reads "HTTP/1.1" as major 1 with minor >= 1; it needs exactly one `Host` whose value matches the `Host` grammar of RFC 9110.
14. The model's segmentation independence (C4) holds only up to coalescing adjacent content objects: partial chunks are emitted as soon as they arrive.
15. Segmentation independence (C4, `Impl/Netty_Segmentation_Independence.thy`) additionally needs a length precondition, `netty_limits_ok` (the whole input is shorter than both the maximum initial line length and the maximum header size). Without it the verdict depends on the segmentation, a genuine behaviour of Netty 4.1.142.Final (both shown by executable counterexamples): (a) a line of exactly the limit followed by CR LF is accepted when CR LF arrive together but rejected with `TooLongFrameException` when a read ends between CR and LF (`HeaderParser.parse` sees `limit + 1` readable bytes without LF); (b) more leading CR/LF than the line limit is rejected when it arrives in one read and skipped when it arrives byte by byte (`skipControlChars`). The theorem is proved from an explicit resumability hypothesis (`netty_resumable`); the per-state resumption lemmas for the actual `netty_decode` are argued in the theory text and checked by evaluation over all two-way splits and the byte-by-byte split of representative inputs, but not proved.
16. `userEventTriggered`/`reset()`, `resetRequested`, `contentConsumed` and the `UPGRADED` state (HttpObjectDecoder.java:636-660, 719-735) are not modelled (see 7); ES never upgrades the pipeline, so they are inert for requests.
17. `decodeLast` in READ_HEADER clears the buffer where the model keeps the (empty) remainder, versus `Unpooled.EMPTY_BUFFER` (HttpObjectDecoder.java:592): no observable difference for the emitted objects.
18. Header names are compared with ASCII-only A-Z folding (`netty_to_lower_byte`); the link between the signed-byte names of the decoder and the octet names of the specification (`Elasticsearch_Http_Framing_Agreement`) is an explicit hypothesis, not proved, and bytes 128-255 are not verified against `AsciiString`.
19. `netty_resumable` for the real decoder is proved for the head phases only (Head_Phases); the framing and body phases are not covered, so the all-segmentation statements for framing defects are open.
20. AF-24: Netty splits Transfer-Encoding at every comma without regard to quoted strings; the variant flag `netty_fix_quoted_transfer_coding` switches to a quote-aware split identical to the spec's `split_commas_aux` (no over-rejection).
