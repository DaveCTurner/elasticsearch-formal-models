# Assumed fixes and environment assumptions

Everything the proof assumes beyond the RFC-derived profile. Netty Java paths are under
`codec-http/src/main/java/io/netty/handler/codec/http/` (Netty 4.1.142.Final, commit 173ddd58ba); `HOD` = `HttpObjectDecoder.java`.
ES paths are under `~/src/elasticsearch-main/modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/` (`N4ST` = `Netty4HttpServerTransport.java`).
Sources: `Netty_Model/NETTY_DIFFS.md` (section 2), `HTTP_Profile/PROFILE.md` (section 3), `ES_Model/DESIGN.md`.

All twelve Netty fixes are bundled as `contract_fixes = netty_all_assumed_fixes` (`Netty_Contract/Assumptions.thy`); `decoder_sound_proved`, and so `dispatch_safe` and
`End_To_End`, use all of them. Without a fix the named octets are a counterexample to `decoder_sound` (the decoder emits a complete request that the profile calls malformed).
"Depends" lists the theorems that need the assumption.

Count: twelve Netty fixes (AF-03, 06, 07, 08, 09, 18(a)(c), 19, 22, 24, 25, 26, 31). AF-27, AF-28 and AF-29 are NOT Netty fixes: Netty already rejects those inputs and the profile was narrowed to agree (PROFILE.md section 2).
AF-18(b) is not modelled.

**ES-AF1 is an ACCEPTED, NAMED assumption** (user decision): ES is assumed fixed so that, when the decoder result of a chunk or trailer is failed, ES fails the in-flight request /
body stream and never completes it. It is not an open question. The as-shipped behaviour (`es_shipped_defect_example`) stays as evidence, and it is an upstream-report candidate.

## Table

| Id | Java | What ships | What we assume | Depends | Upstream report? |
|---|---|---|---|---|---|
| AF-03 `netty_fix_request_target` | `HttpRequestDecoder.java:218-221`, `HttpUtil.java:105-117` | Request target: only octets <= SP and DEL rejected; anything else (`"`, `<`, `\`, ...) accepted | Request-target must match RFC 9112 3.2 / RFC 3986 | `decoder_sound_proved`, `dispatch_safe` | Low: the REST layer re-parses the URI; worth a note |
| AF-06 `netty_fix_http_version` | `HttpRequestDecoder.java:221`, `HttpVersion.java:60-64` | Any `<proto>/<d>.<d>`, case-insensitive (`http/1.9`, `FOO/2.0`) | Exactly `HTTP/1.0` or `HTTP/1.1` | same | Maybe (RFC 9112 2.3 is case-sensitive) |
| AF-07 `netty_fix_websocket_content_length` | `HOD:847` | Legacy WebSocket headers without Content-Length: an 8-byte body is read | Removed | same | Yes, small: pure legacy |
| AF-08 `netty_fix_chunk_extension` | `HOD:494`, `HOD:756-` | Chunk-ext checker: octet >= 0x80 gives IndexOutOfBounds, names unvalidated, `1;;` accepted | RFC 9112 7.1.1 grammar | same; the model transcribes the fix (draft `HttpChunkLineValidatingByteProcessor`, netty-work `9724188616`) and proves it equal to the grammar | Yes (crash on 0x80+) |
| AF-09 `netty_fix_trailer_validation` | `HOD:1035`, `HOD:1049` | Content-Length / Transfer-Encoding / Trailer trailer fields dropped without validation | Validated like any trailer field | same | Low |
| AF-18(a)(c) `netty_fix_cr_at_limit` | `HOD:1332` | CR at the line-length limit with the LF in the next segment: error; in one segment: accepted (netty/netty#19194) | Verdict independent of segmentation | `decoder_sound_proved` | Already reported (#19194) |
| AF-18(b) | `HOD` `skipLineChars` | Skipped octets counted cumulatively against the limit | NOT modelled (limits out of scope; premise `within_limits`) | none | n/a |
| AF-19 `netty_fix_obs_fold_control_octets` | `HOD:795-800`, `HOD:1027-1032` | Control octets trimmed in obs-fold lines; a blank continuation appends SP (`X: a` + blank continuation gives `a ` vs `a`) | Both rejected | same | Yes: confirm octets (CONFIRMATION_TESTS T-19) |
| AF-22 `netty_fix_trailer_obs_fold` | `HOD:1027-1032` | obs-fold accepted in the trailer section | Rejected | same | Low |
| AF-24 `netty_fix_quoted_transfer_coding` | `HOD:897-` | Transfer-Encoding split at every comma, quotes ignored: `x;p="a,chunked` has `chunked` last | Quote-aware list parsing | same; peers: `boundary_unambiguous` | Yes: smuggling-relevant (T-24) |
| AF-25 `netty_fix_leading_empty_lines` | `HOD:376-404`, `HOD:1391`, `HOD:1402` | Any run of CR / LF skipped before the request line | Only whole CRLF pairs | same | Low |
| AF-26 `netty_fix_connect_with_body` | no Java check (near `HOD:855`) | CONNECT with Transfer-Encoding or Content-Length > 0 accepted | Rejected (RFC 9110 9.3.6); also a profile conjunct | same | Low |
| AF-31 `netty_fix_transfer_encoding_chunked_parameters` (resolves D6) | `HOD:897-931`, `HttpUtil.java:359-361` | `Transfer-Encoding: chunked;a=b, chunked` is a complete chunked request (the first member is not recognised as chunked, so the last wins) | A member named `chunked` that is not exactly `chunked` is malformed | `decoder_sound_proved` | **Yes, notable**: a soundness counterexample found by the proof (T-31) |
| AF-27 profile narrowing | `HOD:1121-1129` (D1) | Request line ending in SP / HT accepted | Profile: rejected | `expected_outcome` | No (profile choice) |
| AF-28 profile narrowing | `HOD` `skipLineChars:1398-1416` (D2) | Control octet before the method skipped | Profile: rejected | `expected_outcome` | No |
| AF-29 profile narrowing | `HOD:1073-1107` `getChunkSize` (D3) | Chunk size > 2^31-1: NumberFormatException, decoder failure | Profile: malformed | `expected_outcome` | No |
| (profile) | `HOD` | Content-Length >= 2^63, `chunked` twice | Profile: malformed (Expected_Outcome conjuncts) | `expected_outcome` | No |
| **ES-AF1** `es_fix_failed_last` (ACCEPTED) | `Netty4HttpRequestBodyStream.java:74-95` (`isLast` L82), decoder `invalidChunk` `HOD:~766` | A failed chunk or trailer becomes an empty `DefaultLastHttpContent` with a failure result; the body stream never checks the decoder result, so the REST layer sees a COMPLETE body. `POST / HTTP/1.1 CRLF Transfer-Encoding: chunked CRLF CRLF ZZ CRLF` gives an empty complete body; `... 3 CRLF abc CRLF ZZ CRLF` gives complete `abc` | ES fails the in-flight request / body stream (never completes it) when the decoder result is failed | `dispatch_safe` conjunct (3) and the complete-body conjunct; `es_shipped_defect_example` is the evidence that shipped ES violates them | **Yes, notable** (T-ES1): truncated or garbage chunked bodies processed as complete |
| P0 | `N4ST:430` (HttpContentDecompressor) | Decompressor in the pipeline when enabled | No Content-Encoding on requests / compression off; otherwise `Es_altered` | `dispatch_safe` (`Es_altered` implies an active decoder) | No |
| T2 | `AbstractHttpServerTransport.java:483-542` | The REST layer may answer, and the channel be reused / closed, before the body is fully read | Environment assumption, not modelled; no status, close or response is in any theorem | all of C1' concerns request delivery only | No |
| Q3 (gap, not an assumption) | `N4ST:401-496` | The head of an in-progress or failed-body message is dispatched at the head | Head soundness is stated for complete messages only | `dispatch_safe` head conjunct | Documented gap |
| Q4/Q5 (modelled) | `Netty4HttpContentSizeHandler:99-148`, `Netty4EmptyChunkHandler:24-47`, `Netty4HttpPipeliningHandler:123-153` | Expect removed / 417 / 413 drop whole requests; empty chunks dropped | Modelled; dispatches are a subsequence, heads are edited | `dispatch_safe` | No |

## Ids not in the table

AF-01 and AF-02 are observations (AF-02 is ES-AF1). AF-04 (Host) is the known deviation O-2 (PROFILE.md section 4): the profile leaves Host unchecked. AF-05 (414), AF-10 .. AF-17 (ES status, closing and response behaviour) are out of scope: status, closing and responses are not modelled. AF-20 (leading CR/LF) is a profile choice (via AF-25). AF-21 and AF-23 (eager header validation) are not assumed.

## Known contract divergences (not assumptions, not fixes)

* D4: malformed is reported late; safety only (`contract_malformed_reported` conjectured under CRLF CRLF padding, unproved).
* D5: an empty-valued header followed by an obs-fold continuation: profile accepts, Netty rejects. Completeness gap only; not fixed; soundness unaffected.
* `segmentation_resumable` (A7) is unproved but unused by soundness.

## Known deviations of the profile from the RFC (not fixes)

O-2 (Host missing/duplicate/invalid, R9112-3.2-06), O-5 (CONNECT empty port, R9110-9.3.6-02), O-6 (empty host in http/https URI, R9110-4.2.1-02 / 4.2.2-02): MUST-level rejections that the profile accepts. Not framing,
but they affect routing. Also R9110-6.2-07 (HTTP/1.2+ SHOULD be processed as 1.1): the profile rejects. See PROFILE.md section 4.
