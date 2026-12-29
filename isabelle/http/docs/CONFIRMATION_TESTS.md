# Confirmation tests

Tests to run against real Netty and Elasticsearch to confirm that each assumed fix in [ASSUMED_FIXES.md](ASSUMED_FIXES.md) is needed (the shipped behaviour is as described) and that the Java reading behind the models is right.
Pinned: Netty `4.1.142.Final` (`173ddd58ba`), Elasticsearch `3087140d6f7a`. Models: `Netty_Model` (decoder), `ES_Model` (handlers); see [JAVA_MAP.md](JAVA_MAP.md).
"CRLF" is the two octets CR LF; "SP" is 0x20.

## Tests

The "As shipped" column is the expected result of the real software and of the model with the named fix switched off.

| Test | Input octets | As shipped | Confirms |
|---|---|---|---|
| T-ES1 | `POST / HTTP/1.1 CRLF Transfer-Encoding: chunked CRLF CRLF ZZ CRLF`; also `... 3 CRLF abc CRLF ZZ CRLF` | REST layer sees a complete empty body; a complete `abc` (EmptyChunk removes the Transfer-Encoding header) | ES-AF1; upstream-report candidate |
| T-31 | `POST / HTTP/1.1 CRLF Transfer-Encoding: chunked;a=b, chunked CRLF CRLF 0 CRLF CRLF` | complete chunked request (profile: malformed) | AF-31; upstream-report candidate |
| T-19 | `GET / HTTP/1.1 CRLF X: a CRLF SP CRLF CRLF`; and an obs-fold line containing control octets | header value `a ` (SP appended); control octets trimmed | AF-19 |
| T-24 | `Transfer-Encoding: x;p="a,chunked` with a body | treated as chunked-last | AF-24 |
| T-03 | request target containing `"`, `<`, `\` | accepted | AF-03 |
| T-06 | `GET / http/1.9`, `GET / FOO/2.0` | accepted | AF-06 |
| T-07 | request with legacy WebSocket headers (`Sec-WebSocket-Key1`, `Key2`), no Content-Length | 8-byte body consumed | AF-07 |
| T-08 | chunk extension `1;;`; an octet >= 0x80 in a chunk extension | accepted; `IndexOutOfBoundsException` | AF-08 |
| T-09 | chunked trailer `Content-Length: x`, `Transfer-Encoding: x` | silently dropped | AF-09 |
| T-22 | obs-fold in a trailer | joined | AF-22 |
| T-25 | leading `CR LF CR` / `LF LF` before the request line | skipped | AF-25 |
| T-26 | `CONNECT h:80 HTTP/1.1` with `Content-Length: 5`; with chunked | accepted | AF-26 |
| T-27..29 | request line ending in SP; HT before the method; chunk size `80000000` | accepted; error; `NumberFormatException` failure | AF-27/28/29 (profile narrowings) |
| T-18 | CR at the line limit with the LF in the next read vs. in the same read | error vs. accepted | AF-18 (netty/netty#19194) |
| T-D5 | header with an empty value followed by an obs-fold continuation | Netty rejects (profile accepts) | divergence D5 |
| T-H | `Expect: 100-continue` (+ oversize Content-Length, + unsupported `Expect`), an empty chunk, a compressed body | 100 / 417 / 413 drop the request; empty chunk dropped; decompressor alters head and body | ES handler model (ContentSize, EmptyChunk, decompressor marker `Es_altered`) |
| T-SEG | every input above split at every octet and in random segments | same verdict for every segmentation (given `within_limits`) | `decoder_sound_proved` (segmentation) |

T-ES1 and T-H need a real node (or the ES handler chain in an `EmbeddedChannel`); the others need only the decoder.

## Decoder tests

Feed the octets to `new EmbeddedChannel(new HttpRequestDecoder(4096, 16384, 8192))` (ES's three-argument constructor and settings: line 4096, header 16384, chunk 8192). Print every inbound object and its `decoderResult`
(`isFailure`, `cause`), then call `finish()` to exercise `decodeLast`. For segmentation tests write the segments as separate `writeInbound` calls.

Compare with the model by evaluation in Isabelle, for example

```isabelle
value "netty_decode_segments contract_fixes es_decoder_config [''POST / HTTP/1.1'' @ crlf_s, ...] False"
```

`contract_fixes` = `netty_all_assumed_fixes` (`Netty_Contract/Contract_Statement.thy`); the as-shipped decoder is `netty_no_assumed_fixes`, and a single fix is checked by setting its field
(`netty_no_assumed_fixes⦇ netty_fix_http_version := True ⦈`). The last argument is whether input has ended. The expected profile verdict is `expected_outcome` (`HTTP_Profile/Expected_Outcome.thy`).
A disagreement between real Netty and the as-shipped model is a model bug or a misread of the corresponding AF entry; a disagreement between the as-shipped and fixed model on an input is exactly what an AF entry predicts.
`Netty_Model/Netty_Examples.thy` already contains shipped-versus-fixed pairs for AF-03, 06, 07, 08, 09, 18, 19, 22, 24, 25, 26 that can be replayed against Netty directly.

## ES tests

For T-ES1 and T-H, drive the pipeline of `Netty4HttpServerTransport` (or a node with plain-text defaults, compression off, no security plugin) and record the events the REST layer receives (head, body chunks with the last marker, bad request).
Compare with `es_summary (es_events es_cfg_shipped segs input_closed)`; with `es_cfg_ex` (ES-AF1 on) the failed chunk shows as `F` instead of a complete body. `es_shipped_defect_example` states the T-ES1 expectation.

## Systematic inputs

* **Exhaustive small alphabets.** Enumerate all strings up to a small length over an alphabet such as {`G`, `/`, SP, `H`, `1`, `:`, `a`, CR, LF, HT, NUL}, wrapped in fixed frames (`GET / HTTP/1.1 CRLF <...> CRLF CRLF`, `<...> GET / HTTP/1.1 CRLF CRLF`), and compare real Netty with `netty_decode_segments contract_fixes ...` and, for the shipped behaviour, with `netty_no_assumed_fixes`.
  The model is executable, so the comparison needs no extra oracle beyond `eval` / `value` (or code export).
* **Segmentation.** For each input, compare the whole input, every two-way split, the byte-by-byte split and random segmentations. Verdicts must agree except where the input exceeds the line or header limits (AF-18) and partial chunks may be coalesced.
  This checks the segmentation independence statement of `decoder_sound_proved` and the resumability of the model's states.
* **Profile cross-check.** For inputs that Netty (with fixes) completes, `expected_outcome` must not call them malformed (`decoder_sound_proved`); inputs the profile accepts but Netty rejects are completeness gaps (D4, D5), not soundness failures.
