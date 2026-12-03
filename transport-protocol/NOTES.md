# Transport protocol: StreamOutput / StreamInput compatibility

Build: `/Applications/Isabelle2025-2.app/bin/isabelle build -d . Transport_Protocol` (no `sorry`, about 1 minute).
No single command takes more than about 3s; the
build records command timings (`-o build_timing_threshold=1.0`) if you want to check.
Note: `-o timeout=N` limits the whole run, not each command.

## Approach

Each write operation is a pure function: `spec_bytes` (Stream_Output.thy) gives the bytes it must
put on the wire. Each implementation's override is modelled as a pure function of the operation and,
where it matters, the room left in its buffer, and proved equal to `spec_bytes` for every room.
Java ints/longs/chars are machine words; a Java String is a list of 16-bit units.

| Theory | Covers |
|---|---|
| Stream_Encoding | wire formats: BE/LE ints, varint loops and their lengths/bounds, per-char UTF-8, leading-zero counts |
| Stream_Char_Bits | bitwise facts about one character's UTF-8 bytes: lead-byte classes, decoding recombines the pieces, surrogates are 0xED with bit 0x20 set |
| Stream_Output | operations and `spec_bytes` |
| Stream_Output_Helper | `StreamOutputHelper` (BytesStream, BytesRef, OutputStream, BufferedChecksum, FlushOnClose, ...): output = spec, returned count = length, scratch buffer never overflows |
| Stream_Output_Counting | `CountingStreamOutput`: every arithmetic count = length of spec |
| Stream_Output_Buffers | `RecyclerBytesStreamOutput`, `BufferedStreamOutput`: fast and slow paths emit spec, fast paths never exceed the room they checked |
| Stream_Input | decoders; `readVInt` base vs `ByteBuffer` |
| Stream_Roundtrip | `read (write x) = x` for every modelled operation |
| Stream_Input_Fast_Path | the `readString` fast-path scan, before and after commit 46127b72a905 |
| Stream_Arrays | array overrides (`writeIntArray`, `writeVIntArray`, `writeIntsLE`, ...), `repeatLastBytes`, array read round trips, float/double canonicalisation |
| Stream_Text | `writeText` with Lucene's exact `UnicodeUtil.UTF16toUTF8`, chunking, `readText` round trips |
| Stream_Read_String | `doReadString`'s buffer-refilling loop equals per-character decoding |
| Stream_Int32_Limits | the buffer writers' size guards in int32 arithmetic: each override equals the spec below an explicit limit, and each limit is sharp |
| Stream_API_Roundtrip | all round trips restated at the API level: `api_roundtrip` (one call), `api_sequence_roundtrip` (a sequence of calls), one `writeX_readX` theorem per method, and the round trip through each implementation's output |

Decoders and slow-path writers that run several steps in turn use `do` notation for `option`
(`HOL-Library.Monad_Syntax`, imported by `Stream_Input` and `Stream_Output_Buffers`), so a failure
passes through exactly as an exception does in Java.

Pure forwarding wrappers (TermOverriding, PlanStreamOutput, FlushOnClose, FilterStreamInput and its
subclasses, NamedWriteableAware...) add nothing to prove at this level.

## Round trips (Stream_Roundtrip.thy)

`read_like_roundtrip`: for every modelled operation `op` (valid, string no longer than the
maximum array length),
`read_like max_length op (spec_bytes op @ rest) = Some (op, rest)`: the reference decoder returns the
value that was written and leaves exactly the bytes after it.

Proved individually: `read_short/int/long_roundtrip` (BE), `read_int_le/long_le_roundtrip`,
`read_vint_roundtrip` (base decoder) and `read_vint_buffer_roundtrip` (the `ByteBuffer` decoder, so the
overlong-fifth-byte difference below never arises on written data), `read_vlong_roundtrip` (all
64-bit values, including negative ones that `writeVLong` itself refuses), `read_zlong_roundtrip`,
`read_string_roundtrip`, `read_optional_string_roundtrip`, `read_generic_string_roundtrip`.

What the proofs assume or transcribe (not machine-checked against the Java):
* The decoders are transcriptions of `StreamInput`. The vInt ones are written lazily, in unrolled
  form, and proved equal to a recursive form (`base_read_vint_dec`, `buffer_read_vint_dec`); vLong,
  zLong and string decoders are written directly in recursive form.
* The fast-path result's string is not modelled, only the scan: `Scanned n` means the first `n` bytes
  go to the JDK decoder.
* `doReadString` is modelled both ways: per-character decoding (`decode_char`) and its
  buffer-refilling loop (`Stream_Read_String`); `do_read_string_correct` shows the loop equals the
  per-character decoder, `read_string_exact_roundtrip` the round trip through the loop.
* `StreamInput` has **no** `readIntLE`/`readLongLE`. The little-endian writes are read with
  `ByteUtils.readIntLE`/`readLongLE` straight off byte arrays (e.g. `KeyValueReader`); the round trip is
  against those.
* `readString`'s `ensureCanReadBytes` is modelled as in `ByteArrayStreamInput` (bytes left).
  `InputStreamStreamInput` checks a size limit instead, so it can reject a string that has enough bytes.
* Character encodings are proved bit by bit (`Stream_Char_Bits`), not by exhaustive evaluation. What
  remains of `eval` is over single bytes (256 values, e.g. `byte_below_128`) and over concrete examples.
* The fixed-width round trips cover the reference decoders only; the per-implementation overrides
  (`ByteBuffer.getInt` etc.) are not yet proved equal to them, only `readVInt` is.

## Findings (exceptions to compatibility)

1. **`readString` fast path corrupted unpaired low surrogates, and almost never fired.**
   *Fixed in elasticsearch-main 46127b72a905 ("Fix `tryReadUtf8StringFromBytes` fast-path").*
   `Stream_Input_Fast_Path.thy` models the scan before and after (`scan_old`, `scan_new`, entered through
   `fast_scan`), and proves:
   * `fast_scan_fixed`: for any string the writer produced, followed by anything, the fixed scan gives up
     exactly when the string contains a surrogate (U+D800 to U+DFFF) and otherwise consumes exactly the
     string's bytes. So it never gives up spuriously and never hands a surrogate encoding to the JDK.
   * `old_scan_spurious_fallback`: the old scan returned `null` for a euro sign followed by one more
     byte (`chars-- > 0` over-decrements, so it only succeeded if the string ended at `limit`).
   * `old_scan_accepts_lone_low_surrogate`: the old scan accepted U+DC00, written as ED B0 80, which is
     not well-formed UTF-8, so the JDK substituted U+FFFD.
   Assumed rather than proved: the JDK decoder is faithful on well-formed UTF-8 and substitutes U+FFFD
   otherwise (checked against JDK 21 for ED B0 80), and the writer's encoding of every non-surrogate
   character is well-formed UTF-8 (Unicode Table 3-7; the old code relied on this too).
2. **`readVInt` differs on an overlong fifth byte.** `ByteBufferStreamInput.readVInt(ByteBuffer)`
   (also used by `BytesReferenceStreamInput` when >= 5 bytes remain) rejects a fifth byte with any of
   0x70 set; the base decoder accepts and truncates. Proved in
   `read_vint_decoders_agree_except_overlong`. No writer produces such a byte (see the round trip
   above), so this only matters for corrupt input.
3. `BreakingTDigestHolder.BreakingBytesStreamOutput` throws `UnsupportedOperationException` for
   `writeString`/`writeOptionalString`/`writeGenericString` (by design, but not a full implementation).
4. Assumes ByteBuffers passed to `ByteBufferStreamInput` are big-endian (`getInt` etc.).
5. **int32 overflow in buffer guards** (`Stream_Int32_Limits`). The room checks are computed in Java
   `int` and wrap for huge values, after which the fast path is taken with no room for it. Limits
   below which each override equals the spec, each proved sharp (one more and the write fails):
   * strings, `Recycler` and `Buffered` (`writeString`, optional, generic): at most `(2^31 - 1 - 6) div 3` (= 715827880) chars;
   * `Buffered.writeVIntArray`: at most `(2^31 - 1) div 5 - 1` (= 429496728) elements;
   * `writeText` of a string, `Recycler` and `Buffered`: encoded length at most `2^31 - 1 - 4` (= 2147483643) bytes.
   The API-level implementation theorems carry these as `api_within_int32`. The `Counting` output uses
   `long` positions and has no such guard; the Text length itself must still fit in an int.
6. **`readText` allocates before checking** (`read_text_allocates_before_checking`): the length
   prefix drives the allocation before the bytes are known to be there.
7. **Text and String wire formats differ** (`text_and_string_encodings_differ`): `writeText` uses
   Lucene's encoder (lone surrogates become U+FFFD, length is bytes), `writeString` preserves them
   (length is chars). Round trip holds for `readText` on well-formed text only.
8. **NaN canonicalisation**: float/double array writes go through `canonical_float`/`canonical_double`,
   so distinct NaN payloads do not round trip bit-for-bit.
9. Not modelled: circuit breakers, memory limits.

## Not done yet

* `legacyWriteWithSizePrefix`; `ByteArrayStreamInput` limit checks versus `InputStreamStreamInput`.
* Per-implementation decoders for the fixed-width reads and `readVLong`.
* Slow-path model of the Recycler/Buffered string loops is per-character rather than the Java
  two-phase loop; same bytes and same safety condition (>= 3 bytes of room for a direct put).
* Text int32 overflow is not formalised.

## Next steps on the round-trip theorems (side conditions)

1. **Int32 guard overflow in the writers** (done, `Stream_Int32_Limits`): the guards are modelled in
   `int32` with explicit limits (see finding 5). Not covered: reader-side int arithmetic.
2. **Unpaired surrogates in `Text_String`**: add a `Text` to string decoder and a string-level theorem
   (decoding returns the string iff it has no unpaired surrogate, otherwise the string with each one
   replaced by U+FFFD). The byte-level round trip is unaffected.
3. **Reader is the reference decoder**: prove each `StreamInput` implementation's fixed-width reads and
   `readVLong` equal to the reference decoders (only `readVInt` is compared so far), including the
   big-endian assumption on `ByteBuffer`s (finding 4); the little-endian reads are `ByteUtils`, not
   `StreamInput`.
4. **Reader limit checks**: `readString`'s `ensureCanReadBytes` is modelled as in `ByteArrayStreamInput`;
   `InputStreamStreamInput` checks a size limit instead and can reject a string that has enough bytes.
5. **String fast path result**: the JDK decoder step of `tryReadUtf8StringFromBytes` is assumed faithful on
   well-formed UTF-8 and the string it returns is not modelled; only the scan is proved.

Gaps rather than side conditions: operations not in `write_op` (`writeFloat`, `writeDouble`,
`writeBoolean`, `writeOptionalInt`, enums, collections, maps), assumed to be built on the modelled
primitives, with scalar `writeFloat` having the same NaN canonicalisation as the arrays; reads across
`BytesReference` page boundaries.
