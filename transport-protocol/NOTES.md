# Transport protocol: StreamOutput / StreamInput compatibility

Build: `/Applications/Isabelle2025-2.app/bin/isabelle build -d . -o timeout=600 Transport_Protocol` (no `sorry`, about 1m45s; the
session timeout must be raised because `decode_char_encode_exact` decides all 65536 chars by `eval`, ~35s).

## Approach

Each write operation is a pure function: `spec_bytes` (Stream_Output.thy) gives the bytes it must
put on the wire. Each implementation's override is modelled as a pure function of the operation and,
where it matters, the room left in its buffer, and proved equal to `spec_bytes` for every room.
Java ints/longs/chars are machine words; a Java String is a list of 16-bit units.

| Theory | Covers |
|---|---|
| Stream_Encoding | wire formats: BE/LE ints, varint loops and their lengths/bounds, per-char UTF-8, leading-zero counts |
| Stream_Output | operations and `spec_bytes` |
| Stream_Output_Helper | `StreamOutputHelper` (BytesStream, BytesRef, OutputStream, BufferedChecksum, FlushOnClose, ...): output = spec, returned count = length, scratch buffer never overflows |
| Stream_Output_Counting | `CountingStreamOutput`: every arithmetic count = length of spec |
| Stream_Output_Buffers | `RecyclerBytesStreamOutput`, `BufferedStreamOutput`: fast and slow paths emit spec, fast paths never exceed the room they checked |
| Stream_Input | decoders; `readVInt` base vs `ByteBuffer` |
| Stream_Roundtrip | `read (write x) = x` for every modelled operation |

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
* `doReadString` is modelled as per-character decoding (`decode_char`), not its buffer-refilling
  loop. Showing the loop computes the same thing is not done.
* `StreamInput` has **no** `readIntLE`/`readLongLE`. The little-endian writes are read with
  `ByteUtils.readIntLE`/`readLongLE` straight off byte arrays (e.g. `KeyValueReader`); the round trip is
  against those.
* `readString`'s `ensureCanReadBytes` is modelled as in `ByteArrayStreamInput` (bytes left).
  `InputStreamStreamInput` checks a size limit instead, so it can reject a string that has enough bytes.
* The fixed-width round trips cover the reference decoders only; the per-implementation overrides
  (`ByteBuffer.getInt` etc.) are not yet proved equal to them, only `readVInt` is.

## Findings (exceptions to compatibility)

1. **`readString` fast path corrupted unpaired low surrogates, and almost never fired.**
   *Fixed in elasticsearch-main a47580188924 ("Fix `tryReadUtf8StringFromBytes` fast-path").*
   Before it, `tryReadUtf8StringFromBytes` (a) over-decremented `chars` (`chars-- > 0`), so it
   returned null unless the string ended exactly at `limit`, and (b) only diverted high surrogates to
   `doReadString`, so `writeString("\uDC00")` (bytes `01 ED B0 80`) was decoded by the JDK to U+FFFD.
   Reading the new code: the loop is correct, and `c == 0xED && (next & 0x20) != 0` catches all of
   U+D800 to U+DFFF. Not re-verified formally.
2. **`readVInt` differs on an overlong fifth byte.** `ByteBufferStreamInput.readVInt(ByteBuffer)`
   (also used by `BytesReferenceStreamInput` when >= 5 bytes remain) rejects a fifth byte with any of
   0x70 set; the base decoder accepts and truncates. Proved in
   `read_vint_decoders_agree_except_overlong`. No writer produces such a byte (see the round trip
   above), so this only matters for corrupt input.
3. `BreakingTDigestHolder.BreakingBytesStreamOutput` throws `UnsupportedOperationException` for
   `writeString`/`writeOptionalString`/`writeGenericString` (by design, but not a full implementation).
4. Assumes ByteBuffers passed to `ByteBufferStreamInput` are big-endian (`getInt` etc.).
5. Not modelled: Java int overflow in guards such as `charCount * 3 + n` (only reachable for
   strings of > ~715M chars), circuit breakers, memory limits.

## Not done yet

* `writeText`, array overrides (`writeIntArray`, `writeVIntArray`, `writeIntsLE`, ...),
  `repeatLastBytes`, `legacyWriteWithSizePrefix`.
* Per-implementation decoders for the fixed-width reads and `readVLong`, and `doReadString`'s
  buffer loop against `decode_char`.
* Slow-path model of the Recycler/Buffered string loops is per-character rather than the Java
  two-phase loop; same bytes and same safety condition (>= 3 bytes of room for a direct put).
