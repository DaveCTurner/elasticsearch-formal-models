# Transport protocol: StreamOutput / StreamInput compatibility

Build: `/Applications/Isabelle2025-2.app/bin/isabelle build -d . Transport_Protocol` (no `sorry`).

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

Pure forwarding wrappers (TermOverriding, PlanStreamOutput, FlushOnClose, FilterStreamInput and its
subclasses, NamedWriteableAware...) add nothing to prove at this level.

## Findings (exceptions to compatibility)

1. **`readString` fast path corrupts unpaired low surrogates.** `ByteArrayStreamInput`,
   `ByteBufferStreamInput`, `BytesReferenceStreamInput` decode non-ASCII strings with the JDK
   decoder unless they see a high surrogate. `writeString("\uDC00")` writes `01 ED B0 80`; the JDK
   turns that into U+FFFD. The base `doReadString` (used by every other input) returns U+DC00.
   Same bytes, different strings depending on the input implementation. (JDK behaviour checked on
   JDK 21; reached only when the string ends exactly at the end of the buffer, see 2.)
2. **Perf bug in `tryReadUtf8StringFromBytes`**: `while (pos < limit && chars-- > 0)` decrements
   `chars` once more than it consumes when the loop ends by `chars` reaching 0, so `chars == 0`
   only holds if the string ends exactly at `limit`; otherwise it returns null and falls back to
   the slow path. Correct but the non-ASCII fast path rarely fires.
3. **`readVInt` differs on an overlong fifth byte.** `ByteBufferStreamInput.readVInt(ByteBuffer)`
   (also used by `BytesReferenceStreamInput` when >= 5 bytes remain) rejects a fifth byte
   with any of the bits 0x70 set; the base decoder (`ByteArrayStreamInput`, ...) accepts and
   truncates. Proved in `read_vint_decoders_agree_except_overlong`. No writer produces such a
   byte, so only corrupt input.
4. `BreakingTDigestHolder.BreakingBytesStreamOutput` throws `UnsupportedOperationException` for
   `writeString`/`writeOptionalString`/`writeGenericString` (by design, but it is not a
   full implementation).
5. Assumes ByteBuffers passed to `ByteBufferStreamInput` are big-endian (`getInt` etc.).
6. Not modelled: Java int overflow in guards such as `charCount * 3 + n` (only reachable for
   strings of > ~715M chars), circuit breakers, memory limits.

## Not done yet

* `writeText`, array overrides (`writeIntArray`, `writeVIntArray`, `writeIntsLE`, ...),
  `repeatLastBytes`, `legacyWriteWithSizePrefix`.
* Decoders for the remaining overrides (readShort/Int/Long/VLong across implementations),
  `doReadString` against the per-char spec, and the actual round trip `read (write x) = x`.
* Slow-path model of the Recycler/Buffered string loops is per-character rather than the Java
  two-phase loop; same bytes and same safety condition (>= 3 bytes of room for a direct put).
