theory Stream_API_Roundtrip
  imports Stream_Arrays Stream_Text Stream_Read_String
begin

section \<open>Round trips at the StreamOutput / StreamInput level\<close>

text \<open>
  Everything proved elsewhere, restated as one statement about the public API: whatever a caller writes
  with a sequence of \<open>StreamOutput.writeX\<close> calls, the matching sequence of \<open>StreamInput.readX\<close> calls reads
  back, and leaves the stream exactly after them.

  An \<open>api_call\<close> is one \<open>writeX\<close> call with its argument. The scalar and string calls are the
  \<open>write_op\<close>s, the array calls are \<open>array_op\<close>s, and \<open>writeText\<close>/\<open>writeOptionalText\<close> take a \<open>Text\<close>.
\<close>

datatype (plugins del: size) api_call =
    Scalar_Call write_op
  | Array_Call array_op
  | Text_Call text_value
  | Optional_Text_Call "text_value option"

subsection \<open>What the writes put on the wire, and what the reads return\<close>

text \<open>
  \<open>api_write\<close> is the wire format of a call: every \<open>StreamOutput\<close> implementation produces exactly
  these bytes (see the final section). \<open>api_read max_length call\<close> is the \<open>readX\<close> that matches \<open>call\<close>
  (only its kind is used), where \<open>max_length\<close> is \<open>ArrayUtil.MAX_ARRAY_LENGTH\<close>.
\<close>

fun api_write :: "api_call \<Rightarrow> byte list" where
  "api_write (Scalar_Call op) = spec_bytes op"
| "api_write (Array_Call op) = array_spec op"
| "api_write (Text_Call item) = text_spec item"
| "api_write (Optional_Text_Call item) = optional_text_spec item"

fun api_read :: "nat \<Rightarrow> api_call \<Rightarrow> api_call decoder" where
  "api_read max_length (Scalar_Call op) bytes =
    map_option (\<lambda>(read, rest). (Scalar_Call read, rest)) (read_like max_length op bytes)"
| "api_read max_length (Array_Call op) bytes =
    map_option (\<lambda>(read, rest). (Array_Call read, rest)) (read_array_like max_length op bytes)"
| "api_read max_length (Text_Call _) bytes =
    map_option (\<lambda>(read, rest). (Text_Call read, rest)) (read_text bytes)"
| "api_read max_length (Optional_Text_Call _) bytes =
    map_option (\<lambda>(read, rest). (Optional_Text_Call read, rest)) (read_optional_text bytes)"

text \<open>
  What a call reads back as. Almost always itself. The two exceptions are inherent to the API, not
  bugs in a particular implementation: a float or double array comes back with every NaN canonical
  (\<open>writeFloatArray\<close> uses \<open>floatToIntBits\<close>), and a \<open>Text\<close> comes back as a \<open>Text\<close> holding its UTF-8 bytes,
  whether it was written from bytes or from a string.
\<close>

fun api_result :: "api_call \<Rightarrow> api_call" where
  "api_result (Scalar_Call op) = Scalar_Call op"
| "api_result (Array_Call op) = Array_Call (canonicalize_array op)"
| "api_result (Text_Call item) = Text_Call (Text_Bytes (text_bytes item))"
| "api_result (Optional_Text_Call item) = Optional_Text_Call (map_option (Text_Bytes \<circ> text_bytes) item)"

text \<open>
  A call is valid if Java lets it be made and the value is small enough to be read back. The next
  section spells out exactly what that means, with every number.
\<close>

fun api_valid :: "nat \<Rightarrow> api_call \<Rightarrow> bool" where
  "api_valid max_length (Scalar_Call op) = (valid_op op \<and> string_fits max_length op)"
| "api_valid max_length (Array_Call op) = (valid_array_op op \<and> array_length op \<le> max_length)"
| "api_valid max_length (Text_Call item) = (length (text_bytes item) < 2 ^ 31)"
| "api_valid max_length (Optional_Text_Call item) =
    (\<forall>text. item = Some text \<longrightarrow> length (text_bytes text) < 2 ^ 31)"


subsection \<open>The limits, spelled out\<close>

text \<open>
  The conditions in the theorems below, and every number in them, are listed here.

  \<^bold>\<open>1. Validity (\<open>api_valid\<close>): what a call must satisfy for any implementation to read it back.\<close>
  \<^item> \<open>writeVLong\<close> (and each element of \<open>writeVLongArray\<close>) takes a non-negative value, that is
    bit 63 is clear. Java's \<open>writeVLong\<close> throws otherwise. \<open>writeZLong\<close> takes any value.
  \<^item> A string (\<open>writeString\<close>, \<open>writeOptionalString\<close>, \<open>writeGenericString\<close>) has at most
    \<open>max_length\<close> UTF-16 units, and an array has at most \<open>max_length\<close> elements. \<open>max_length\<close> is
    \<open>ArrayUtil.MAX_ARRAY_LENGTH\<close>, which is \<open>Integer.MAX_VALUE - NUM_BYTES_ARRAY_HEADER\<close>, that is
    \<open>2 ^ 31 - 1 - 16\<close> on a typical 64-bit JVM, where the header is 16 bytes. \<open>readArraySize\<close> rejects
    anything longer. The theorems assume only \<open>max_length < 2 ^ 31\<close>.
  \<^item> A \<open>Text\<close> has an encoded length of at most \<open>2 ^ 31 - 1\<close> bytes, because the length is written as
    a signed int (\<open>Integer.MAX_VALUE\<close> is its largest value) and read back as a non-negative one. For a \<open>Text\<close> made from a string,
    the encoded length is that of the UTF-8 Lucene produces (\<open>writeText\<close>), not the length of the string.

  \<^bold>\<open>2. No size guard wraps around.\<close>
  \<open>RecyclerBytesStreamOutput\<close> and \<open>BufferedStreamOutput\<close> write straight into the current buffer when a
  test says that the worst case fits. If such a test is computed in Java \<open>int\<close> arithmetic then, for a
  long enough value, it wraps to a negative number, the test passes whatever the room, and the write
  goes beyond the buffer. Every such test is now immune, so no side condition appears:
  \<^item> the tests for strings (\<open>(long) charCount * MAX_CHAR_BYTES\<close>) and for \<open>BufferedStreamOutput.writeVIntArray\<close>
    (\<open>((long) values.length + 1) * MAX_VINT_BYTES\<close>) are computed in \<open>long\<close> since commit 6da3e70ccfd4.
    No size here is above \<open>2 ^ 31\<close>, so no product is above \<open>2 ^ 31 * 5\<close>;
  \<^item> the \<open>writeText\<close> tests of both classes are \<open>byteLength <= room - Integer.BYTES\<close> since commits
    0b7645369782 and 9c7e215a6eec, which subtract a small constant from a non-negative room.
  Before those commits the tests wrapped, for a string at \<open>(2 ^ 31 - 1 - 6) div 3 + 1\<close> units, a vInt array
  at \<open>(2 ^ 31 - 1) div 5\<close> elements, and a \<open>Text\<close> with an encoded length above \<open>2 ^ 31 - 1 - 4\<close>.
  The output that counts bytes (\<open>CountingStreamOutput\<close>) keeps its position in a \<open>long\<close> and has no
  such test.

  Not limits, but conditions on what comes back: a float or double array reads back with every NaN
  canonical, and a \<open>Text\<close> reads back as its encoded bytes (see \<open>api_result\<close>).

  The predicate, with the numbers written out and nothing else assumed:
\<close>

theorem api_valid_spelled_out:
  "api_valid max_length (Scalar_Call (Write_VLong value)) = (\<not> bit value 63)"
  "api_valid max_length (Scalar_Call (Write_ZLong value)) = True"
  "api_valid max_length (Scalar_Call (Write_String str)) = (length str \<le> max_length)"
  "api_valid max_length (Scalar_Call (Write_Generic_String str)) = (length str \<le> max_length)"
  "api_valid max_length (Scalar_Call (Write_Optional_String None)) = True"
  "api_valid max_length (Scalar_Call (Write_Optional_String (Some str))) = (length str \<le> max_length)"
  "api_valid max_length (Array_Call (VLong_Array longs)) =
    ((\<forall>value \<in> set longs. \<not> bit value 63) \<and> length longs \<le> max_length)"
  "api_valid max_length (Array_Call (Int_Array ints)) = (length ints \<le> max_length)"
  "api_valid max_length (Text_Call item) = (length (text_bytes item) \<le> 2 ^ 31 - 1)"
  by simp_all arith

subsection \<open>One call\<close>

theorem api_roundtrip:
  assumes "api_valid max_length call" "max_length < 2 ^ 31"
  shows "api_read max_length call (api_write call @ rest) = Some (api_result call, rest)"
proof (cases call)
  case (Scalar_Call op)
  then show ?thesis
    using assms read_like_roundtrip[of op max_length rest] by simp
next
  case (Array_Call op)
  then show ?thesis
    using assms read_array_roundtrip[of op max_length rest] by simp
next
  case (Text_Call item)
  then show ?thesis
    using assms read_text_roundtrip[of item rest] by simp
next
  case (Optional_Text_Call item)
  then show ?thesis
    using assms read_optional_text_roundtrip[of item rest] by simp
qed


subsection \<open>A sequence of calls\<close>

text \<open>
  A caller writes calls one after another into the same stream, and reads them back one after another
  from the same stream. \<open>api_write_all\<close> is the concatenation of the calls' bytes, \<open>api_read_all\<close> the
  matching reads (the calls only say which read to make).
\<close>

definition api_write_all :: "api_call list \<Rightarrow> byte list" where
  "api_write_all calls = concat (map api_write calls)"

fun api_read_all :: "nat \<Rightarrow> api_call list \<Rightarrow> api_call list decoder" where
  "api_read_all max_length [] bytes = Some ([], bytes)"
| "api_read_all max_length (call # calls) bytes =
    do {
      (read, rest) \<leftarrow> api_read max_length call bytes;
      (reads, after) \<leftarrow> api_read_all max_length calls rest;
      Some (read # reads, after) }"

theorem api_sequence_roundtrip:
  assumes "\<forall>call \<in> set calls. api_valid max_length call" "max_length < 2 ^ 31"
  shows "api_read_all max_length calls (api_write_all calls @ rest)
    = Some (map api_result calls, rest)"
  using assms
proof (induction calls)
  case Nil
  then show ?case
    by (simp add: api_write_all_def)
next
  case (Cons call calls)
  have first: "api_read max_length call (api_write call @ (api_write_all calls @ rest))
      = Some (api_result call, api_write_all calls @ rest)"
    using Cons.prems by (intro api_roundtrip) simp_all
  have others: "api_read_all max_length calls (api_write_all calls @ rest)
      = Some (map api_result calls, rest)"
    using Cons.prems by (intro Cons.IH) simp_all
  show ?case
    using first others by (simp add: api_write_all_def)
qed


subsection \<open>Each individual API method\<close>

text \<open>
  The same, one method at a time, in the Java names. In each, \<open>rest\<close> is whatever follows in the
  stream.
\<close>

theorem writeShort_readShort: "read_short (short_be value @ rest) = Some (value, rest)"
  by (rule read_short_roundtrip)

theorem writeInt_readInt: "read_int (int_be value @ rest) = Some (value, rest)"
  by (rule read_int_roundtrip)

theorem writeLong_readLong: "read_long (long_be value @ rest) = Some (value, rest)"
  by (rule read_long_roundtrip)

theorem writeIntLE_readIntLE: "read_int_le (int_le value @ rest) = Some (value, rest)"
  by (rule read_int_le_roundtrip)

theorem writeLongLE_readLongLE: "read_long_le (long_le value @ rest) = Some (value, rest)"
  by (rule read_long_le_roundtrip)

theorem writeVInt_readVInt: "base_read_vint (vint_bytes value @ rest) = Some (value, rest)"
  by (rule read_vint_roundtrip)

theorem writeVLong_readVLong: "read_vlong (vlong_bytes value @ rest) = Some (value, rest)"
  by (rule read_vlong_roundtrip)

theorem writeZLong_readZLong: "read_zlong (zlong_bytes value @ rest) = Some (value, rest)"
  by (rule read_zlong_roundtrip)

theorem writeString_readString:
  assumes "length str \<le> max_length" "max_length < 2 ^ 31"
  shows "read_string max_length (string_bytes str @ rest) = Some (str, rest)"
  using assms by (rule read_string_roundtrip)

theorem writeString_readString_exact_loop:
  assumes "length str \<le> max_length" "max_length < 2 ^ 31"
  shows "read_string_exact max_length (string_bytes str @ rest) = Some (str, rest)"
  using assms by (rule read_string_exact_roundtrip)

theorem writeOptionalString_readOptionalString:
  assumes "\<And>str. str' = Some str \<Longrightarrow> length str \<le> max_length" "max_length < 2 ^ 31"
  shows "read_optional_string max_length (spec_bytes (Write_Optional_String str') @ rest)
    = Some (str', rest)"
  using assms by (rule read_optional_string_roundtrip)

theorem writeGenericString_readGenericString:
  assumes "length str \<le> max_length" "max_length < 2 ^ 31"
  shows "read_generic_string max_length (spec_bytes (Write_Generic_String str) @ rest)
    = Some (str, rest)"
  using assms by (rule read_generic_string_roundtrip)

theorem writeText_readText:
  assumes "length (text_bytes item) < 2 ^ 31"
  shows "read_text (text_spec item @ rest) = Some (Text_Bytes (text_bytes item), rest)"
  using assms by (rule read_text_roundtrip)

theorem writeOptionalText_readOptionalText:
  assumes "\<And>item. item' = Some item \<Longrightarrow> length (text_bytes item) < 2 ^ 31"
  shows "read_optional_text (optional_text_spec item' @ rest)
    = Some (map_option (Text_Bytes \<circ> text_bytes) item', rest)"
  using assms by (rule read_optional_text_roundtrip)

theorem writeArray_readArray:
  assumes "valid_array_op op" "array_length op \<le> max_length" "max_length < 2 ^ 31"
  shows "read_array_like max_length op (array_spec op @ rest) = Some (canonicalize_array op, rest)"
  using assms by (rule read_array_roundtrip)


subsection \<open>Through each StreamOutput implementation\<close>

text \<open>
  Each implementation's output was proved equal to the wire format (for every buffer state), so the
  round trip holds for the bytes the implementation actually produces, with no condition beyond
  validity.
\<close>

theorem recycler_roundtrip:
  assumes "recycler_write page room op = Some bytes" "api_valid max_length (Scalar_Call op)"
    "max_length < 2 ^ 31"
  shows "read_like max_length op (bytes @ rest) = Some (op, rest)"
proof -
  have "bytes = spec_bytes op"
    using assms(1) recycler_write_spec[of page room op] by simp
  then show ?thesis
    using assms read_like_roundtrip[of op max_length rest] by simp
qed

theorem buffered_roundtrip:
  assumes "buffered_write page room op = Some bytes" "api_valid max_length (Scalar_Call op)"
    "max_length < 2 ^ 31"
  shows "read_like max_length op (bytes @ rest) = Some (op, rest)"
proof -
  have "bytes = spec_bytes op"
    using assms(1,2) buffered_write_spec[of op page room] by simp
  then show ?thesis
    using assms read_like_roundtrip[of op max_length rest] by simp
qed

theorem buffered_vint_array_roundtrip:
  assumes "buffered_write_vint_array page room elements = Some bytes"
    "length elements \<le> max_length" "max_length < 2 ^ 31"
  shows "read_array_like max_length (VInt_Array elements) (bytes @ rest) = Some (VInt_Array elements, rest)"
proof -
  have "bytes = array_spec (VInt_Array elements)"
    using assms(1) buffered_write_vint_array_spec[of page room elements] by simp
  then show ?thesis
    using assms read_array_roundtrip[of "VInt_Array elements" max_length rest] by simp
qed

theorem buffer_text_roundtrip:
  assumes "buffer_write_text page room item = Some bytes" "length (text_bytes item) < 2 ^ 31"
  shows "read_text (bytes @ rest) = Some (Text_Bytes (text_bytes item), rest)"
proof -
  have "bytes = text_spec item"
    using assms(1) buffer_write_text[of page room item] by simp
  then show ?thesis
    using assms(2) read_text_roundtrip[of item rest] by simp
qed

theorem base_text_roundtrip:
  assumes "length (text_bytes item) < 2 ^ 31"
  shows "read_text (base_write_text item @ rest) = Some (Text_Bytes (text_bytes item), rest)"
  using assms base_write_text read_text_roundtrip by simp

theorem counting_matches_written_length:
  "counting_delta op = length (api_write (Scalar_Call op))"
  by (simp add: counting_delta_is_length)

end
