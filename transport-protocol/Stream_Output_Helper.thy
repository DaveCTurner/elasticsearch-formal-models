theory Stream_Output_Helper
  imports Stream_Output
begin

section \<open>StreamOutputHelper: writing strings through a scratch buffer\<close>

text \<open>
  \<open>BytesStreamOutput\<close>, \<open>BytesRefStreamOutput\<close>, \<open>OutputStreamStreamOutput\<close> and
  \<open>BufferedChecksumStreamOutput\<close> write strings with \<open>StreamOutputHelper\<close>. It encodes characters into
  a 1024-byte thread-local buffer, starting with a prefix (the vInt length, and for optional and
  generic strings a leading marker byte), and passes the buffer to the underlying
  \<open>OutputStream.write\<close> whenever fewer than 3 bytes of space remain, and once more at the end. It
  returns the number of bytes it wrote.

  We model it as a pure function returning the sequence of chunks passed to \<open>write\<close>. The bytes
  written are their concatenation, and the returned count is the sum of their lengths.
  \<open>helper_fits\<close> checks that no character is ever encoded into a buffer without room for all three
  bytes, which is the precondition of the unchecked \<open>putCharUtf8\<close> and would otherwise be an
  out-of-bounds write.
\<close>

definition scratch_capacity :: nat where
  "scratch_capacity = 1024"

fun helper_chunks :: "java_string \<Rightarrow> byte list \<Rightarrow> byte list list" where
  "helper_chunks [] buffer = [buffer]"
| "helper_chunks (char # rest) buffer =
    (let buffer' = buffer @ char_utf8 char in
       if scratch_capacity - 3 < length buffer'
       then buffer' # helper_chunks rest []
       else helper_chunks rest buffer')"

fun helper_fits :: "java_string \<Rightarrow> byte list \<Rightarrow> bool" where
  "helper_fits [] buffer = True"
| "helper_fits (char # rest) buffer =
    (length buffer + 3 \<le> scratch_capacity
     \<and> (let buffer' = buffer @ char_utf8 char in
         if scratch_capacity - 3 < length buffer' then helper_fits rest [] else helper_fits rest buffer'))"

lemma concat_helper_chunks:
  "concat (helper_chunks str buffer) = buffer @ concat (map char_utf8 str)"
  by (induction str arbitrary: buffer) (auto simp: Let_def)

lemma helper_fits:
  assumes "length buffer + 3 \<le> scratch_capacity"
  shows "helper_fits str buffer"
  using assms
proof (induction str arbitrary: buffer)
  case Nil
  then show ?case
    by simp
next
  case (Cons char rest)
  have "length (char_utf8 char) \<le> 3"
    by (rule length_char_utf8_le)
  with Cons show ?case
    by (auto simp: Let_def scratch_capacity_def)
qed

definition helper_write_string :: "java_string \<Rightarrow> byte list list" where
  "helper_write_string str = helper_chunks str (vint_bytes (of_nat (length str)))"

definition helper_write_optional_string :: "java_string option \<Rightarrow> byte list list" where
  "helper_write_optional_string str =
    (case str of
      None \<Rightarrow> [[0]]
    | Some str \<Rightarrow> helper_chunks str (1 # vint_bytes (of_nat (length str))))"

definition helper_write_generic_string :: "java_string \<Rightarrow> byte list list" where
  "helper_write_generic_string str = helper_chunks str (0 # vint_bytes (of_nat (length str)))"

text \<open>
  What the helper writes is what the specification says, and the count it returns is the length of
  that. Since it is passed to \<open>OutputStreamStreamOutput.position\<close>, the position stays accurate.
\<close>

lemma helper_write_string_spec:
  "concat (helper_write_string str) = spec_bytes (Write_String str)"
  by (simp add: helper_write_string_def concat_helper_chunks string_bytes_def)

lemma helper_write_optional_string_spec:
  "concat (helper_write_optional_string str) = spec_bytes (Write_Optional_String str)"
  by (cases str) (simp_all add: helper_write_optional_string_def concat_helper_chunks string_bytes_def)

lemma helper_write_generic_string_spec:
  "concat (helper_write_generic_string str) = spec_bytes (Write_Generic_String str)"
  by (simp add: helper_write_generic_string_def concat_helper_chunks string_bytes_def)

lemma helper_count:
  "sum_list (map length chunks) = length (concat chunks)"
  by (induction chunks) simp_all

text \<open>The helper never writes outside its buffer: the prefix is at most six bytes.\<close>

lemma helper_write_string_fits: "helper_fits str (vint_bytes (of_nat (length str)))"
  using length_vint_bytes_le[of "of_nat (length str)"]
  by (intro helper_fits) (simp add: scratch_capacity_def)

lemma helper_write_prefixed_fits:
  "helper_fits str (marker # vint_bytes (of_nat (length str)))"
  using length_vint_bytes_le[of "of_nat (length str)"]
  by (intro helper_fits) (simp add: scratch_capacity_def)

end
