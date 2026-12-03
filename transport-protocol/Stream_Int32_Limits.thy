theory Stream_Int32_Limits
  imports Stream_Arrays Stream_Text
begin

section \<open>The writers' size guards in int32 arithmetic\<close>

text \<open>
  The buffer-writing overrides decide between a fast path and a slow path with a test on the largest
  number of bytes the value might need, computed in Java \<open>int\<close> arithmetic, for example
  \<open>MAX_VINT_BYTES + charCount * MAX_CHAR_BYTES <= endPosition - position\<close>. For a long enough value the
  product wraps around. Elsewhere the model tests the same thing in unbounded arithmetic (\<open>5 + 3 * n \<le> room\<close>),
  so its equivalence theorems silently assume that no guard wraps.

  Here each guard is modelled as Java computes it. Each override is then proved equal to the
  unbounded-arithmetic version, and so to the specification, for every value below an explicit limit, and
  the limit is shown to be sharp: one more and the guard fails open, so the fast path writes into
  a buffer with no room for it.
\<close>

lemma sint_of_nat_small:
  assumes "amount < 2 ^ 31"
  shows "sint (of_nat amount :: int32) = int amount"
proof -
  have equal: "(of_nat amount :: int32) = of_int (int amount)"
    by simp
  have "sint (of_int (int amount) :: int32) = int amount"
    using assms
    by (simp only: sint_sbintrunc') (intro signed_take_bit_int_eq_self; simp)
  then show ?thesis
    by (subst equal)
qed

text \<open>
  The largest value of a Java \<open>int\<close> is \<open>2 ^ 31 - 1\<close>. Each limit is the largest size for which the
  guard's sum does not exceed that.
  \<^item> A string of \<open>n\<close> characters is tested against \<open>1 + 5 + 3 * n\<close> (\<open>6\<close> bytes of marker and length, the
    worst case), so \<open>n \<le> (2 ^ 31 - 1 - 6) div 3\<close>. The tests without the marker (\<open>5 + 3 * n\<close>, and the
    \<open>3 * n + vIntLength(n)\<close> of the recycler) allow the same \<open>n\<close>.
  \<^item> A vInt array of \<open>n\<close> elements is tested against \<open>5 * (n + 1)\<close>, so
    \<open>n \<le> (2 ^ 31 - 1) div 5 - 1\<close>.
  \<^item> A text of \<open>b\<close> encoded bytes is tested against \<open>4 + b\<close>, so \<open>b \<le> 2 ^ 31 - 1 - 4\<close>.
\<close>

definition safe_char_count :: nat where
  "safe_char_count = (2 ^ 31 - 1 - 6) div 3"

definition safe_vint_array_count :: nat where
  "safe_vint_array_count = (2 ^ 31 - 1) div 5 - 1"

definition safe_text_bytes :: nat where
  "safe_text_bytes = 2 ^ 31 - 1 - 4"


subsection \<open>Strings\<close>

text \<open>
  \<open>BufferedStreamOutput.writeString\<close> and \<open>writeOptionalString\<close>/\<open>writeGenericString\<close> test
  \<open>MAX_VINT_BYTES + charCount * 3\<close> and \<open>1 + MAX_VINT_BYTES + charCount * 3\<close> against the room. The first
  guard and \<open>buffered_write_string_int32\<close> are defined in \<open>Stream_Arrays\<close>.
\<close>

definition buffered_prefixed_guard :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "buffered_prefixed_guard count room = (sint (6 + of_nat count * 3 :: int32) \<le> int room)"

definition buffered_write_prefixed_string_int32 ::
  "byte \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "buffered_write_prefixed_string_int32 marker page room str =
    (if buffered_prefixed_guard (length str) room then fit_check room (marker # string_bytes str)
     else map_option ((#) marker) (slow_string page (consume page room 1) str))"

text \<open>
  \<open>RecyclerBytesStreamOutput.writeString\<close> goes to the slow path when
  \<open>charCount * 3 + vIntLength(charCount) > room\<close>, so a wrapped sum that is negative selects the fast path.
\<close>

definition recycler_slow_guard :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "recycler_slow_guard count room =
    (int room < sint (of_nat count * 3 + of_nat (java_vint_length (of_nat count)) :: int32))"

definition recycler_write_string_int32 :: "nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "recycler_write_string_int32 page room str =
    (if recycler_slow_guard (length str) room then slow_string page room str
     else fit_check room (string_bytes str))"

lemma java_vint_length_le: "java_vint_length value \<le> 5"
  by (simp add: java_vint_length_def Let_def)

lemma buffered_string_guard_agrees:
  assumes "count \<le> safe_char_count"
  shows "buffered_string_guard count room \<longleftrightarrow> 5 + count * 3 \<le> room"
proof -
  have equal: "5 + of_nat count * 3 = (of_nat (5 + count * 3) :: int32)"
    by simp
  have small: "5 + count * 3 < 2 ^ 31"
    using assms by (simp add: safe_char_count_def)
  show ?thesis
    unfolding buffered_string_guard_def equal sint_of_nat_small[OF small] by arith
qed

lemma buffered_prefixed_guard_agrees:
  assumes "count \<le> safe_char_count"
  shows "buffered_prefixed_guard count room \<longleftrightarrow> 1 + 5 + count * 3 \<le> room"
proof -
  have equal: "6 + of_nat count * 3 = (of_nat (1 + 5 + count * 3) :: int32)"
    by simp
  have small: "1 + 5 + count * 3 < 2 ^ 31"
    using assms by (simp add: safe_char_count_def)
  show ?thesis
    unfolding buffered_prefixed_guard_def equal sint_of_nat_small[OF small] by arith
qed

lemma recycler_slow_guard_agrees:
  assumes "count \<le> safe_char_count"
  shows "recycler_slow_guard count room
    \<longleftrightarrow> count * 3 + java_vint_length (of_nat count) > room"
proof -
  have equal: "(of_nat count * 3 + of_nat (java_vint_length (of_nat count)) :: int32)
      = of_nat (count * 3 + java_vint_length (of_nat count))"
    by simp
  have small: "count * 3 + java_vint_length (of_nat count) < 2 ^ 31"
    using assms java_vint_length_le[of "of_nat count"] by (simp add: safe_char_count_def)
  show ?thesis
    unfolding recycler_slow_guard_def equal sint_of_nat_small[OF small] by arith
qed

lemma buffered_write_string_int32:
  assumes "length str \<le> safe_char_count"
  shows "buffered_write_string_int32 page room str = buffered_write_string page room str"
  using buffered_string_guard_agrees[OF assms]
  by (simp add: buffered_write_string_int32_def buffered_write_string_def)

lemma buffered_write_prefixed_string_int32:
  assumes "length str \<le> safe_char_count"
  shows "buffered_write_prefixed_string_int32 marker page room str
    = buffered_write_prefixed_string marker page room str"
  using buffered_prefixed_guard_agrees[OF assms]
  by (simp add: buffered_write_prefixed_string_int32_def buffered_write_prefixed_string_def)

lemma recycler_write_string_int32:
  assumes "length str \<le> safe_char_count"
  shows "recycler_write_string_int32 page room str = recycler_write_string page room str"
  using recycler_slow_guard_agrees[OF assms]
  by (simp add: recycler_write_string_int32_def recycler_write_string_def)

text \<open>
  The limit is sharp. At one more character each guard has wrapped to a negative number, so it holds
  whatever the room is, and the fast path is taken with 1000 bytes of room for a string that needs
  far more.
\<close>

theorem buffered_write_string_limit_is_sharp:
  assumes "length str = Suc safe_char_count"
  shows "buffered_write_string_int32 page 1000 str = None"
proof -
  have guard: "buffered_string_guard (length str) 1000"
    using assms by (simp add: buffered_string_guard_def safe_char_count_def)
  have "length str \<le> length (concat (map char_utf8 str))"
    by (rule length_concat_char_utf8_ge)
  then have "\<not> length (string_bytes str) \<le> 1000"
    using assms by (simp add: string_bytes_def safe_char_count_def)
  then show ?thesis
    using guard by (simp add: buffered_write_string_int32_def fit_check_def)
qed

theorem buffered_write_prefixed_string_limit_is_sharp:
  assumes "length str = Suc safe_char_count"
  shows "buffered_write_prefixed_string_int32 marker page 1000 str = None"
proof -
  have guard: "buffered_prefixed_guard (length str) 1000"
    using assms by (simp add: buffered_prefixed_guard_def safe_char_count_def)
  have "length str \<le> length (concat (map char_utf8 str))"
    by (rule length_concat_char_utf8_ge)
  then have "\<not> length (marker # string_bytes str) \<le> 1000"
    using assms by (simp add: string_bytes_def safe_char_count_def)
  then show ?thesis
    using guard by (simp add: buffered_write_prefixed_string_int32_def fit_check_def)
qed

theorem recycler_write_string_limit_is_sharp:
  assumes "length str = Suc safe_char_count"
  shows "recycler_write_string_int32 page 1000 str = None"
proof -
  have count: "unat (of_nat (length str) :: int32) = length str"
    using assms by (intro unat_of_nat_int32) (simp add: safe_char_count_def)
  have high: "28 \<le> floor_log (length str)"
  proof -
    have "2 ^ 28 \<le> length str"
      using assms by (simp add: safe_char_count_def)
    then have "floor_log (2 ^ 28) \<le> floor_log (length str)"
      by (rule floor_log_le_iff)
    then show ?thesis
      by (subst (asm) floor_log_power)
  qed
  have vint: "java_vint_length (of_nat (length str)) = 5"
    using assms count high
    by (simp add: java_vint_length_def number_of_leading_zeros_def Let_def safe_char_count_def)
  have guard: "\<not> recycler_slow_guard (length str) 1000"
    using assms vint by (simp add: recycler_slow_guard_def safe_char_count_def)
  have "length str \<le> length (concat (map char_utf8 str))"
    by (rule length_concat_char_utf8_ge)
  then have "\<not> length (string_bytes str) \<le> 1000"
    using assms by (simp add: string_bytes_def safe_char_count_def)
  then show ?thesis
    using guard by (simp add: recycler_write_string_int32_def fit_check_def)
qed


subsection \<open>Whole operations\<close>

text \<open>
  \<open>within_int32 op\<close>: no guard of any implementation wraps for \<open>op\<close>. Only the string operations have a
  multiplying guard.
\<close>

fun within_int32 :: "write_op \<Rightarrow> bool" where
  "within_int32 (Write_String str) = (length str \<le> safe_char_count)"
| "within_int32 (Write_Optional_String (Some str)) = (length str \<le> safe_char_count)"
| "within_int32 (Write_Generic_String str) = (length str \<le> safe_char_count)"
| "within_int32 _ = True"

fun recycler_write_int32 :: "nat \<Rightarrow> nat \<Rightarrow> write_op \<Rightarrow> byte list option" where
  "recycler_write_int32 page room (Write_String str) = recycler_write_string_int32 page room str"
| "recycler_write_int32 page room (Write_Optional_String (Some str)) =
    map_option ((#) 1) (recycler_write_string_int32 page (consume page room 1) str)"
| "recycler_write_int32 page room (Write_Generic_String str) =
    map_option ((#) 0) (recycler_write_string_int32 page (consume page room 1) str)"
| "recycler_write_int32 page room op = recycler_write page room op"

fun buffered_write_int32 :: "nat \<Rightarrow> nat \<Rightarrow> write_op \<Rightarrow> byte list option" where
  "buffered_write_int32 page room (Write_String str) = buffered_write_string_int32 page room str"
| "buffered_write_int32 page room (Write_Optional_String (Some str)) =
    buffered_write_prefixed_string_int32 1 page room str"
| "buffered_write_int32 page room (Write_Generic_String str) =
    buffered_write_prefixed_string_int32 0 page room str"
| "buffered_write_int32 page room op = buffered_write page room op"

theorem recycler_write_int32_spec:
  assumes "within_int32 op"
  shows "recycler_write_int32 page room op = Some (spec_bytes op)"
proof (cases op)
  case (Write_Optional_String str')
  then show ?thesis
    using assms recycler_write_spec[of page room op] recycler_write_string_int32
    by (cases str') (auto simp: recycler_write_string)
next
  case (Write_Generic_String str)
  then show ?thesis
    using assms recycler_write_spec[of page room op] recycler_write_string_int32
    by (auto simp: recycler_write_string)
next
  case (Write_String str)
  then show ?thesis
    using assms recycler_write_spec[of page room op] recycler_write_string_int32 by auto
qed (use recycler_write_spec in simp_all)

lemma buffered_write_int32_other:
  assumes "\<not> is_string_op op"
  shows "buffered_write_int32 page room op = buffered_write page room op"
  using assms
  by (cases op) (simp_all only: buffered_write_int32.simps is_string_op.simps, simp_all)

theorem buffered_write_int32_spec:
  assumes "valid_op op" "within_int32 op"
  shows "buffered_write_int32 page room op = Some (spec_bytes op)"
proof (cases "is_string_op op")
  case True
  then show ?thesis
  proof (cases op)
    case (Write_Optional_String str')
    then show ?thesis
      using assms buffered_write_spec[of op page room] buffered_write_prefixed_string_int32
      by (cases str') auto
  next
    case (Write_Generic_String str)
    then show ?thesis
      using assms buffered_write_spec[of op page room] buffered_write_prefixed_string_int32 by auto
  next
    case (Write_String str)
    then show ?thesis
      using assms buffered_write_spec[of op page room] buffered_write_string_int32 by auto
  qed (use True in simp_all)
next
  case False
  then show ?thesis
    using assms buffered_write_int32_other buffered_write_spec by simp
qed


subsection \<open>vInt arrays\<close>

text \<open>
  \<open>BufferedStreamOutput.writeVIntArray\<close> is already modelled in \<open>int32\<close> (\<open>buffered_write_vint_array\<close>), and
  \<open>buffered_write_vint_array_spec\<close> carries the limit. This shows the limit is sharp.
\<close>

theorem buffered_write_vint_array_limit_is_sharp:
  assumes "length elements = Suc safe_vint_array_count"
  shows "buffered_write_vint_array page 1000 elements = None"
proof -
  have guard: "buffered_vint_array_guard (length elements) 1000"
    using assms by (simp add: buffered_vint_array_guard_def safe_vint_array_count_def)
  have "length elements \<le> length (concat (map vint_bytes elements))"
    by (rule length_concat_vint_bytes_ge)
  then have "\<not> length (array_length_bytes elements @ concat (map vint_bytes elements)) \<le> 1000"
    using assms by (simp add: safe_vint_array_count_def)
  then show ?thesis
    using guard by (simp add: buffered_write_vint_array_def fit_check_def)
qed


subsection \<open>Text\<close>

text \<open>
  \<open>writeText\<close> of a string computes its encoded length \<open>byteLength\<close> as an \<open>int\<close> and tests
  \<open>Integer.BYTES + byteLength <= room\<close>. The four-byte length it writes is also that \<open>int\<close>. A string with
  a byte length of 2147483644 to 2147483647 has an \<open>int\<close> sum that wraps, and above that the length
  itself wraps (so no \<open>Text\<close> that large can be written correctly, and \<open>api_valid\<close> excludes it).
\<close>

definition text_guard :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "text_guard byte_length room = (sint (4 + of_nat byte_length :: int32) \<le> int room)"

definition buffer_write_text_int32 :: "nat \<Rightarrow> nat \<Rightarrow> text_value \<Rightarrow> byte list option" where
  "buffer_write_text_int32 page room item =
    (case item of
      Text_Bytes bytes \<Rightarrow> Some (base_write_text item)
    | Text_String str \<Rightarrow>
        (if text_guard (utf8_length str) room
         then fit_check room (int_be (of_nat (utf8_length str)) @ utf8_units str)
         else
           map_option ((@) (int_be (of_nat (utf8_length str))))
             (text_slow page (consume page room 4) str)))"

fun text_within_int32 :: "text_value \<Rightarrow> bool" where
  "text_within_int32 (Text_String str) = (utf8_length str \<le> safe_text_bytes)"
| "text_within_int32 (Text_Bytes bytes) = True"

lemma text_guard_agrees:
  assumes "byte_length \<le> safe_text_bytes"
  shows "text_guard byte_length room \<longleftrightarrow> 4 + byte_length \<le> room"
proof -
  have equal: "4 + of_nat byte_length = (of_nat (4 + byte_length) :: int32)"
    by simp
  have small: "4 + byte_length < 2 ^ 31"
    using assms by (simp add: safe_text_bytes_def)
  show ?thesis
    unfolding text_guard_def equal sint_of_nat_small[OF small] by arith
qed

theorem buffer_write_text_int32_spec:
  assumes "text_within_int32 item"
  shows "buffer_write_text_int32 page room item = Some (text_spec item)"
proof (cases item)
  case (Text_Bytes bytes)
  then show ?thesis
    by (simp add: buffer_write_text_int32_def base_write_text)
next
  case (Text_String str)
  then have "buffer_write_text_int32 page room item = buffer_write_text page room item"
    using assms text_guard_agrees[of "utf8_length str" room]
    by (simp add: buffer_write_text_int32_def buffer_write_text_def)
  then show ?thesis
    by (simp add: buffer_write_text)
qed

theorem buffer_write_text_limit_is_sharp:
  assumes "utf8_length str = Suc safe_text_bytes"
  shows "buffer_write_text_int32 page 1000 (Text_String str) = None"
proof -
  have guard: "text_guard (utf8_length str) 1000"
    using assms by (simp add: text_guard_def safe_text_bytes_def)
  have "\<not> length (int_be (of_nat (utf8_length str)) @ utf8_units str) \<le> 1000"
    using assms by (simp add: length_utf8_units safe_text_bytes_def)
  then show ?thesis
    using guard by (simp add: buffer_write_text_int32_def fit_check_def)
qed

end
