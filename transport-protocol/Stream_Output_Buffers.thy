theory Stream_Output_Buffers
  imports Stream_Output "HOL-Library.Monad_Syntax"
begin

section \<open>Buffer-writing fast paths\<close>

text \<open>
  \<open>RecyclerBytesStreamOutput\<close> and \<open>BufferedStreamOutput\<close> keep a current page or buffer, and override
  the integer and string writes to encode straight into it when there is room, and otherwise to fall
  back to the base class's byte-at-a-time writes, which move on to a new page or flush. The room
  left in the current page (\<open>maxOffset - currentOffset\<close>, or \<open>endPosition - position\<close>) decides which.

  The bytes written must not depend on that decision, and a fast path must never write beyond the
  room it checked for. We model each override as a pure function of the operation and the room that
  returns the bytes it appends, or \<open>None\<close> if a write would go beyond the room. The theorems say it
  is always \<open>Some\<close> of the specification, whatever the room is. The room after a write is irrelevant
  to this, because the claim is for every room.
\<close>

definition fit_check :: "nat \<Rightarrow> byte list \<Rightarrow> byte list option" where
  "fit_check room bytes = (if length bytes \<le> room then Some bytes else None)"

lemma fit_check_some: "length bytes \<le> room \<Longrightarrow> fit_check room bytes = Some bytes"
  by (simp add: fit_check_def)

subsection \<open>Unchecked vInt lengths\<close>

text \<open>\<open>RecyclerBytesStreamOutput.vIntLength\<close> works the length of a vInt out from its leading zeros.\<close>

definition java_vint_length :: "int32 \<Rightarrow> nat" where
  "java_vint_length value =
    (let leading_zeros = number_of_leading_zeros value in
      if 25 \<le> leading_zeros then 1
      else if 18 \<le> leading_zeros then 2
      else if 11 \<le> leading_zeros then 3
      else if 4 \<le> leading_zeros then 4
      else 5)"

lemma vint_length_thresholds:
  assumes "highest_bit < 32"
  shows "Suc (highest_bit div 7) =
    (let leading_zeros = 32 - Suc highest_bit in
      if 25 \<le> leading_zeros then 1
      else if 18 \<le> leading_zeros then 2
      else if 11 \<le> leading_zeros then 3
      else if 4 \<le> leading_zeros then 4
      else 5)"
proof -
  have group: "highest_bit div 7 = quotient" if "7 * quotient \<le> highest_bit" "highest_bit < 7 * quotient + 7"
    for quotient
    using that by (intro div_nat_eqI) simp_all
  consider "highest_bit \<le> 6" | "7 \<le> highest_bit" "highest_bit \<le> 13"
    | "14 \<le> highest_bit" "highest_bit \<le> 20" | "21 \<le> highest_bit" "highest_bit \<le> 27"
    | "28 \<le> highest_bit"
    by linarith
  then show ?thesis
  proof cases
    case 1
    then show ?thesis
      using group[of 0] by (simp add: Let_def)
  next
    case 2
    then show ?thesis
      using group[of 1] by (simp add: Let_def) arith
  next
    case 3
    then show ?thesis
      using group[of 2] by (simp add: Let_def) arith
  next
    case 4
    then show ?thesis
      using group[of 3] by (simp add: Let_def) arith
  next
    case 5
    then show ?thesis
      using group[of 4] assms by (simp add: Let_def)
  qed
qed

lemma vint_bytes_small:
  assumes "unat value < 128"
  shows "vint_bytes value = [ucast value]"
proof -
  have "value AND NOT 0x7F = 0"
    using assms by (simp only: mask_zero_iff)
  then have zero: "value AND - 128 = 0"
    by simp
  show ?thesis
    unfolding vint_bytes_def using zero by (subst vint_loop.simps) simp
qed

lemma java_vint_length: "java_vint_length value = length (vint_bytes value)"
proof (cases "value = 0")
  case True
  then show ?thesis
    using vint_bytes_small[of "value"] by (simp add: java_vint_length_def number_of_leading_zeros_def)
next
  case False
  have "floor_log (max (unat value) 1) < 32"
    by (rule floor_log_less) (use unat_less_power[of "value"] in simp_all)
  moreover have "unat value \<noteq> 0"
    using False by (simp add: unat_eq_zero)
  ultimately show ?thesis
    using vint_length_thresholds[of "floor_log (unat value)"] False
    by (simp add: java_vint_length_def number_of_leading_zeros_def vint_bytes_def
        length_vint_loop del: vint_loop.simps)
qed

subsection \<open>Characters written when the current page is nearly full\<close>

text \<open>
  \<open>writeStringWithBoundsChecks\<close> encodes a character straight into the page if at least three bytes
  (the most a character needs) remain, and otherwise one byte at a time, which may spill onto the
  next page. \<open>consume\<close> is the room after writing some bytes one at a time to pages of a given size.
\<close>

fun consume :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "consume page room 0 = room"
| "consume page room (Suc count) = consume page (if room = 0 then page - 1 else room - 1) count"

fun slow_chars :: "nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "slow_chars page room [] = Some []"
| "slow_chars page room (char # rest) =
    (let bytes = char_utf8 char in
      if 3 \<le> room
      then do {
        written \<leftarrow> fit_check room bytes;
        later \<leftarrow> slow_chars page (room - length bytes) rest;
        Some (written @ later) }
      else map_option ((@) bytes) (slow_chars page (consume page room (length bytes)) rest))"

lemma slow_chars:
  "slow_chars page room str = Some (concat (map char_utf8 str))"
proof (induction str arbitrary: room)
  case Nil
  then show ?case
    by simp
next
  case (Cons char rest)
  have "length (char_utf8 char) \<le> 3"
    by (rule length_char_utf8_le)
  then show ?case
    using Cons.IH by (auto simp: Let_def fit_check_def)
qed

text \<open>
  The string written when it is too long to check up front: the vInt length, then the characters.
\<close>

definition slow_string :: "nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "slow_string page room str =
    map_option ((@) (vint_bytes (of_nat (length str))))
      (slow_chars page (consume page room (length (vint_bytes (of_nat (length str))))) str)"

lemma slow_string: "slow_string page room str = Some (string_bytes str)"
  by (simp add: slow_string_def slow_chars string_bytes_def)

subsection \<open>RecyclerBytesStreamOutput\<close>

text \<open>
  The page size is \<open>page\<close>. The overrides of \<open>writeInt\<close> and friends write directly into the page
  when four (or eight) bytes remain. \<open>writeVInt\<close> writes a value below 128 as one byte and otherwise
  directly into the page unless the page might be too short for it. \<open>writeString\<close> writes directly
  when the worst-case length fits.
\<close>

definition recycler_write_vint :: "nat \<Rightarrow> int32 \<Rightarrow> byte list option" where
  "recycler_write_vint room value =
    (if value AND NOT 0x7F = 0 then Some [ucast value]
     else if 5 > room \<and> java_vint_length value > room then Some (vint_bytes value)
     else fit_check room (vint_bytes value))"

definition recycler_write_string :: "nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "recycler_write_string page room str =
    (if length str * 3 + java_vint_length (of_nat (length str)) > room
     then slow_string page room str
     else fit_check room (string_bytes str))"

fun recycler_write :: "nat \<Rightarrow> nat \<Rightarrow> write_op \<Rightarrow> byte list option" where
  "recycler_write page room (Write_Byte byte) = Some [byte]"
| "recycler_write page room (Write_Bytes bytes) = Some bytes"
| "recycler_write page room (Write_Short value) = Some (short_be value)"
| "recycler_write page room (Write_Int value) =
    (if 4 > room then Some (int_be value) else fit_check room (int_be value))"
| "recycler_write page room (Write_Int_LE value) =
    (if 4 > room then Some (int_le value) else fit_check room (int_le value))"
| "recycler_write page room (Write_Long value) =
    (if 8 > room then Some (long_be value) else fit_check room (long_be value))"
| "recycler_write page room (Write_Long_LE value) =
    (if 8 > room then Some (long_le value) else fit_check room (long_le value))"
| "recycler_write page room (Write_VInt value) = recycler_write_vint room value"
| "recycler_write page room (Write_VLong value) = Some (vlong_bytes value)"
| "recycler_write page room (Write_ZLong value) = Some (zlong_bytes value)"
| "recycler_write page room (Write_String str) = recycler_write_string page room str"
| "recycler_write page room (Write_Optional_String None) = Some [0]"
| "recycler_write page room (Write_Optional_String (Some str)) =
    map_option ((#) 1) (recycler_write_string page (consume page room 1) str)"
| "recycler_write page room (Write_Generic_String str) =
    map_option ((#) 0) (recycler_write_string page (consume page room 1) str)"

lemma recycler_write_vint:
  "recycler_write_vint room value = Some (vint_bytes value)"
proof (cases "unat value < 128")
  case True
  then have "value AND NOT 0x7F = 0"
    by (simp only: mask_zero_iff)
  then have zero: "value AND - 128 = 0"
    by simp
  show ?thesis
    using zero vint_bytes_small[OF True] by (simp add: recycler_write_vint_def)
next
  case False
  have "value AND NOT 0x7F \<noteq> 0"
    using False by (simp only: mask_zero_iff) simp
  then have nonzero: "value AND - 128 \<noteq> 0"
    by simp
  show ?thesis
    using nonzero length_vint_bytes_le[of "value"]
    by (cases "5 > room \<and> java_vint_length value > room")
      (auto simp add: recycler_write_vint_def java_vint_length fit_check_def)
qed

lemma recycler_write_string:
  "recycler_write_string page room str = Some (string_bytes str)"
proof -
  have "length (string_bytes str) \<le> length (vint_bytes (of_nat (length str))) + 3 * length str"
    by (simp add: string_bytes_def length_concat_char_utf8_le)
  then show ?thesis
    by (simp add: recycler_write_string_def slow_string java_vint_length fit_check_def)
qed

theorem recycler_write_spec:
  "recycler_write page room op = Some (spec_bytes op)"
proof (cases op)
  case (Write_Int input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Int_LE input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Long input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Long_LE input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Optional_String str)
  then show ?thesis
    by (cases str) (simp_all add: recycler_write_string string_bytes_def)
qed (simp_all add: recycler_write_vint recycler_write_string)

subsection \<open>BufferedStreamOutput\<close>

text \<open>
  The buffer is \<open>capacity\<close> bytes, and writing a byte to a full buffer flushes it. The overrides write
  directly into the buffer when enough room remains: \<open>MAX_VINT_BYTES\<close> (5), \<open>MAX_VLONG_BYTES\<close> (9) and
  \<open>MAX_ZLONG_BYTES\<close> (10) for the varints, which is why those bounds matter. That the vLong bound is
  9 and not 10 relies on \<open>writeVLong\<close> rejecting negative values.
\<close>

lemma leading_zeros_small:
  "25 \<le> number_of_leading_zeros (value :: int32) \<longleftrightarrow> unat value < 128"
proof (cases "value = 0")
  case True
  then show ?thesis
    by (simp add: number_of_leading_zeros_def)
next
  case False
  then have positive: "0 < unat value"
    by (simp add: unat_gt_0)
  have bound: "floor_log (unat value) < 32"
    using floor_log_less[of "unat value" 32] unat_less_power[of "value"] by simp
  show ?thesis
  proof
    assume "25 \<le> number_of_leading_zeros value"
    then have "floor_log (unat value) \<le> 6"
      using False bound by (simp add: number_of_leading_zeros_def)
    then have "2 ^ floor_log (unat value) \<le> (2 :: nat) ^ 6"
      by (rule power_increasing) simp
    moreover have "unat value < 2 * 2 ^ floor_log (unat value)"
      by (rule floor_log_exp2_gt)
    ultimately show "unat value < 128"
      by simp
  next
    assume "unat value < 128"
    then have "floor_log (unat value) < 7"
      using floor_log_varint_small[of "unat value"] positive by simp
    then show "25 \<le> number_of_leading_zeros value"
      using False bound by (simp add: number_of_leading_zeros_def)
  qed
qed

definition buffered_write_vint :: "nat \<Rightarrow> int32 \<Rightarrow> byte list option" where
  "buffered_write_vint room value =
    (if 25 \<le> number_of_leading_zeros value then Some [ucast value]
     else if 5 \<le> room then fit_check room (vint_bytes value)
     else Some (vint_bytes value))"

definition buffered_write_string :: "nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "buffered_write_string page room str =
    (if 5 + length str * 3 \<le> room then fit_check room (string_bytes str)
     else slow_string page room str)"

definition buffered_write_prefixed_string ::
  "byte \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> java_string \<Rightarrow> byte list option" where
  "buffered_write_prefixed_string marker page room str =
    (if 1 + 5 + length str * 3 \<le> room then fit_check room (marker # string_bytes str)
     else map_option ((#) marker) (slow_string page (consume page room 1) str))"

fun buffered_write :: "nat \<Rightarrow> nat \<Rightarrow> write_op \<Rightarrow> byte list option" where
  "buffered_write page room (Write_Byte byte) = Some [byte]"
| "buffered_write page room (Write_Bytes bytes) = Some bytes"
| "buffered_write page room (Write_Short value) =
    (if 2 \<le> room then fit_check room (short_be value) else Some (short_be value))"
| "buffered_write page room (Write_Int value) =
    (if 4 \<le> room then fit_check room (int_be value) else Some (int_be value))"
| "buffered_write page room (Write_Int_LE value) =
    (if 4 \<le> room then fit_check room (int_le value) else Some (int_le value))"
| "buffered_write page room (Write_Long value) =
    (if 8 \<le> room then fit_check room (long_be value) else Some (long_be value))"
| "buffered_write page room (Write_Long_LE value) =
    (if 8 \<le> room then fit_check room (long_le value) else Some (long_le value))"
| "buffered_write page room (Write_VInt value) = buffered_write_vint room value"
| "buffered_write page room (Write_VLong value) =
    (if 9 \<le> room then fit_check room (vlong_bytes value) else Some (vlong_bytes value))"
| "buffered_write page room (Write_ZLong value) =
    (if 10 \<le> room then fit_check room (zlong_bytes value) else Some (zlong_bytes value))"
| "buffered_write page room (Write_String str) = buffered_write_string page room str"
| "buffered_write page room (Write_Optional_String None) = Some [0]"
| "buffered_write page room (Write_Optional_String (Some str)) =
    buffered_write_prefixed_string 1 page room str"
| "buffered_write page room (Write_Generic_String str) =
    buffered_write_prefixed_string 0 page room str"

lemma buffered_write_vint: "buffered_write_vint room value = Some (vint_bytes value)"
proof (cases "unat value < 128")
  case True
  then show ?thesis
    using vint_bytes_small leading_zeros_small by (simp add: buffered_write_vint_def)
next
  case False
  then have "\<not> 25 \<le> number_of_leading_zeros value"
    using leading_zeros_small by simp
  with length_vint_bytes_le[of "value"] show ?thesis
    by (auto simp: buffered_write_vint_def fit_check_def)
qed

lemma buffered_write_string:
  "buffered_write_string page room str = Some (string_bytes str)"
proof -
  have "length (string_bytes str) \<le> 5 + 3 * length str"
    by (rule length_string_bytes_le)
  then show ?thesis
    by (auto simp: buffered_write_string_def slow_string fit_check_def)
qed

lemma buffered_write_prefixed_string:
  "buffered_write_prefixed_string marker page room str = Some (marker # string_bytes str)"
proof -
  have "length (string_bytes str) \<le> 5 + 3 * length str"
    by (rule length_string_bytes_le)
  then show ?thesis
    by (auto simp: buffered_write_prefixed_string_def slow_string fit_check_def)
qed

theorem buffered_write_spec:
  assumes "valid_op op"
  shows "buffered_write page room op = Some (spec_bytes op)"
proof (cases op)
  case (Write_Short input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Int input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Int_LE input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Long input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_Long_LE input)
  then show ?thesis
    by (simp add: fit_check_def)
next
  case (Write_VLong input)
  with assms show ?thesis
    using length_vlong_bytes_nonneg_le[of input] by (simp add: fit_check_def)
next
  case (Write_ZLong input)
  then show ?thesis
    using length_zlong_bytes_le[of input] by (simp add: fit_check_def)
next
  case (Write_Optional_String str)
  then show ?thesis
    by (cases str) (simp_all add: buffered_write_prefixed_string)
qed (simp_all add: buffered_write_vint buffered_write_string buffered_write_prefixed_string)

end
