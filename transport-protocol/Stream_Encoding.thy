theory Stream_Encoding
  imports "HOL-Library.Word" "HOL-Library.Discrete_Functions"
begin

unbundle bit_operations_syntax

section \<open>Wire encodings of the primitive types\<close>

text \<open>
  The byte-level formats that \<open>StreamOutput\<close> writes and \<open>StreamInput\<close> reads. These are the
  specification that every implementation of the two classes is measured against. They are written
  as pure functions between Java values and lists of bytes, with no stream state involved.

  Java's fixed-width integer types are modelled by machine words of the same width. A Java \<open>char\<close>
  is a 16-bit unit of UTF-16, and a Java \<open>String\<close> is a list of them, so that unpaired surrogates,
  which Java strings can hold, are representable.
\<close>

type_synonym byte = "8 word"
type_synonym char16 = "16 word"
type_synonym int32 = "32 word"
type_synonym int64 = "64 word"
type_synonym java_string = "char16 list"

subsection \<open>Fixed-width integers\<close>

text \<open>\<open>ByteUtils.writeShortBE\<close>, \<open>writeIntBE\<close>, \<open>writeIntLE\<close>, \<open>writeLongBE\<close>, \<open>writeLongLE\<close>.\<close>

definition short_be :: "char16 \<Rightarrow> byte list" where
  "short_be value = [ucast (drop_bit 8 value), ucast value]"

definition int_be :: "int32 \<Rightarrow> byte list" where
  "int_be value = [ucast (drop_bit 24 value), ucast (drop_bit 16 value), ucast (drop_bit 8 value), ucast value]"

definition int_le :: "int32 \<Rightarrow> byte list" where
  "int_le value = rev (int_be value)"

definition long_be :: "int64 \<Rightarrow> byte list" where
  "long_be value =
    [ucast (drop_bit 56 value), ucast (drop_bit 48 value), ucast (drop_bit 40 value), ucast (drop_bit 32 value),
     ucast (drop_bit 24 value), ucast (drop_bit 16 value), ucast (drop_bit 8 value), ucast value]"

definition long_le :: "int64 \<Rightarrow> byte list" where
  "long_le value = rev (long_be value)"

definition short_of_bytes_be :: "byte \<Rightarrow> byte \<Rightarrow> char16" where
  "short_of_bytes_be b1 b0 = (push_bit 8 (ucast b1)) OR ucast b0"

definition int_of_bytes_be :: "byte \<Rightarrow> byte \<Rightarrow> byte \<Rightarrow> byte \<Rightarrow> int32" where
  "int_of_bytes_be b3 b2 b1 b0 = (push_bit 24 (ucast b3)) OR (push_bit 16 (ucast b2)) OR (push_bit 8 (ucast b1)) OR ucast b0"

definition long_of_bytes_be :: "byte list \<Rightarrow> int64" where
  "long_of_bytes_be bytes = foldl (\<lambda>acc b. push_bit 8 acc OR ucast b) 0 bytes"

lemma length_short_be [simp]: "length (short_be value) = 2"
  by (simp add: short_be_def)

lemma length_int_be [simp]: "length (int_be value) = 4"
  by (simp add: int_be_def)

lemma length_int_le [simp]: "length (int_le value) = 4"
  by (simp add: int_le_def)

lemma length_long_be [simp]: "length (long_be value) = 8"
  by (simp add: long_be_def)

lemma length_long_le [simp]: "length (long_le value) = 8"
  by (simp add: long_le_def)

subsection \<open>Variable-length integers\<close>

text \<open>
  \<open>writeVInt\<close>, \<open>writeVLong\<close> and \<open>writeZLong\<close> all write the unsigned value in groups of seven bits,
  least significant group first, with the top bit of each byte set when more groups follow. The Java
  loops test \<open>(i & ~0x7F) != 0\<close> and shift right by seven, as these functions do. Every
  implementation of \<open>StreamOutput\<close> that writes varints into a buffer uses this loop (directly, or via
  \<open>StreamOutputHelper.putMultiByteVInt\<close>), so it is the specification.
\<close>

lemma and_not_mask7: "value AND NOT (mask 7) = push_bit 7 (drop_bit 7 (value :: 'a::len word))"
  by (intro bit_word_eqI) (auto simp: bit_simps bit_and_iff bit_not_iff bit_mask_iff)

lemma and_not_127: "value AND NOT 0x7F = push_bit 7 (drop_bit 7 (value :: 'a::len word))"
proof -
  have eq: "(0x7F :: 'a word) = mask 7"
    by (simp add: mask_eq_exp_minus_1)
  show ?thesis
    by (subst eq) (rule and_not_mask7)
qed

lemma unat_drop_bit_7: "unat (drop_bit 7 (value :: 'a::len word)) = unat value div 128"
  by (subst unat_drop_bit_eq) (simp add: drop_bit_eq_div)

lemma nat_div_128_zero: "(number :: nat) div 128 = 0 \<longleftrightarrow> number < 128"
  by arith

lemma mask_zero_iff: "(value :: 'a::len word) AND NOT 0x7F = 0 \<longleftrightarrow> unat value < 128"
proof -
  have "value AND NOT 0x7F = 0 \<longleftrightarrow> drop_bit 7 value = 0"
  proof
    assume zero: "value AND NOT 0x7F = 0"
    have mask_eq: "(0x7F :: 'a word) = mask 7"
      by (simp add: mask_eq_exp_minus_1)
    show "drop_bit 7 value = 0"
    proof (rule bit_word_eqI)
      fix n
      assume "n < LENGTH('a)"
      have "\<not> bit (value AND NOT (mask 7)) (n + 7)"
        using zero mask_eq by simp
      then have "\<not> bit value (n + 7)"
        by (auto simp: bit_and_iff bit_not_iff bit_mask_iff dest: bit_imp_le_length)
      then show "bit (drop_bit 7 value) n = bit (0 :: 'a word) n"
        by (simp add: bit_drop_bit_eq ac_simps)
    qed
  next
    assume "drop_bit 7 value = 0"
    then show "value AND NOT 0x7F = 0"
      by (simp only: and_not_127) simp
  qed
  also have "\<dots> \<longleftrightarrow> unat (drop_bit 7 value) = 0"
    by (simp add: unat_eq_zero)
  also have "\<dots> \<longleftrightarrow> unat value < 128"
    by (simp add: unat_drop_bit_7 nat_div_128_zero)
  finally show ?thesis .
qed


lemma drop_bit_7_less:
  assumes "(value :: 'a::len word) AND NOT 0x7F \<noteq> 0"
  shows "unat (drop_bit 7 value) < unat value"
proof -
  have "\<not> unat value < 128"
    using assms by (simp add: mask_zero_iff [symmetric])
  then have "128 \<le> unat value"
    by simp
  then show ?thesis
    by (simp add: unat_drop_bit_7)
qed

function vint_loop :: "int32 \<Rightarrow> byte list" where
  "vint_loop value =
    (if value AND NOT 0x7F \<noteq> 0 then ucast (value AND 0x7F OR 0x80) # vint_loop (drop_bit 7 value)
     else [ucast value])"
  by pat_completeness auto
termination
  by (relation "measure unat") (auto intro: drop_bit_7_less)

function vlong_loop :: "int64 \<Rightarrow> byte list" where
  "vlong_loop value =
    (if value AND NOT 0x7F \<noteq> 0 then ucast (value AND 0x7F OR 0x80) # vlong_loop (drop_bit 7 value)
     else [ucast value])"
  by pat_completeness auto
termination
  by (relation "measure unat") (auto intro: drop_bit_7_less)

definition vint_bytes :: "int32 \<Rightarrow> byte list" where
  "vint_bytes value = vint_loop value"

definition vlong_bytes :: "int64 \<Rightarrow> byte list" where
  "vlong_bytes value = vlong_loop value"

definition zigzag_encode :: "int64 \<Rightarrow> int64" where
  "zigzag_encode value = push_bit 1 value XOR signed_drop_bit 63 value"

definition zlong_bytes :: "int64 \<Rightarrow> byte list" where
  "zlong_bytes value = vlong_loop (zigzag_encode value)"

subsubsection \<open>Lengths\<close>

text \<open>
  A varint takes one byte per seven bits of the value, and at least one. The Java code relies on
  this to size its buffers and, in \<open>CountingStreamOutput\<close>, to count bytes without writing them.
\<close>

lemma floor_log_div_power: "floor_log (number div 2 ^ k) = floor_log number - k"
proof (induction k arbitrary: number)
  case 0
  then show ?case by simp
next
  case (Suc k)
  have "number div 2 ^ Suc k = (number div 2) div 2 ^ k"
    by (simp only: power_Suc div_mult2_eq)
  then show ?case
    using Suc.IH[of "number div 2"] by simp
qed

lemma floor_log_varint_small:
  assumes "number < 128"
  shows "floor_log (max number 1) div 7 = 0"
proof -
  have "floor_log (max number 1) \<le> floor_log 127"
    using assms by (intro floor_log_le_iff) simp
  moreover have "floor_log (127 :: nat) = 6"
    by (simp add: floor_log_rec)
  ultimately show ?thesis
    by simp
qed

lemma floor_log_varint_step:
  assumes "128 \<le> number"
  shows "Suc (floor_log (max (number div 128) 1) div 7) = floor_log (max number 1) div 7"
proof -
  have "floor_log (128 :: nat) \<le> floor_log number"
    using assms by (intro floor_log_le_iff)
  moreover have "floor_log (128 :: nat) = 7"
    using floor_log_power[of 7] by simp
  ultimately have seven: "7 \<le> floor_log number"
    by simp
  have "1 \<le> number div 128"
    using assms by simp
  then have "floor_log (max (number div 128) 1) = floor_log number - 7"
    using floor_log_div_power[of number 7] by simp
  with seven assms show ?thesis
    by simp
qed

lemma length_vint_loop: "length (vint_loop value) = Suc (floor_log (max (unat value) 1) div 7)"
proof (induction rule: vint_loop.induct)
  case (1 input)
  show ?case
  proof (cases "unat input < 128")
    case True
    then have "input AND NOT 0x7F = 0"
      by (simp only: mask_zero_iff)
    then have zero: "input AND - 128 = 0"
      by simp
    have "length (vint_loop input) = 1"
      using zero by (subst vint_loop.simps) simp
    then show ?thesis
      using True floor_log_varint_small by simp
  next
    case False
    then have condition: "input AND NOT 0x7F \<noteq> 0"
      using False by (simp only: mask_zero_iff)
    then have nonzero: "input AND - 128 \<noteq> 0"
      by simp
    have recursion: "length (vint_loop input) = Suc (length (vint_loop (drop_bit 7 input)))"
      using nonzero by (subst vint_loop.simps) (simp del: vint_loop.simps)
    have hypothesis:
      "length (vint_loop (drop_bit 7 input)) = Suc (floor_log (max (unat input div 128) 1) div 7)"
      using 1[OF condition] by (simp only: unat_drop_bit_7)
    have "128 \<le> unat input"
      using False by simp
    then have step:
      "Suc (floor_log (max (unat input div 128) 1) div 7) = floor_log (max (unat input) 1) div 7"
      by (rule floor_log_varint_step)
    show ?thesis
      unfolding recursion hypothesis using step by simp
  qed
qed

lemma length_vlong_loop: "length (vlong_loop value) = Suc (floor_log (max (unat value) 1) div 7)"
proof (induction rule: vlong_loop.induct)
  case (1 input)
  show ?case
  proof (cases "unat input < 128")
    case True
    then have "input AND NOT 0x7F = 0"
      by (simp only: mask_zero_iff)
    then have zero: "input AND - 128 = 0"
      by simp
    have "length (vlong_loop input) = 1"
      using zero by (subst vlong_loop.simps) simp
    then show ?thesis
      using True floor_log_varint_small by simp
  next
    case False
    then have condition: "input AND NOT 0x7F \<noteq> 0"
      using False by (simp only: mask_zero_iff)
    then have nonzero: "input AND - 128 \<noteq> 0"
      by simp
    have recursion: "length (vlong_loop input) = Suc (length (vlong_loop (drop_bit 7 input)))"
      using nonzero by (subst vlong_loop.simps) (simp del: vlong_loop.simps)
    have hypothesis:
      "length (vlong_loop (drop_bit 7 input)) = Suc (floor_log (max (unat input div 128) 1) div 7)"
      using 1[OF condition] by (simp only: unat_drop_bit_7)
    have "128 \<le> unat input"
      using False by simp
    then have step:
      "Suc (floor_log (max (unat input div 128) 1) div 7) = floor_log (max (unat input) 1) div 7"
      by (rule floor_log_varint_step)
    show ?thesis
      unfolding recursion hypothesis using step by simp
  qed
qed

lemma floor_log_less:
  assumes "number < 2 ^ bits" "0 < bits"
  shows "floor_log number < bits"
proof (cases "number = 0")
  case True
  with assms show ?thesis
    by simp
next
  case False
  show ?thesis
  proof (rule ccontr)
    assume "\<not> floor_log number < bits"
    then have "2 ^ bits \<le> (2 :: nat) ^ floor_log number"
      by (simp add: power_increasing_iff)
    also have "\<dots> \<le> number"
      using False by (intro floor_log_exp2_le) simp
    finally show False
      using assms by simp
  qed
qed

text \<open>
  So a vInt takes at most 5 bytes, a vLong of a non-negative value at most 9, and a vLong of an
  arbitrary 64-bit value, as written by \<open>writeZLong\<close>, at most 10. These are the buffer-space
  checks (\<open>MAX_VINT_BYTES\<close>, \<open>MAX_VLONG_BYTES\<close>, \<open>MAX_ZLONG_BYTES\<close>) in \<open>BufferedStreamOutput\<close>.
\<close>

lemma unat_less_power: "unat (word :: 'a::len word) < 2 ^ LENGTH('a)"
  by simp

lemma length_vint_bytes_le: "length (vint_bytes input) \<le> 5"
proof -
  have "floor_log (max (unat input) 1) < 32"
    by (rule floor_log_less) (use unat_less_power[of input] in simp_all)
  then show ?thesis
    unfolding vint_bytes_def length_vint_loop by linarith
qed

lemma length_vlong_bytes_le_ten: "length (vlong_bytes input) \<le> 10"
proof -
  have "floor_log (max (unat input) 1) < 64"
    by (rule floor_log_less) (use unat_less_power[of input] in simp_all)
  then show ?thesis
    unfolding vlong_bytes_def length_vlong_loop by linarith
qed

lemma unat_less_2p63:
  assumes "\<not> bit (input :: int64) 63"
  shows "unat input < 2 ^ 63"
proof -
  have "drop_bit 63 input = 0"
  proof (rule bit_word_eqI)
    fix n
    assume "n < LENGTH(64)"
    show "bit (drop_bit 63 input) n = bit (0 :: int64) n"
    proof (cases "n = 0")
      case True
      with assms show ?thesis
        by (simp add: bit_drop_bit_eq)
    next
      case False
      then have "\<not> bit input (n + 63)"
        using bit_imp_le_length[of input "n + 63"] by auto
      then show ?thesis
        by (simp add: bit_drop_bit_eq ac_simps)
    qed
  qed
  then have "unat input div 2 ^ 63 = 0"
    using unat_drop_bit_eq[of 63 input] by (simp add: drop_bit_eq_div)
  then show ?thesis
    by (simp add: div_eq_0_iff)
qed

lemma length_vlong_bytes_nonneg_le:
  assumes "\<not> bit input 63"
  shows "length (vlong_bytes input) \<le> 9"
proof -
  have "floor_log (max (unat input) 1) < 63"
    by (rule floor_log_less) (use unat_less_2p63[OF assms] in simp_all)
  then show ?thesis
    unfolding vlong_bytes_def length_vlong_loop by linarith
qed

lemma length_zlong_bytes_le: "length (zlong_bytes input) \<le> 10"
  unfolding zlong_bytes_def vlong_bytes_def[symmetric] by (rule length_vlong_bytes_le_ten)

subsection \<open>Leading zeros, as used for counting\<close>

text \<open>
  \<open>CountingStreamOutput\<close> computes the length of a varint arithmetically from
  \<open>Integer.numberOfLeadingZeros\<close> and \<open>Long.numberOfLeadingZeros\<close> instead of writing it.
\<close>

definition number_of_leading_zeros :: "'a::len word \<Rightarrow> nat" where
  "number_of_leading_zeros word =
    LENGTH('a) - (if word = 0 then 0 else Suc (floor_log (unat word)))"

lemma unat_or_one_div_two: "unat (word OR 1) div 2 = unat word div 2"
proof -
  have "drop_bit 1 (word OR 1) = drop_bit 1 word"
    by (simp add: drop_bit_or)
  then have "unat (drop_bit 1 (word OR 1)) = unat (drop_bit 1 word)"
    by simp
  then show ?thesis
    by (simp only: unat_drop_bit_eq) (simp add: drop_bit_eq_div)
qed

lemma div_two_ge_two: "(first :: nat) div 2 = second div 2 \<Longrightarrow> 2 \<le> second \<Longrightarrow> 2 \<le> first"
  by arith

lemma floor_log_or_one:
  "floor_log (unat (word OR 1)) = floor_log (max (unat word) 1)"
proof (cases "unat word < 2")
  case True
  then have "unat word = 0 \<or> unat word = 1"
    by linarith
  then show ?thesis
  proof
    assume "unat word = 0"
    then have "word = 0"
      by (simp add: unat_eq_zero)
    then show ?thesis
      by simp
  next
    assume "unat word = 1"
    then have "word = 1"
      by (subst word_unat_eq_iff) simp
    then show ?thesis
      by simp
  qed
next
  case False
  then have "2 \<le> unat word"
    by simp
  moreover have "2 \<le> unat (word OR 1)"
    using unat_or_one_div_two[of word] div_two_ge_two[of "unat (word OR 1)" "unat word"] False by simp
  ultimately show ?thesis
  proof -
    assume large: "2 \<le> unat word" "2 \<le> unat (word OR 1)"
    have "floor_log (unat (word OR 1)) = Suc (floor_log (unat (word OR 1) div 2))"
      using large(2) by (rule floor_log_rec)
    also have "\<dots> = Suc (floor_log (unat word div 2))"
      by (simp only: unat_or_one_div_two)
    also have "\<dots> = floor_log (unat word)"
      using large(1) by (simp only: floor_log_rec[symmetric])
    also have "\<dots> = floor_log (max (unat word) 1)"
      using large(1) by simp
    finally show ?thesis .
  qed
qed

lemma or_one_nonzero: "(word :: 'a::len word) OR 1 \<noteq> 0"
proof
  assume "word OR 1 = 0"
  then have "bit (word OR 1) 0 = bit (0 :: 'a word) 0"
    by simp
  then show False
    by (simp add: bit_or_iff bit_1_iff)
qed

lemma counting_arithmetic:
  assumes "highest_bit < width"
  shows "(width + 6 - (width - Suc highest_bit)) div 7 = Suc (highest_bit div 7)"
proof -
  have "width + 6 - (width - Suc highest_bit) = highest_bit + 7"
    using assms by arith
  then show ?thesis
    by simp
qed

lemma counting_vint:
  "(38 - number_of_leading_zeros (word OR 1)) div 7 = length (vint_bytes (word :: int32))"
proof -
  have "floor_log (max (unat word) 1) < 32"
    by (rule floor_log_less) (use unat_less_power[of word] in simp_all)
  then have "(32 + 6 - (32 - Suc (floor_log (max (unat word) 1)))) div 7
      = Suc (floor_log (max (unat word) 1) div 7)"
    by (rule counting_arithmetic)
  moreover have "word OR 1 \<noteq> 0"
    by (rule or_one_nonzero)
  ultimately show ?thesis
    unfolding number_of_leading_zeros_def vint_bytes_def length_vint_loop floor_log_or_one[symmetric]
    by simp
qed

lemma counting_vlong:
  "(70 - number_of_leading_zeros (word OR 1)) div 7 = length (vlong_bytes (word :: int64))"
proof -
  have "floor_log (max (unat word) 1) < 64"
    by (rule floor_log_less) (use unat_less_power[of word] in simp_all)
  then have "(64 + 6 - (64 - Suc (floor_log (max (unat word) 1)))) div 7
      = Suc (floor_log (max (unat word) 1) div 7)"
    by (rule counting_arithmetic)
  moreover have "word OR 1 \<noteq> 0"
    by (rule or_one_nonzero)
  ultimately show ?thesis
    unfolding number_of_leading_zeros_def vlong_bytes_def length_vlong_loop floor_log_or_one[symmetric]
    by simp
qed

subsection \<open>Strings\<close>

text \<open>
  \<open>writeString\<close> writes the number of UTF-16 code units as a vInt, then each unit on its own as
  one, two or three bytes of UTF-8. A surrogate pair is therefore written as two three-byte
  sequences, which is not valid UTF-8 (it is CESU-8), and an unpaired surrogate is written as is.
\<close>

definition char_utf8 :: "char16 \<Rightarrow> byte list" where
  "char_utf8 char =
    (if char \<le> 0x7F then [ucast char]
     else if 0x7FF < char then
       [ucast (0xE0 OR (drop_bit 12 char AND 0x0F)),
        ucast (0x80 OR (drop_bit 6 char AND 0x3F)),
        ucast (0x80 OR (char AND 0x3F))]
     else [ucast (0xC0 OR (drop_bit 6 char AND 0x1F)), ucast (0x80 OR (char AND 0x3F))])"

definition string_bytes :: "java_string \<Rightarrow> byte list" where
  "string_bytes str = vint_bytes (of_nat (length str)) @ concat (map char_utf8 str)"

lemma length_char_utf8:
  "length (char_utf8 char) = (if char \<le> 0x7F then 1 else if 0x7FF < char then 3 else 2)"
  by (simp add: char_utf8_def)

lemma length_char_utf8_le: "length (char_utf8 char) \<le> 3"
  by (simp add: length_char_utf8)

lemma length_concat_char_utf8_le: "length (concat (map char_utf8 str)) \<le> 3 * length str"
  by (induction str) (auto simp: length_char_utf8_le add_le_mono)

lemma length_string_bytes_le: "length (string_bytes str) \<le> 5 + 3 * length str"
  unfolding string_bytes_def
  using length_vint_bytes_le[of "of_nat (length str)"] length_concat_char_utf8_le[of str] by simp

end
