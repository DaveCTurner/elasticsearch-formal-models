theory Stream_Char_Bits
  imports Stream_Encoding
begin

unbundle bit_operations_syntax

section \<open>Bitwise facts about the UTF-8 encoding of one character\<close>

text \<open>
  The encoder (\<open>char_utf8\<close>) and the two decoders that read its output (\<open>doReadString\<close> and the
  fast path's scan) are written with shifts, masks and ors. The facts here relate them position by
  position: each equation between words is proved by comparing every bit, which for a byte or a
  16-bit character means a handful of positions. The bits of a numeric literal at a given position
  are computed by \<open>simp\<close>.
\<close>

definition is_surrogate :: "char16 \<Rightarrow> bool" where
  "is_surrogate char \<longleftrightarrow> 0xD800 \<le> char \<and> char \<le> 0xDFFF"

definition lead_two :: "char16 \<Rightarrow> byte" where
  "lead_two char = ucast (0xC0 OR (drop_bit 6 char AND 0x1F))"

definition lead_three :: "char16 \<Rightarrow> byte" where
  "lead_three char = ucast (0xE0 OR (drop_bit 12 char AND 0x0F))"

definition middle_three :: "char16 \<Rightarrow> byte" where
  "middle_three char = ucast (0x80 OR (drop_bit 6 char AND 0x3F))"

definition trailing :: "char16 \<Rightarrow> byte" where
  "trailing char = ucast (0x80 OR (char AND 0x3F))"

lemma char_utf8_shapes:
  "char_utf8 char =
    (if char \<le> 0x7F then [ucast char]
     else if 0x7FF < char then [lead_three char, middle_three char, trailing char]
     else [lead_two char, trailing char])"
  by (simp add: char_utf8_def lead_two_def lead_three_def middle_three_def trailing_def)

subsection \<open>Tools\<close>

lemma cases_8:
  assumes "n < (8 :: nat)"
  obtains "n = 0" | "n = 1" | "n = 2" | "n = 3" | "n = 4" | "n = 5" | "n = 6" | "n = 7"
proof -
  have "n = 0 \<or> n = 1 \<or> n = 2 \<or> n = 3 \<or> n = 4 \<or> n = 5 \<or> n = 6 \<or> n = 7"
    using assms by arith
  then show thesis
    using that by blast
qed

lemma cases_16:
  assumes "n < (16 :: nat)"
  obtains "n = 0" | "n = 1" | "n = 2" | "n = 3" | "n = 4" | "n = 5" | "n = 6" | "n = 7"
    | "n = 8" | "n = 9" | "n = 10" | "n = 11" | "n = 12" | "n = 13" | "n = 14" | "n = 15"
proof -
  have "n = 0 \<or> n = 1 \<or> n = 2 \<or> n = 3 \<or> n = 4 \<or> n = 5 \<or> n = 6 \<or> n = 7
    \<or> n = 8 \<or> n = 9 \<or> n = 10 \<or> n = 11 \<or> n = 12 \<or> n = 13 \<or> n = 14 \<or> n = 15"
    using assms by arith
  then show thesis
    using that by blast
qed

text \<open>A word below \<open>2^k\<close> has no bits at positions \<open>k\<close> or above.\<close>

lemma bit_less_power:
  assumes "unat (x :: 'a::len word) < 2 ^ k" "bit x n"
  shows "n < k"
proof (rule ccontr)
  assume "\<not> n < k"
  then have "bit (drop_bit k x) (n - k)"
    using assms(2) by (simp add: bit_drop_bit_eq)
  moreover have "drop_bit k x = 0"
  proof -
    have "unat (drop_bit k x) = unat x div 2 ^ k"
      by (subst unat_drop_bit_eq) (simp add: drop_bit_eq_div)
    also have "\<dots> = 0"
      using assms(1) by simp
    finally show ?thesis
      by (simp add: unat_eq_zero)
  qed
  ultimately show False
    by simp
qed

lemma high_bit_not_zero:
  fixes byte :: byte
  assumes "bit byte 7"
  shows "byte AND 0x80 \<noteq> 0"
proof
  assume "byte AND 0x80 = 0"
  then have "\<not> bit (byte AND 0x80) 7"
    by simp
  with assms show False
    by (simp add: bit_and_iff)
qed


lemma byte_eqI:
  fixes x y :: byte
  assumes "bit (x :: byte) 0 = bit y 0" "bit (x :: byte) 1 = bit y 1" "bit (x :: byte) 2 = bit y 2" "bit (x :: byte) 3 = bit y 3" "bit (x :: byte) 4 = bit y 4" "bit (x :: byte) 5 = bit y 5" "bit (x :: byte) 6 = bit y 6" "bit (x :: byte) 7 = bit y 7"
  shows "x = y"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(8)"
  then have "n < 8"
    by simp
  then show "bit x n = bit y n"
    by (rule cases_8) (use assms in simp_all)
qed

lemma char_eqI:
  fixes x y :: char16
  assumes "bit (x :: char16) 0 = bit y 0" "bit (x :: char16) 1 = bit y 1" "bit (x :: char16) 2 = bit y 2" "bit (x :: char16) 3 = bit y 3" "bit (x :: char16) 4 = bit y 4" "bit (x :: char16) 5 = bit y 5" "bit (x :: char16) 6 = bit y 6" "bit (x :: char16) 7 = bit y 7" "bit (x :: char16) 8 = bit y 8" "bit (x :: char16) 9 = bit y 9" "bit (x :: char16) 10 = bit y 10" "bit (x :: char16) 11 = bit y 11" "bit (x :: char16) 12 = bit y 12" "bit (x :: char16) 13 = bit y 13" "bit (x :: char16) 14 = bit y 14" "bit (x :: char16) 15 = bit y 15"
  shows "x = y"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(16)"
  then have "n < 16"
    by simp
  then show "bit x n = bit y n"
    by (rule cases_16) (use assms in simp_all)
qed

subsection \<open>One-byte characters\<close>

lemma ascii_no_high_bit:
  fixes char :: char16
  assumes "char \<le> 0x7F"
  shows "(ucast char :: byte) AND 0x80 = 0"
proof -
  have "unat char < 2 ^ 7"
    using assms by (simp add: word_le_nat_alt)
  then have "\<not> bit char 7"
    using bit_less_power by blast
  show ?thesis
    by (rule byte_eqI) (simp_all add: bit_simps \<open>\<not> bit char 7\<close>)
qed

subsection \<open>The lead bytes\<close>

lemma top_class_two:
  assumes "drop_bit 1 (upper :: byte) = 6"
  shows "upper = 12 \<or> upper = 13"
proof -
  have "unat (drop_bit 1 upper) = unat upper div 2"
    by (subst unat_drop_bit_eq) (simp add: drop_bit_eq_div)
  with assms have "unat upper div 2 = 6"
    by simp
  then have "unat upper = 12 \<or> unat upper = 13"
    by arith
  then show ?thesis
    by (auto simp: word_unat_eq_iff)
qed

lemma lead_two_top_bits: "drop_bit 5 (lead_two char) = 6"
  unfolding lead_two_def by (rule byte_eqI) (simp_all add: bit_simps)

lemma lead_two_top: "drop_bit 4 (lead_two char) = 12 \<or> drop_bit 4 (lead_two char) = 13"
  using top_class_two[of "drop_bit 4 (lead_two char)"] lead_two_top_bits
  by (simp add: drop_bit_drop_bit)

lemma lead_three_top: "drop_bit 4 (lead_three char) = 14"
  unfolding lead_three_def by (rule byte_eqI) (simp_all add: bit_simps)

lemma lead_two_high: "lead_two char AND 0x80 \<noteq> 0"
  by (rule high_bit_not_zero) (simp add: lead_two_def bit_simps)

lemma lead_three_high: "lead_three char AND 0x80 \<noteq> 0"
  by (rule high_bit_not_zero) (simp add: lead_three_def bit_simps)

subsection \<open>Decoding what was encoded\<close>

text \<open>
  \<open>doReadString\<close> rebuilds a character from the low five bits of a two-byte sequence's lead byte and
  the low six bits of its continuation, or from the low four, six and six bits of a three-byte one.
\<close>

lemma recombine_two:
  assumes "unat char < 2 ^ 11"
  shows "push_bit 6 (ucast (lead_two char) AND 0x1F) OR (ucast (trailing char) AND 0x3F) = char"
proof -
  have small: "\<And>position. 11 \<le> position \<Longrightarrow> \<not> bit char position"
  proof (rule notI)
    fix position
    assume "11 \<le> position" "bit char position"
    then show False
      using bit_less_power[OF assms] by fastforce
  qed
  show ?thesis
    unfolding lead_two_def trailing_def
    by (rule char_eqI) (simp_all add: bit_simps small)
qed

lemma recombine_three:
  "push_bit 12 (ucast (lead_three char) AND 0x0F) OR push_bit 6 (ucast (middle_three char) AND 0x3F)
    OR (ucast (trailing char) AND 0x3F) = char"
  unfolding lead_three_def middle_three_def trailing_def
  by (rule char_eqI) (simp_all add: bit_simps)

subsection \<open>Surrogates\<close>

text \<open>
  A surrogate, U+D800 to U+DFFF, is a character whose top five bits are 11011. Its three-byte encoding
  therefore starts with 0xED, and the second byte has bit 0x20 set.
\<close>

lemma surrogate_top_bits:
  "is_surrogate char \<longleftrightarrow> drop_bit 11 char = 27"
proof -
  have "unat (drop_bit 11 char) = unat char div 2048"
    by (subst unat_drop_bit_eq) (simp add: drop_bit_eq_div)
  then show ?thesis
    unfolding is_surrogate_def by (simp add: word_le_nat_alt word_unat_eq_iff) arith
qed

lemma lead_three_is_ED:
  "lead_three char = 0xED \<longleftrightarrow> bit char 12 \<and> \<not> bit char 13 \<and> bit char 14 \<and> bit char 15"
proof
  assume equal: "lead_three char = 0xED"
  have "\<And>position. bit (lead_three char) position = bit (0xED :: byte) position"
  proof -
    fix position
    show "bit (lead_three char) position = bit (0xED :: byte) position"
      by (simp only: equal)
  qed
  from this[of 0] this[of 1] this[of 2] this[of 3]
  show "bit char 12 \<and> \<not> bit char 13 \<and> bit char 14 \<and> bit char 15"
    by (simp add: lead_three_def bit_simps)
next
  assume "bit char 12 \<and> \<not> bit char 13 \<and> bit char 14 \<and> bit char 15"
  then show "lead_three char = 0xED"
    unfolding lead_three_def by (intro byte_eqI) (simp_all add: bit_simps)
qed

lemma middle_three_has_20: "middle_three char AND 0x20 \<noteq> 0 \<longleftrightarrow> bit char 11"
proof
  assume "middle_three char AND 0x20 \<noteq> 0"
  then show "bit char 11"
  proof (rule contrapos_np)
    assume "\<not> bit char 11"
    then show "middle_three char AND 0x20 = 0"
      unfolding middle_three_def by (intro byte_eqI) (simp_all add: bit_simps)
  qed
next
  assume "bit char 11"
  then have "bit (middle_three char AND 0x20) 5"
    by (simp add: middle_three_def bit_simps)
  then show "middle_three char AND 0x20 \<noteq> 0"
    by (intro notI) simp
qed

lemma top_bits_of_surrogate:
  "drop_bit 11 (char :: char16) = 27
    \<longleftrightarrow> bit char 11 \<and> bit char 12 \<and> \<not> bit char 13 \<and> bit char 14 \<and> bit char 15"
proof
  assume equal: "drop_bit 11 char = 27"
  have "\<And>position. bit (drop_bit 11 char) position = bit (27 :: char16) position"
  proof -
    fix position
    show "bit (drop_bit 11 char) position = bit (27 :: char16) position"
      by (simp only: equal)
  qed
  from this[of 0] this[of 1] this[of 2] this[of 3] this[of 4]
  show "bit char 11 \<and> bit char 12 \<and> \<not> bit char 13 \<and> bit char 14 \<and> bit char 15"
    by (simp add: bit_simps)
next
  assume bits: "bit char 11 \<and> bit char 12 \<and> \<not> bit char 13 \<and> bit char 14 \<and> bit char 15"
  have beyond: "\<And>position. 16 \<le> position \<Longrightarrow> \<not> bit char position"
    by (auto dest: bit_imp_le_length)
  show "drop_bit 11 char = 27"
    by (rule char_eqI) (simp_all add: bit_simps bits beyond)
qed

theorem surrogate_encoding:
  "(lead_three char = 0xED \<and> middle_three char AND 0x20 \<noteq> 0) \<longleftrightarrow> is_surrogate char"
  by (auto simp: surrogate_top_bits top_bits_of_surrogate lead_three_is_ED middle_three_has_20)


subsection \<open>Small characters and surrogates\<close>

lemma unat_ucast_mod:
  "unat (ucast (x :: 'a::len word) :: 'b::len word) = unat x mod 2 ^ LENGTH('b)"
  using unsigned_ucast_eq[of x, where 'c = 'b]
  by (simp add: take_bit_eq_mod)

lemma unat_ucast_byte:
  assumes "unat (x :: 'a::len word) < 256"
  shows "unat (ucast x :: byte) = unat x"
  using assms by (simp add: unat_ucast_mod)

text \<open>The lead byte of a one-byte character has its top four bits below 8.\<close>

lemma ascii_top:
  fixes char :: char16
  assumes "char \<le> 0x7F"
  shows "drop_bit 4 (ucast char :: byte) < 8"
proof -
  have small: "unat char < 128"
    using assms by (simp add: word_le_nat_alt)
  then have below: "unat (ucast char :: byte) < 128"
    using unat_ucast_byte[of char] by simp
  have shifted: "unat (drop_bit 4 (ucast char :: byte)) = unat (ucast char :: byte) div 16"
    by (subst unat_drop_bit_eq) (simp add: drop_bit_eq_div)
  show ?thesis
    unfolding word_less_nat_alt shifted using below by simp
qed

lemma small_not_surrogate:
  fixes char :: char16
  assumes "char \<le> 0x7FF"
  shows "\<not> is_surrogate char"
  using assms by (simp add: is_surrogate_def word_le_nat_alt)

end
