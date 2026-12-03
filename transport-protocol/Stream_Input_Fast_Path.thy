theory Stream_Input_Fast_Path
  imports Stream_Encoding
begin

unbundle bit_operations_syntax

section \<open>The readString fast path\<close>

text \<open>
  \<open>ByteArrayStreamInput\<close>, \<open>ByteBufferStreamInput\<close> and \<open>BytesReferenceStreamInput\<close> override
  \<open>readString\<close>. When the string lies within the bytes they hold, they try
  \<open>tryReadStringFromBytes\<close>, which either decodes it with a JDK decoder or returns \<open>null\<close>, in which case
  the base class's \<open>doReadString\<close> (which decodes each UTF-16 unit by hand) reads the string instead.
  So the fast path is correct if, whenever it does not return \<open>null\<close>, the string it returns is
  the one \<open>doReadString\<close> would have returned.

  We model the part that decides this: the scan over the bytes in \<open>tryReadUtf8StringFromBytes\<close>, as it
  was before and after commit 46127b72a905 (``Fix \<open>tryReadUtf8StringFromBytes\<close> fast-path''). Both
  versions are given the bytes from the start of the string to the end of the buffer (\<open>limit\<close>), which
  generally extend past the string, and the number of characters to read. A successful scan hands the
  bytes it passed over to \<open>new String(bytes, UTF_8)\<close>.
\<close>

definition is_surrogate :: "char16 \<Rightarrow> bool" where
  "is_surrogate char \<longleftrightarrow> 0xD800 \<le> char \<and> char \<le> 0xDFFF"

datatype scan_result =
    Scanned nat   \<comment> \<open>the bytes of that length are handed to the JDK decoder\<close>
  | Fallback      \<comment> \<open>\<open>null\<close>: \<open>doReadString\<close> is used instead\<close>
  | Broken        \<comment> \<open>\<open>throwOnBrokenChar\<close>\<close>

subsection \<open>After the fix\<close>

text \<open>
  \<open>scan_new tail chars consumed\<close> scans \<open>tail\<close>, the bytes from the current position to \<open>limit\<close>, for
  \<open>chars\<close> more characters. A two-byte character that would run past \<open>limit\<close> leaves \<open>pos > limit\<close>, and a
  three-byte one is rejected up front, so both end in \<open>Fallback\<close>. A three-byte character is also
  rejected if it is a surrogate, which is 0xED followed by a byte with bit 0x20 set.
\<close>

fun scan_new :: "byte list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scan_result" where
  "scan_new tail 0 consumed = Scanned consumed"
| "scan_new [] (Suc _) _ = Fallback"
| "scan_new (lead # rest) (Suc chars) consumed =
    (let top = drop_bit 4 lead in
      if top < 8 then scan_new rest chars (consumed + 1)
      else if top = 12 \<or> top = 13 then
        (if 1 \<le> length rest then scan_new (drop 1 rest) chars (consumed + 2) else Fallback)
      else if top = 14 then
        (if length rest < 2 then Fallback
         else if lead = 0xED \<and> hd rest AND 0x20 \<noteq> 0 then Fallback
         else scan_new (drop 2 rest) chars (consumed + 3))
      else Broken)"

subsection \<open>Before the fix\<close>

text \<open>
  The old loop was \<open>while (pos < limit && chars-- > 0)\<close>. Its \<open>chars\<close> goes down once more than the
  number of characters consumed whenever the loop ends because \<open>chars\<close> reached 0 with bytes still
  left, which makes it \<open>-1\<close> and the final \<open>chars == 0\<close> test fail. So \<open>chars\<close> is an \<open>int\<close> here. It also
  only sent a three-byte character to the slow path if it was a high surrogate (U+D800 to U+DBFF), or
  if it could not tell because fewer than three bytes remained.
\<close>

definition maybe_high_surrogate :: "byte list \<Rightarrow> bool" where
  "maybe_high_surrogate bytes =
    (case bytes of
      b1 # b2 # b3 # _ \<Rightarrow>
        (let candidate =
            push_bit 12 (ucast b1 AND 0x0F) OR push_bit 6 (ucast b2 AND 0x3F) OR (ucast b3 AND 0x3F) :: char16
         in 0xD800 \<le> candidate \<and> candidate \<le> 0xDBFF)
    | _ \<Rightarrow> True)"

fun scan_old :: "byte list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> scan_result" where
  "scan_old [] chars consumed = (if chars = 0 then Scanned consumed else Fallback)"
| "scan_old (lead # rest) chars consumed =
    (if chars \<le> 0 then Fallback
     else
       (let top = drop_bit 4 lead in
         if top < 8 then scan_old rest (chars - 1) (consumed + 1)
         else if top = 12 \<or> top = 13 then
           (if 1 \<le> length rest then scan_old (drop 1 rest) (chars - 1) (consumed + 2) else Fallback)
         else if top = 14 then
           (if maybe_high_surrogate (lead # rest) then Fallback
            else scan_old (drop 2 rest) (chars - 1) (consumed + 3))
         else Broken))"

subsection \<open>The entry point\<close>

text \<open>
  \<open>tryReadStringFromBytes\<close> first checks that \<open>chars\<close> bytes are available, then looks for the first of
  the first \<open>chars\<close> bytes that has its top bit set. If there is none, the string is ASCII. Otherwise
  it scans from there, with the characters before it (each a single byte) already counted.
\<close>

fun first_high :: "byte list \<Rightarrow> nat option" where
  "first_high [] = None"
| "first_high (byte # rest) =
    (if byte AND 0x80 \<noteq> 0 then Some 0 else map_option Suc (first_high rest))"

definition fast_scan :: "bool \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> scan_result" where
  "fast_scan fixed region chars =
    (if length region < chars then Fallback
     else
       (case first_high (take chars region) of
         None \<Rightarrow> Scanned chars
       | Some position \<Rightarrow>
           (if fixed then scan_new (drop position region) (chars - position) position
            else scan_old (drop position region) (int (chars - position)) position)))"

subsection \<open>Facts about the bytes the writer produces\<close>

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

text \<open>
  The Unicode definition of a well-formed UTF-8 sequence for a single character (Table 3-7 of the
  standard): this is what the JDK decoder accepts. Anything else it replaces with U+FFFD.
\<close>

definition utf8_well_formed :: "byte list \<Rightarrow> bool" where
  "utf8_well_formed bytes =
    (case bytes of
      [b0] \<Rightarrow> b0 < 0x80
    | [b0, b1] \<Rightarrow> 0xC2 \<le> b0 \<and> b0 \<le> 0xDF \<and> 0x80 \<le> b1 \<and> b1 \<le> 0xBF
    | [b0, b1, b2] \<Rightarrow>
        ((b0 = 0xE0 \<and> 0xA0 \<le> b1 \<and> b1 \<le> 0xBF)
         \<or> ((0xE1 \<le> b0 \<and> b0 \<le> 0xEC) \<or> b0 = 0xEE \<or> b0 = 0xEF) \<and> 0x80 \<le> b1 \<and> b1 \<le> 0xBF
         \<or> (b0 = 0xED \<and> 0x80 \<le> b1 \<and> b1 \<le> 0x9F))
        \<and> 0x80 \<le> b2 \<and> b2 \<le> 0xBF
    | _ \<Rightarrow> False)"

text \<open>
  Everything the scan needs to know about one character's encoding. Each is a statement about a
  16-bit word, decided by evaluating it at all 65536 of them.
\<close>

definition char_facts :: "char16 \<Rightarrow> bool" where
  "char_facts char =
    ((char \<le> 0x7F \<longrightarrow> drop_bit 4 (ucast char :: byte) < 8 \<and> (ucast char :: byte) AND 0x80 = 0)
     \<and> (0x7F < char \<and> char \<le> 0x7FF \<longrightarrow>
         (drop_bit 4 (lead_two char) = 12 \<or> drop_bit 4 (lead_two char) = 13)
         \<and> lead_two char AND 0x80 \<noteq> 0)
     \<and> (0x7FF < char \<longrightarrow>
         drop_bit 4 (lead_three char) = 14 \<and> lead_three char AND 0x80 \<noteq> 0
         \<and> ((lead_three char = 0xED \<and> middle_three char AND 0x20 \<noteq> 0) \<longleftrightarrow> is_surrogate char))
     \<and> (utf8_well_formed (char_utf8 char) \<longleftrightarrow> \<not> is_surrogate char))"

lemma all_char_facts: "\<forall>char. char_facts char"
  unfolding char_facts_def char_utf8_shapes is_surrogate_def utf8_well_formed_def
    lead_two_def lead_three_def middle_three_def trailing_def
  by eval

subsection \<open>The scan after the fix is correct on everything the writer produces\<close>

lemma small_not_surrogate:
  assumes "char \<le> 0x7FF"
  shows "\<not> is_surrogate char"
proof
  assume "is_surrogate char"
  then have lower: "(0xD800 :: char16) \<le> char"
    by (simp add: is_surrogate_def)
  have "(0xD800 :: char16) \<le> 0x7FF"
    by (rule order_trans[OF lower assms])
  moreover have "\<not> (0xD800 :: char16) \<le> 0x7FF"
    by eval
  ultimately show False
    by blast
qed

lemma scan_new_char:
  "scan_new (char_utf8 char @ tail) (Suc chars) consumed =
    (if is_surrogate char then Fallback
     else scan_new tail chars (consumed + length (char_utf8 char)))"
proof -
  have facts: "char_facts char"
    using all_char_facts by blast
  show ?thesis
  proof (cases "char \<le> 0x7F")
    case True
    then have "\<not> is_surrogate char"
      by (intro small_not_surrogate) (auto intro: order_trans[of _ "0x7F"])
    with True facts show ?thesis
      by (simp add: char_utf8_shapes char_facts_def Let_def)
  next
    case False
    show ?thesis
    proof (cases "0x7FF < char")
      case True
      with facts False show ?thesis
        by (auto simp: char_utf8_shapes char_facts_def Let_def is_surrogate_def eval_nat_numeral)
    next
      case small: False
      then have "\<not> is_surrogate char"
        by (intro small_not_surrogate) simp
      with facts False small show ?thesis
        by (auto simp: char_utf8_shapes char_facts_def Let_def eval_nat_numeral)
    qed
  qed
qed

lemma scan_new_encoded:
  "scan_new (concat (map char_utf8 str) @ rest) (length str) consumed =
    (if \<exists>char \<in> set str. is_surrogate char then Fallback
     else Scanned (consumed + length (concat (map char_utf8 str))))"
proof (induction str arbitrary: consumed)
  case Nil
  then show ?case
    by simp
next
  case (Cons char str)
  have "scan_new (concat (map char_utf8 (char # str)) @ rest) (length (char # str)) consumed =
      scan_new (char_utf8 char @ (concat (map char_utf8 str) @ rest)) (Suc (length str)) consumed"
    by simp
  also have "\<dots> =
      (if is_surrogate char then Fallback
       else scan_new (concat (map char_utf8 str) @ rest) (length str)
              (consumed + length (char_utf8 char)))"
    by (rule scan_new_char)
  finally show ?case
    using Cons.IH by (auto simp: add.assoc)
qed

lemma first_high_prefix:
  assumes "\<forall>byte \<in> set prefix. byte AND 0x80 = 0" "lead AND 0x80 \<noteq> 0"
  shows "first_high (prefix @ lead # more) = Some (length prefix)"
  using assms by (induction prefix) simp_all

lemma first_high_none:
  assumes "\<forall>byte \<in> set bytes. byte AND 0x80 = 0"
  shows "first_high bytes = None"
  using assms by (induction bytes) simp_all

lemma length_concat_char_utf8_ge: "length str \<le> length (concat (map char_utf8 str))"
  by (induction str) (auto simp: length_char_utf8)

text \<open>
  The theorem for the fixed code. Given a string that the writer produced, followed by anything at
  all, the fast path either gives up (which is always safe) or consumes exactly the string's bytes,
  and gives up exactly when the string contains a surrogate. It never gives up for any other reason,
  which is what the first part of the commit fixes.
\<close>

lemma ascii_encoding:
  assumes "\<forall>char \<in> set str. char \<le> 0x7F"
  shows "concat (map char_utf8 str) = map ucast str"
  using assms by (induction str) (auto simp: char_utf8_shapes)

lemma ascii_bytes_clear:
  assumes "\<forall>char \<in> set str. char \<le> 0x7F"
  shows "\<forall>byte \<in> set (map ucast str :: byte list). byte AND 0x80 = 0"
proof
  fix byte :: byte
  assume "byte \<in> set (map ucast str)"
  then obtain char where "char \<in> set str" "byte = ucast char"
    by auto
  with assms all_char_facts show "byte AND 0x80 = 0"
    unfolding char_facts_def by blast
qed

lemma non_ascii_lead:
  assumes "\<not> char \<le> 0x7F"
  shows "\<exists>lead others. char_utf8 char = lead # others \<and> lead AND 0x80 \<noteq> 0"
proof -
  have facts: "char_facts char"
    using all_char_facts by blast
  show ?thesis
  proof (cases "0x7FF < char")
    case True
    with facts assms show ?thesis
      by (auto simp: char_utf8_shapes char_facts_def)
  next
    case False
    with facts assms show ?thesis
      by (auto simp: char_utf8_shapes char_facts_def)
  qed
qed

theorem fast_scan_fixed:
  "fast_scan True (concat (map char_utf8 str) @ rest) (length str) =
    (if \<exists>char \<in> set str. is_surrogate char then Fallback
     else Scanned (length (concat (map char_utf8 str))))"
proof (cases "\<forall>char \<in> set str. char \<le> 0x7F")
  case ascii: True
  have "\<not> (\<exists>char \<in> set str. is_surrogate char)"
    using ascii by (auto simp: is_surrogate_def)
  moreover have "first_high (take (length str) (map ucast str @ rest)) = None"
    using ascii_bytes_clear[OF ascii] by (intro first_high_none) simp
  ultimately show ?thesis
    using ascii_encoding[OF ascii]
    by (simp add: fast_scan_def)
next
  case False
  then obtain ascii non_ascii more where
    split: "str = ascii @ non_ascii # more"
    and ascii: "\<forall>char \<in> set ascii. char \<le> 0x7F"
    and non_ascii: "\<not> non_ascii \<le> 0x7F"
  proof -
    assume obtain_rule:
      "\<And>ascii non_ascii more. str = ascii @ non_ascii # more
        \<Longrightarrow> \<forall>char \<in> set ascii. char \<le> 0x7F \<Longrightarrow> \<not> non_ascii \<le> 0x7F \<Longrightarrow> thesis"
    from False have "\<exists>char \<in> set str. \<not> char \<le> 0x7F"
      by simp
    then show thesis
      by (auto dest!: split_list_first_prop intro: obtain_rule)
  qed
  obtain lead others where non_ascii_bytes: "char_utf8 non_ascii = lead # others"
    and lead_high: "lead AND 0x80 \<noteq> 0"
    using non_ascii_lead[OF non_ascii] by blast
  let ?region = "concat (map char_utf8 str) @ rest"
  have region: "?region = map ucast ascii @ lead # (others @ concat (map char_utf8 more) @ rest)"
    using split ascii_encoding[OF ascii] non_ascii_bytes by simp
  have length_str: "length str - length ascii = Suc (length more)"
    using split by simp
  have take_region:
    "take (length str) ?region = map ucast ascii @ take (Suc (length more))
        (lead # (others @ concat (map char_utf8 more) @ rest))"
    using region length_str by (simp add: take_append)
  have "first_high (take (length str) ?region) = Some (length ascii)"
  proof -
    have "first_high (map ucast ascii @ take (Suc (length more))
        (lead # (others @ concat (map char_utf8 more) @ rest))) = Some (length ascii)"
      using first_high_prefix[OF ascii_bytes_clear[OF ascii] lead_high, of "take (length more) (others @ concat (map char_utf8 more) @ rest)"]
      by simp
    then show ?thesis
      using take_region by simp
  qed
  moreover have "drop (length ascii) ?region = concat (map char_utf8 (non_ascii # more)) @ rest"
    using region non_ascii_bytes ascii_encoding[OF ascii] by simp
  moreover have "length str - length ascii = length (non_ascii # more)"
    using length_str by simp
  moreover have "\<not> length ?region < length str"
    using length_concat_char_utf8_ge[of str] by simp
  ultimately show ?thesis
    using split ascii ascii_encoding[OF ascii]
    by (simp add: fast_scan_def scan_new_encoded is_surrogate_def)
qed

end
