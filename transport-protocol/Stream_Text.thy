theory Stream_Text
  imports Stream_Roundtrip Stream_Output_Buffers Stream_Output_Counting Stream_Char_Bits
begin

unbundle bit_operations_syntax

section \<open>Text\<close>

text \<open>
  \<open>writeText\<close> writes a \<open>Text\<close>, which holds either UTF-8 bytes or a Java string. A \<open>Text\<close> with bytes
  is written as the byte count as an int followed by the bytes. A \<open>Text\<close> with a string is encoded to
  UTF-8 by Lucene's \<open>UnicodeUtil.UTF16toUTF8\<close> and written the same way, with the length given by
  \<open>UnicodeUtil.calcUTF16toUTF8Length\<close>.

  Unlike \<open>writeString\<close>, which writes each UTF-16 unit on its own and so preserves unpaired surrogates,
  Lucene's encoder joins surrogate pairs into one four-byte sequence and replaces an unpaired
  surrogate with U+FFFD. \<open>readText\<close> returns the bytes, so what a \<open>Text\<close> holding a string reads back as is
  its UTF-8 encoding.
\<close>

subsection \<open>Lucene's encoder\<close>

text \<open>
  \<open>UnicodeUtil.UTF16toUTF8(CharSequence s, int offset, int length, byte[] out, int outOffset)\<close>, as in
  Lucene, for a run of characters (the run is \<open>[offset, offset + length)\<close>, so a character is only
  paired with the next one if that is inside the run). Characters that are not surrogates take one,
  two or three bytes. A high surrogate (below 0xDC00) followed by a low one makes a four-byte
  sequence, computed from \<open>SURROGATE_OFFSET\<close> in \<open>int\<close> arithmetic. Any other surrogate is replaced by
  the bytes of U+FFFD.
\<close>

definition is_high_surrogate :: "char16 \<Rightarrow> bool" where
  "is_high_surrogate char \<longleftrightarrow> 0xD800 \<le> char \<and> char \<le> 0xDBFF"

definition surrogate_offset :: int32 where
  "surrogate_offset = 0x10000 - push_bit 10 0xD800 - 0xDC00"

definition one_to_three_bytes :: "char16 \<Rightarrow> byte list" where
  "one_to_three_bytes code =
    (if code < 0x80 then [ucast code]
     else if code < 0x800 then [ucast (0xC0 OR drop_bit 6 code), ucast (0x80 OR (code AND 0x3F))]
     else
       [ucast (0xE0 OR drop_bit 12 code), ucast (0x80 OR (drop_bit 6 code AND 0x3F)),
        ucast (0x80 OR (code AND 0x3F))])"

definition pair_bytes :: "char16 \<Rightarrow> char16 \<Rightarrow> byte list" where
  "pair_bytes code low =
    (let utf32 = push_bit 10 (ucast code :: int32) + ucast low + surrogate_offset in
      [ucast (0xF0 OR drop_bit 18 utf32),
       ucast (0x80 OR (drop_bit 12 utf32 AND 0x3F)),
       ucast (0x80 OR (drop_bit 6 utf32 AND 0x3F)),
       ucast (0x80 OR (utf32 AND 0x3F))])"

definition replacement_bytes :: "byte list" where
  "replacement_bytes = [0xEF, 0xBF, 0xBD]"

function utf8_units :: "char16 list \<Rightarrow> byte list" where
  "utf8_units [] = []"
| "utf8_units (code # rest) =
    (if code < 0xD800 \<or> 0xDFFF < code then one_to_three_bytes code @ utf8_units rest
     else
       (case rest of
         low # rest' \<Rightarrow>
           (if code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF
            then pair_bytes code low @ utf8_units rest'
            else replacement_bytes @ utf8_units rest)
       | [] \<Rightarrow> replacement_bytes))"
  by pat_completeness auto
termination
  by (relation "measure length") auto

text \<open>\<open>UnicodeUtil.calcUTF16toUTF8Length\<close>: the same walk, counting.\<close>

function utf8_length :: "char16 list \<Rightarrow> nat" where
  "utf8_length [] = 0"
| "utf8_length (code # rest) =
    (if code < 0xD800 \<or> 0xDFFF < code
     then (if code < 0x80 then 1 else if code < 0x800 then 2 else 3) + utf8_length rest
     else
       (case rest of
         low # rest' \<Rightarrow>
           (if code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF then 4 + utf8_length rest'
            else 3 + utf8_length rest)
       | [] \<Rightarrow> 3))"
  by pat_completeness auto
termination
  by (relation "measure length") auto

lemma length_one_to_three_bytes:
  "length (one_to_three_bytes code) = (if code < 0x80 then 1 else if code < 0x800 then 2 else 3)"
  by (simp add: one_to_three_bytes_def)

lemma length_pair_bytes: "length (pair_bytes high low) = 4"
  by (simp add: pair_bytes_def Let_def)

lemma length_replacement_bytes: "length replacement_bytes = 3"
  by (simp add: replacement_bytes_def)

lemma length_utf8_units: "length (utf8_units chars) = utf8_length chars"
proof (induction chars rule: length_induct)
  case (1 chars)
  show ?case
  proof (cases chars)
    case Nil
    then show ?thesis
      by simp
  next
    case (Cons code rest)
    have rest_ok: "length (utf8_units rest) = utf8_length rest"
      using 1 Cons by simp
    show ?thesis
    proof (cases "code < 0xD800 \<or> 0xDFFF < code")
      case plain: True
      then show ?thesis
        using Cons rest_ok by (simp add: length_one_to_three_bytes)
    next
      case surrogate: False
      show ?thesis
      proof (cases rest)
        case Nil
        then show ?thesis
          using Cons surrogate by (simp add: length_replacement_bytes)
      next
        case (Cons low rest')
        have rest'_ok: "length (utf8_units rest') = utf8_length rest'"
          using 1 \<open>chars = _\<close> Cons by simp
        have units: "utf8_units chars
            = (if code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF
               then pair_bytes code low @ utf8_units rest'
               else replacement_bytes @ utf8_units (low # rest'))"
          using utf8_units.simps(2)[of code "low # rest'"] \<open>chars = _\<close> surrogate Cons
          by (simp del: utf8_units.simps)
        have lengths: "utf8_length chars
            = (if code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF
               then 4 + utf8_length rest' else 3 + utf8_length (low # rest'))"
          using utf8_length.simps(2)[of code "low # rest'"] \<open>chars = _\<close> surrogate Cons
          by (simp del: utf8_length.simps)
        show ?thesis
          unfolding units lengths
          using rest_ok rest'_ok Cons
          by (simp add: length_pair_bytes length_replacement_bytes del: utf8_units.simps utf8_length.simps)
      qed
    qed
  qed
qed


subsection \<open>Writing a string in pieces\<close>

text \<open>
  Every implementation writes a long string in pieces, encoding each piece separately. That is safe
  only if no piece boundary falls between a high surrogate and the low surrogate that follows it,
  because then the two encoders disagree: each half would be replaced on its own.
\<close>

definition is_low_surrogate :: "char16 \<Rightarrow> bool" where
  "is_low_surrogate char \<longleftrightarrow> 0xDC00 \<le> char \<and> char \<le> 0xDFFF"

lemma high_surrogate_iff:
  fixes code :: char16
  shows "is_high_surrogate code \<longleftrightarrow> \<not> (code < 0xD800 \<or> 0xDFFF < code) \<and> code < 0xDC00"
  unfolding is_high_surrogate_def by (simp add: word_le_nat_alt word_less_nat_alt) arith

lemma low_surrogate_iff:
  fixes low :: char16
  shows "is_low_surrogate low \<longleftrightarrow> 0xDC00 \<le> low \<and> low \<le> 0xDFFF"
  unfolding is_low_surrogate_def by simp

lemma utf8_units_cons_surrogate_nil:
  assumes "\<not> (code < 0xD800 \<or> 0xDFFF < code)"
  shows "utf8_units [code] = replacement_bytes"
  using utf8_units.simps(2)[of code "[]"] assms by (simp del: utf8_units.simps)

lemma utf8_units_plain:
  assumes "code < 0xD800 \<or> 0xDFFF < code"
  shows "utf8_units (code # rest) = one_to_three_bytes code @ utf8_units rest"
  using utf8_units.simps(2)[of code rest] assms by (simp del: utf8_units.simps)

lemma utf8_units_pair:
  assumes "\<not> (code < 0xD800 \<or> 0xDFFF < code)" "code < 0xDC00" "0xDC00 \<le> low" "low \<le> 0xDFFF"
  shows "utf8_units (code # low # rest) = pair_bytes code low @ utf8_units rest"
  using utf8_units.simps(2)[of code "low # rest"] assms by (simp del: utf8_units.simps)

lemma utf8_units_unpaired:
  assumes "\<not> (code < 0xD800 \<or> 0xDFFF < code)" "\<not> (code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF)"
  shows "utf8_units (code # low # rest) = replacement_bytes @ utf8_units (low # rest)"
  using utf8_units.simps(2)[of code "low # rest"] assms by (simp del: utf8_units.simps)

text \<open>
  The encoding of two runs joined is the encoding of each, unless the boundary falls inside a pair.
\<close>

lemma utf8_units_append:
  assumes "\<not> (before \<noteq> [] \<and> after \<noteq> [] \<and> is_high_surrogate (last before) \<and> is_low_surrogate (hd after))"
  shows "utf8_units (before @ after) = utf8_units before @ utf8_units after"
  using assms
proof (induction before rule: length_induct)
  case (1 before)
  show ?case
  proof (cases before)
    case Nil
    then show ?thesis
      by simp
  next
    case (Cons code rest)
    show ?thesis
    proof (cases "code < 0xD800 \<or> 0xDFFF < code")
      case plain: True
      have "\<not> (rest \<noteq> [] \<and> after \<noteq> [] \<and> is_high_surrogate (last rest) \<and> is_low_surrogate (hd after))"
        using 1(2) Cons plain by (auto simp: high_surrogate_iff)
      then have "utf8_units (rest @ after) = utf8_units rest @ utf8_units after"
        using 1(1) Cons by simp
      then show ?thesis
        using Cons utf8_units_plain[OF plain, of rest] utf8_units_plain[OF plain, of "rest @ after"]
        by (simp del: utf8_units.simps)
    next
      case surrogate: False
      show ?thesis
      proof (cases rest)
        case Nil
        show ?thesis
        proof (cases after)
          case after_nil: Nil
          then show ?thesis
            using Cons Nil by simp
        next
          case (Cons low after')
          have not_pair: "\<not> (code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF)"
            using 1(2) \<open>before = _\<close> Nil Cons surrogate
            by (auto simp: high_surrogate_iff low_surrogate_iff)
          have "utf8_units ([code] @ low # after') = replacement_bytes @ utf8_units (low # after')"
            using utf8_units_unpaired[OF surrogate not_pair] by (simp only: append_Cons append_Nil)
          then show ?thesis
            using \<open>before = _\<close> Nil Cons utf8_units_cons_surrogate_nil[OF surrogate]
            by (simp only: append_Cons append_Nil)
        qed
      next
        case (Cons low rest')
        have "length (low # rest') < length before"
          using \<open>before = _\<close> Cons by simp
        show ?thesis
        proof (cases "code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF")
          case paired: True
          have "\<not> (rest' \<noteq> [] \<and> after \<noteq> [] \<and> is_high_surrogate (last rest') \<and> is_low_surrogate (hd after))"
            using 1(2) \<open>before = _\<close> Cons paired
            by (auto simp: high_surrogate_iff low_surrogate_iff)
          then have "utf8_units (rest' @ after) = utf8_units rest' @ utf8_units after"
            using 1(1) \<open>before = _\<close> Cons by simp
          then show ?thesis
            using \<open>before = _\<close> Cons
              utf8_units_pair[OF surrogate, of low rest'] utf8_units_pair[OF surrogate, of low "rest' @ after"]
              paired
            by (simp del: utf8_units.simps)
        next
          case unpaired: False
          have "\<not> ((low # rest') \<noteq> [] \<and> after \<noteq> [] \<and> is_high_surrogate (last (low # rest'))
              \<and> is_low_surrogate (hd after))"
            using 1(2) \<open>before = _\<close> Cons by auto
          then have "utf8_units ((low # rest') @ after) = utf8_units (low # rest') @ utf8_units after"
            using 1(1) \<open>length (low # rest') < length before\<close> by blast
          then show ?thesis
            using \<open>before = _\<close> Cons
              utf8_units_unpaired[OF surrogate, of low rest'] utf8_units_unpaired[OF surrogate, of low "rest' @ after"]
              unpaired
            by (simp del: utf8_units.simps)
        qed
      qed
    qed
  qed
qed


lemma not_high_and_low: "\<not> (is_high_surrogate char \<and> is_low_surrogate char)"
  unfolding is_high_surrogate_def is_low_surrogate_def
  by (auto simp: word_le_nat_alt)

definition pair_split :: "char16 list \<Rightarrow> nat \<Rightarrow> bool" where
  "pair_split chars position \<longleftrightarrow>
    0 < position \<and> position < length chars
    \<and> is_high_surrogate (chars ! (position - 1)) \<and> is_low_surrogate (chars ! position)"

lemma utf8_units_split:
  assumes "\<not> pair_split chars position"
  shows "utf8_units chars = utf8_units (take position chars) @ utf8_units (drop position chars)"
proof -
  have "\<not> (take position chars \<noteq> [] \<and> drop position chars \<noteq> []
      \<and> is_high_surrogate (last (take position chars)) \<and> is_low_surrogate (hd (drop position chars)))"
  proof
    assume "take position chars \<noteq> [] \<and> drop position chars \<noteq> []
      \<and> is_high_surrogate (last (take position chars)) \<and> is_low_surrogate (hd (drop position chars))"
    then have bounds: "0 < position" "position < length chars"
      and high: "is_high_surrogate (last (take position chars))"
      and low: "is_low_surrogate (hd (drop position chars))"
      by auto
    have "last (take position chars) = chars ! (position - 1)"
    proof -
      have "chars \<noteq> []"
        using bounds by (cases chars) simp_all
      then have nonempty: "take position chars \<noteq> []"
        using bounds by simp
      have "last (take position chars) = take position chars ! (length (take position chars) - 1)"
        by (rule last_conv_nth[OF nonempty])
      moreover have "length (take position chars) = position"
        using bounds by simp
      moreover have "take position chars ! (position - 1) = chars ! (position - 1)"
        using bounds by (intro nth_take) simp
      ultimately show ?thesis
        by simp
    qed
    moreover have "hd (drop position chars) = chars ! position"
      using bounds by (simp add: hd_drop_conv_nth)
    ultimately show False
      using assms high low bounds by (simp add: pair_split_def)
  qed
  then have "utf8_units (take position chars @ drop position chars)
      = utf8_units (take position chars) @ utf8_units (drop position chars)"
    by (rule utf8_units_append)
  then show ?thesis
    by simp
qed

lemma length_utf8_units_le: "length (utf8_units chars) \<le> 3 * length chars"
proof (induction chars rule: length_induct)
  case (1 chars)
  show ?case
  proof (cases chars)
    case Nil
    then show ?thesis
      by simp
  next
    case (Cons code rest)
    have rest_le: "length (utf8_units rest) \<le> 3 * length rest"
      using 1 Cons by simp
    show ?thesis
    proof (cases "code < 0xD800 \<or> 0xDFFF < code")
      case plain: True
      have "length (one_to_three_bytes code) \<le> 3"
        by (simp add: length_one_to_three_bytes)
      then show ?thesis
        using Cons plain rest_le utf8_units_plain[OF plain, of rest] by (simp del: utf8_units.simps)
    next
      case surrogate: False
      show ?thesis
      proof (cases rest)
        case Nil
        then show ?thesis
          using Cons utf8_units_cons_surrogate_nil[OF surrogate] by (simp add: length_replacement_bytes)
      next
        case (Cons low rest')
        have rest'_le: "length (utf8_units rest') \<le> 3 * length rest'"
          using 1 \<open>chars = _\<close> Cons by simp
        show ?thesis
        proof (cases "code < 0xDC00 \<and> 0xDC00 \<le> low \<and> low \<le> 0xDFFF")
          case paired: True
          then show ?thesis
            using \<open>chars = _\<close> Cons utf8_units_pair[OF surrogate] rest'_le
            by (simp add: length_pair_bytes del: utf8_units.simps)
        next
          case unpaired: False
          then show ?thesis
            using \<open>chars = _\<close> Cons utf8_units_unpaired[OF surrogate] rest_le
            by (simp add: length_replacement_bytes del: utf8_units.simps)
        qed
      qed
    qed
  qed
qed

subsection \<open>The base class: StreamOutputHelper.writeUtf8Chars\<close>

text \<open>
  \<open>StreamOutput.writeText\<close> for a string and every implementation that does not override it write the
  length and then call \<open>writeUtf8Chars\<close>, which encodes at most \<open>buffer.length / 3\<close> (341) characters at a
  time into the scratch buffer and writes it out, leaving a trailing high surrogate for the next
  piece.
\<close>

function utf8_chunked :: "nat \<Rightarrow> char16 list \<Rightarrow> byte list" where
  "utf8_chunked limit chars =
    (if chars = [] then []
     else
       (let count = min limit (length chars);
            count' = (if count < length chars \<and> is_high_surrogate (chars ! (count - 1))
                      then count - 1 else count)
        in if count' = 0 then []
           else utf8_units (take count' chars) @ utf8_chunked limit (drop count' chars)))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(limit, chars). length chars)") (auto simp: Let_def)

theorem utf8_chunked:
  assumes "2 \<le> limit"
  shows "utf8_chunked limit chars = utf8_units chars"
proof (induction chars rule: length_induct)
  case (1 chars)
  show ?case
  proof (cases "chars = []")
    case True
    then show ?thesis
      by (subst utf8_chunked.simps) simp
  next
    case False
    let ?count = "min limit (length chars)"
    let ?count' = "if ?count < length chars \<and> is_high_surrogate (chars ! (?count - 1))
        then ?count - 1 else ?count"
    have nonempty_length: "0 < length chars"
      using False by simp
    have positive: "0 < ?count'"
    proof (cases "?count < length chars \<and> is_high_surrogate (chars ! (?count - 1))")
      case True
      then have "?count = limit"
        by (simp add: min_def split: if_splits)
      with True assms show ?thesis
        by simp
    next
      case False
      then show ?thesis
        using assms nonempty_length by (simp add: min_def)
    qed
    have no_split: "\<not> pair_split chars ?count'"
    proof
      assume split: "pair_split chars ?count'"
      then have bounds: "?count' < length chars"
        and high: "is_high_surrogate (chars ! (?count' - 1))"
        and low: "is_low_surrogate (chars ! ?count')"
        by (simp_all add: pair_split_def)
      show False
      proof (cases "?count < length chars \<and> is_high_surrogate (chars ! (?count - 1))")
        case condition: True
        then have "?count' = ?count - 1"
          by (rule if_P)
        with condition low not_high_and_low[of "chars ! (?count - 1)"] show False
          by simp
      next
        case condition: False
        then have "?count' = ?count"
          by (rule if_not_P)
        with condition high bounds show False
          by simp
      qed
    qed
    have shorter: "length (drop ?count' chars) < length chars"
      using positive False by simp
    have unfolded: "utf8_chunked limit chars
        = utf8_units (take ?count' chars) @ utf8_chunked limit (drop ?count' chars)"
      using positive False
      by (subst utf8_chunked.simps) (simp add: Let_def del: utf8_chunked.simps)
    have "utf8_chunked limit (drop ?count' chars) = utf8_units (drop ?count' chars)"
      using 1 shorter by blast
    then show ?thesis
      using unfolded utf8_units_split[OF no_split] by simp
  qed
qed

end
