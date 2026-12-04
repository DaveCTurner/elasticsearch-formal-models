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


subsection \<open>RecyclerBytesStreamOutput and BufferedStreamOutput: the slow path\<close>

text \<open>
  When the text does not fit in the rest of the page, both write the length and then encode the
  string in pieces of at most \<open>room / 3\<close> characters straight into the page, a piece never ending on a
  high surrogate unless it ends the string. When fewer than three bytes remain, or the piece shrinks to
  nothing, they instead encode one code point (two characters if a high surrogate is followed by a low
  one, else one) separately and write its bytes one at a time. \<open>consume\<close> is the room after that.
\<close>

definition chunk_size :: "nat \<Rightarrow> char16 list \<Rightarrow> nat" where
  "chunk_size room chars =
    (let count = min (room div 3) (length chars) in
      if 0 < count \<and> count < length chars \<and> is_high_surrogate (chars ! (count - 1))
      then count - 1 else count)"

definition straddle_size :: "char16 list \<Rightarrow> nat" where
  "straddle_size chars =
    (case chars of
      high # low # _ \<Rightarrow> if is_high_surrogate high \<and> is_low_surrogate low then 2 else 1
    | _ \<Rightarrow> 1)"

function text_slow :: "nat \<Rightarrow> nat \<Rightarrow> char16 list \<Rightarrow> byte list option" where
  "text_slow page room chars =
    (if chars = [] then Some []
     else if 0 < chunk_size room chars
     then
       (let bytes = utf8_units (take (chunk_size room chars) chars) in
         if length bytes \<le> room
         then map_option ((@) bytes) (text_slow page (room - length bytes) (drop (chunk_size room chars) chars))
         else None)
     else
       (let bytes = utf8_units (take (straddle_size chars) chars) in
         map_option ((@) bytes)
           (text_slow page (consume page room (length bytes)) (drop (straddle_size chars) chars))))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(page, room, chars). length chars)")
    (auto simp: Let_def straddle_size_def split: list.splits)

lemma chunk_size_le: "chunk_size room chars \<le> room div 3"
  unfolding chunk_size_def by (auto simp: Let_def min_def)

lemma chunk_size_reduced:
  assumes "0 < min (room div 3) (length chars)" "min (room div 3) (length chars) < length chars"
    "is_high_surrogate (chars ! (min (room div 3) (length chars) - 1))"
  shows "chunk_size room chars = min (room div 3) (length chars) - 1"
  unfolding chunk_size_def Let_def using assms by simp

lemma chunk_size_unreduced:
  assumes "\<not> (0 < min (room div 3) (length chars) \<and> min (room div 3) (length chars) < length chars
    \<and> is_high_surrogate (chars ! (min (room div 3) (length chars) - 1)))"
  shows "chunk_size room chars = min (room div 3) (length chars)"
  unfolding chunk_size_def Let_def using assms by (rule if_not_P)

lemma chunk_size_no_split:
  assumes "0 < chunk_size room chars"
  shows "\<not> pair_split chars (chunk_size room chars)"
proof
  assume split: "pair_split chars (chunk_size room chars)"
  let ?count = "min (room div 3) (length chars)"
  have high: "is_high_surrogate (chars ! (chunk_size room chars - 1))"
    and low: "is_low_surrogate (chars ! chunk_size room chars)"
    and bounds: "chunk_size room chars < length chars"
    using split by (simp_all add: pair_split_def)
  show False
  proof (cases "0 < ?count \<and> ?count < length chars \<and> is_high_surrogate (chars ! (?count - 1))")
    case True
    then have "chunk_size room chars = ?count - 1"
      using chunk_size_reduced by blast
    with True low not_high_and_low[of "chars ! (?count - 1)"] assms show False
      by (simp add: Let_def)
  next
    case False
    then have "chunk_size room chars = ?count"
      by (rule chunk_size_unreduced)
    with False high bounds assms show False
      by (auto simp: Let_def)
  qed
qed

lemma straddle_no_split:
  assumes "chars \<noteq> []"
  shows "\<not> pair_split chars (straddle_size chars)"
proof (cases chars)
  case Nil
  with assms show ?thesis
    by simp
next
  case (Cons first rest)
  show ?thesis
  proof (cases rest)
    case Nil
    with Cons show ?thesis
      by (simp add: pair_split_def straddle_size_def)
  next
    case (Cons second rest')
    show ?thesis
    proof (cases "is_high_surrogate first \<and> is_low_surrogate second")
      case True
      with \<open>chars = _\<close> Cons show ?thesis
        using not_high_and_low[of second]
        by (auto simp: pair_split_def straddle_size_def)
    next
      case False
      with \<open>chars = _\<close> Cons show ?thesis
        by (auto simp: pair_split_def straddle_size_def)
    qed
  qed
qed

lemma straddle_size_positive: "chars \<noteq> [] \<Longrightarrow> 0 < straddle_size chars \<and> straddle_size chars \<le> length chars"
  by (cases chars) (auto simp: straddle_size_def split: list.splits)

theorem text_slow: "text_slow page room chars = Some (utf8_units chars)"
proof (induction chars arbitrary: room rule: length_induct)
  case (1 chars)
  show ?case
  proof (cases "chars = []")
    case True
    then show ?thesis
      by (subst text_slow.simps) simp
  next
    case nonempty: False
    show ?thesis
    proof (cases "0 < chunk_size room chars")
      case chunk: True
      let ?count = "chunk_size room chars"
      have fits: "length (utf8_units (take ?count chars)) \<le> room"
      proof -
        have "length (utf8_units (take ?count chars)) \<le> 3 * length (take ?count chars)"
          by (rule length_utf8_units_le)
        also have "\<dots> \<le> 3 * (room div 3)"
          using chunk_size_le[of room chars] by simp
        also have "\<dots> \<le> room"
          by simp
        finally show ?thesis .
      qed
      have shorter: "length (drop ?count chars) < length chars"
        using chunk nonempty by simp
      have "text_slow page (room - length (utf8_units (take ?count chars))) (drop ?count chars)
          = Some (utf8_units (drop ?count chars))"
        using 1 shorter by blast
      then show ?thesis
        using chunk nonempty fits utf8_units_split[OF chunk_size_no_split[OF chunk]]
        by (subst text_slow.simps) (simp add: Let_def del: text_slow.simps)
    next
      case no_chunk: False
      let ?count = "straddle_size chars"
      have shorter: "length (drop ?count chars) < length chars"
        using straddle_size_positive[OF nonempty] nonempty by simp
      have "text_slow page (consume page room (length (utf8_units (take ?count chars)))) (drop ?count chars)
          = Some (utf8_units (drop ?count chars))"
        using 1 shorter by blast
      then show ?thesis
        using no_chunk nonempty utf8_units_split[OF straddle_no_split[OF nonempty]]
        by (subst text_slow.simps) (simp add: Let_def del: text_slow.simps)
    qed
  qed
qed


subsection \<open>The specification\<close>

datatype (plugins del: size) text_value = Text_Bytes "byte list" | Text_String java_string

fun text_bytes :: "text_value \<Rightarrow> byte list" where
  "text_bytes (Text_Bytes bytes) = bytes"
| "text_bytes (Text_String str) = utf8_units str"

fun text_byte_length :: "text_value \<Rightarrow> nat" where
  "text_byte_length (Text_Bytes bytes) = length bytes"
| "text_byte_length (Text_String str) = utf8_length str"

lemma text_byte_length: "text_byte_length item = length (text_bytes item)"
  by (cases item) (simp_all add: length_utf8_units)

definition text_spec :: "text_value \<Rightarrow> byte list" where
  "text_spec item = int_be (of_nat (text_byte_length item)) @ text_bytes item"

text \<open>\<open>writeOptionalText\<close> writes the int \<open>-1\<close> for \<open>null\<close> and otherwise the item.\<close>

definition optional_text_spec :: "text_value option \<Rightarrow> byte list" where
  "optional_text_spec item =
    (case item of None \<Rightarrow> int_be (- 1) | Some item \<Rightarrow> text_spec item)"

subsection \<open>The implementations\<close>

text \<open>
  The base class: the length, then the bytes of a \<open>Text\<close> with bytes, or the string through
  \<open>writeUtf8Chars\<close>, with the scratch buffer holding 1024 / 3 characters.
\<close>

definition base_write_text :: "text_value \<Rightarrow> byte list" where
  "base_write_text item =
    int_be (of_nat (text_byte_length item))
      @ (case item of Text_Bytes bytes \<Rightarrow> bytes | Text_String str \<Rightarrow> utf8_chunked (1024 div 3) str)"

lemma utf8_chunked_341: "utf8_chunked 341 str = utf8_units str"
  by (rule utf8_chunked) simp

theorem base_write_text: "base_write_text item = text_spec item"
  by (cases item) (simp_all add: base_write_text_def text_spec_def utf8_chunked_341 del: utf8_chunked.simps)

text \<open>
  \<open>RecyclerBytesStreamOutput\<close> and \<open>BufferedStreamOutput\<close>: a \<open>Text\<close> with bytes uses the base class. A
  string is encoded straight into the page if \<open>byteLength <= room - Integer.BYTES\<close>, which is the same
  as the length and the bytes fitting. Written this way the test cannot overflow. Both classes had
  \<open>Integer.BYTES + byteLength <= room\<close>, which wraps for a byte length within 4 of the largest \<open>int\<close>,
  until commits 0b7645369782 (Recycler) and 9c7e215a6eec (Buffered). Otherwise the string is written in
  pieces as above.
\<close>

definition buffer_write_text :: "nat \<Rightarrow> nat \<Rightarrow> text_value \<Rightarrow> byte list option" where
  "buffer_write_text page room item =
    (case item of
      Text_Bytes bytes \<Rightarrow> Some (base_write_text item)
    | Text_String str \<Rightarrow>
        (if 4 + utf8_length str \<le> room
         then fit_check room (int_be (of_nat (utf8_length str)) @ utf8_units str)
         else
           map_option ((@) (int_be (of_nat (utf8_length str))))
             (text_slow page (consume page room 4) str)))"

theorem buffer_write_text: "buffer_write_text page room item = Some (text_spec item)"
proof (cases item)
  case (Text_Bytes bytes)
  then show ?thesis
    by (simp add: buffer_write_text_def base_write_text)
next
  case (Text_String str)
  have "length (int_be (of_nat (utf8_length str)) @ utf8_units str) = 4 + utf8_length str"
    by (simp add: length_utf8_units)
  then show ?thesis
    using Text_String
    by (simp add: buffer_write_text_def text_spec_def text_slow fit_check_def del: text_slow.simps)
qed

text \<open>\<open>CountingStreamOutput.writeText\<close> adds 4 and the byte count, without encoding.\<close>

definition counting_text_delta :: "text_value \<Rightarrow> nat" where
  "counting_text_delta item = 4 + text_byte_length item"

theorem counting_text_delta: "counting_text_delta item = length (text_spec item)"
  by (simp add: counting_text_delta_def text_spec_def text_byte_length)

subsection \<open>Reading a Text back\<close>

text \<open>
  \<open>readText\<close> reads an int length and then \<open>readText(length)\<close>, which holds that many bytes in a \<open>Text\<close>.
  \<open>readOptionalText\<close> treats the length \<open>-1\<close> as \<open>null\<close>. A negative length throws.
\<close>

definition read_text_body :: "int32 \<Rightarrow> byte list \<Rightarrow> (text_value \<times> byte list) option" where
  "read_text_body byte_count rest =
    (if 2 ^ 31 \<le> unat byte_count \<or> length rest < unat byte_count then None
     else Some (Text_Bytes (take (unat byte_count) rest), drop (unat byte_count) rest))"

definition read_text :: "text_value decoder" where
  "read_text bytes = do {
    (byte_count, rest) \<leftarrow> read_int bytes;
    read_text_body byte_count rest }"

definition read_optional_text :: "text_value option decoder" where
  "read_optional_text bytes = do {
    (byte_count, rest) \<leftarrow> read_int bytes;
    if byte_count = - 1 then Some (None, rest)
    else do {
      (item, after) \<leftarrow> read_text_body byte_count rest;
      Some (Some item, after) } }"

text \<open>
  A \<open>Text\<close> comes back as a \<open>Text\<close> holding the bytes that were written: its own bytes, or the encoding of
  its string.
\<close>

lemma unat_of_nat_int32:
  assumes "n < 2 ^ 32"
  shows "unat (of_nat n :: int32) = n"
  using assms by (simp add: unat_of_nat take_bit_nat_eq_self_iff)

theorem read_text_roundtrip:
  assumes "length (text_bytes item) < 2 ^ 31"
  shows "read_text (text_spec item @ rest) = Some (Text_Bytes (text_bytes item), rest)"
proof -
  have count: "unat (of_nat (length (text_bytes item)) :: int32) = length (text_bytes item)"
    using assms by (intro unat_of_nat_int32) simp
  show ?thesis
    using assms count read_int_roundtrip[of "of_nat (length (text_bytes item))"]
    by (simp add: read_text_def read_text_body_def text_spec_def text_byte_length)
qed

theorem read_optional_text_roundtrip:
  assumes "\<And>item. item' = Some item \<Longrightarrow> length (text_bytes item) < 2 ^ 31"
  shows "read_optional_text (optional_text_spec item' @ rest)
    = Some (map_option (Text_Bytes \<circ> text_bytes) item', rest)"
proof (cases item')
  case None
  then show ?thesis
    by (simp add: read_optional_text_def optional_text_spec_def read_int_roundtrip)
next
  case (Some item)
  have small: "length (text_bytes item) < 2 ^ 31"
    using assms Some by simp
  have count: "unat (of_nat (length (text_bytes item)) :: int32) = length (text_bytes item)"
    using small by (intro unat_of_nat_int32) simp
  have not_null: "(of_nat (length (text_bytes item)) :: int32) \<noteq> - 1"
  proof
    assume "(of_nat (length (text_bytes item)) :: int32) = - 1"
    then have "unat (of_nat (length (text_bytes item)) :: int32) = unat (- 1 :: int32)"
      by simp
    moreover have "unat (- 1 :: int32) = 4294967295"
    proof -
      have minus_one: "(- 1 :: int32) = of_nat 4294967295"
        by simp
      show ?thesis
        by (subst minus_one) (rule unat_of_nat_int32, simp)
    qed
    ultimately show False
      using count small by simp
  qed
  show ?thesis
    using Some small count not_null read_int_roundtrip[of "of_nat (length (text_bytes item))"]
    by (simp add: read_optional_text_def read_text_body_def optional_text_spec_def text_spec_def
        text_byte_length)
qed

text \<open>
  \<open>readText(length)\<close> allocates its \<open>byte[length]\<close> before it reads the bytes, and, unlike
  \<open>readString\<close>, which goes through \<open>readArraySize\<close> and \<open>ensureCanReadBytes\<close>, never checks that the
  stream has them. With the bytes \<open>7F FF FF FF\<close> and nothing after, \<open>readText\<close> allocates 2147483647 bytes
  and only then fails.
\<close>

definition read_text_allocation :: "byte list \<Rightarrow> nat option" where
  "read_text_allocation bytes = do {
    (byte_count, _) \<leftarrow> read_int bytes;
    if 2 ^ 31 \<le> unat byte_count then None else Some (unat byte_count) }"

theorem read_text_allocates_before_checking:
  "read_text_allocation [0x7F, 0xFF, 0xFF, 0xFF] = Some 2147483647"
  "read_text [0x7F, 0xFF, 0xFF, 0xFF] = None"
  by (simp_all add: read_text_allocation_def read_text_def read_text_body_def read_int_def
      int_of_bytes_be_def)

subsection \<open>How a Text differs from a String on the wire\<close>

text \<open>
  \<open>writeString\<close> writes a surrogate pair as two three-byte sequences and an unpaired surrogate as itself.
  \<open>writeText\<close> writes the pair as one four-byte sequence and replaces the unpaired surrogate with U+FFFD.
  So the same Java string is written differently, and a \<open>Text\<close> loses the unpaired surrogate.
\<close>

theorem text_and_string_encodings_differ:
  "length (utf8_units [0xD83D, 0xDCA9]) = 4"
  "length (concat (map char_utf8 [0xD83D, 0xDCA9])) = 6"
  "utf8_units [0xDC00] = [0xEF, 0xBF, 0xBD]"
  "string_bytes [0xDC00] = [1, 0xED, 0xB0, 0x80]"
  by (simp_all add: utf8_units.simps pair_bytes_def surrogate_offset_def replacement_bytes_def
      string_bytes_def length_char_utf8 char_utf8_def vint_bytes_small)

end
