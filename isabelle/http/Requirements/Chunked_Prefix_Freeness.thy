theory Chunked_Prefix_Freeness
  imports Framing
begin

section \<open>The chunked body encoding is prefix-free\<close>

text \<open>
  Theorem @{text chunked_body_decodes_prefix_free}: if @{text body} is a complete chunked body (@{term \<open>chunked_body_decodes body content trailer\<close>}) and so is
  @{text \<open>body @ rest\<close>}, then @{text \<open>rest = []\<close>} (and the content and the trailer are the same). So a chunked body ends exactly where the grammar of RFC 9112 \<section>7.1 says:
  no complete chunked body is a proper prefix of another, which is what lets a recipient find the end of a message in a stream without looking at what follows it.
  (RFC 9112 \<section>7.1: ``The chunked transfer coding is complete when a chunk with a chunk-size of zero is received, possibly followed by a trailer section, and finally terminated
  by an empty line.'')

  The argument, from the bottom up. The decoder reads a body chunk by chunk (@{const chunked_body_decodes}); the heart of the matter is that
  every step of the reading is forced by the input, so that there is never a second way to read the same octets:

  \<^enum> @{text \<open>chunk-size = 1*HEXDIG\<close>} (\<section>7.1): the digits stop at the first octet that is not a hex digit. Whatever may follow the digits (a chunk extension, which starts with
    BWS or @{verbatim \<open>";"\<close>}, or else the CRLF) starts with SP, HTAB, @{verbatim \<open>";"\<close>} or CR, none of which is a hex digit
    (@{text chunk_size_digits_are_not_delimiters}, @{text chunk_ext_starts_with_delimiter}, @{text digits_end_at_first_delimiter}).
  \<^enum> @{text \<open>chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] )\<close>} (\<section>7.1.1): the chunk extension contains no CR and no LF, since it is built from
    whitespace, tokens, quoted strings (which have no CR or LF either, RFC 9110 \<section>5.6.4) and the separators.
    So the CRLF that ends the chunk-size line is the first CR after the digits (@{text chunk_ext_contains_no_cr_or_lf}, @{text split_at_first_crlf}).
    Together with 1, the head @{text \<open>chunk-size [ chunk-ext ] CRLF\<close>} of a chunk is determined by the input (@{text chunk_head_unique}).
  \<^enum> The chunk-data is not delimited by its content but by its length, which is the value of the chunk-size and so is determined by 1 and 2:
    two chunks with the same head have the same data (@{text length_determines_data}).
  \<^enum> @{text \<open>trailer-section = *( field-line CRLF )\<close>} (\<section>7.1.2): a field-line is non-empty (it starts with a field-name, a token) and has no CR or LF
    (RFC 9110 \<section>5.1, \<section>5.5). Hence a trailer section ends at its first empty line, that is, at the first CRLF that starts a line: the octets of a trailer section never begin
    with CRLF and never contain CRLF CRLF, so the final CRLF of the chunked body is found in the same place whatever the octets after it (@{text trailer_section_ends_at_first_empty_line}).
  \<^enum> Finally the zero-sized chunk is the only way to end the body: a chunk of positive size has non-empty data (@{text chunk_data_size_pos}), a chunk of size zero is the last chunk,
    and the size of a chunk is determined by 1 (@{text chunked_body_decodes_prefix_free}, by induction on the derivation of the shorter body).
\<close>

subsection \<open>Octets that every word of a grammar satisfies\<close>

text \<open>
  @{text \<open>octets_satisfy P a\<close>} holds if every octet of every word of the ABNF expression @{text a} satisfies @{text P}. It is computed by the structure of @{text a},
  so it can be decided by evaluation for the concrete grammars below; @{text octets_satisfy_lang} turns it into a statement about words.
\<close>

primrec octets_satisfy :: \<open>(octet \<Rightarrow> bool) \<Rightarrow> abnf \<Rightarrow> bool\<close> where
  \<open>octets_satisfy P Eps = True\<close>
| \<open>octets_satisfy P (Range lo hi) = (\<forall>c. lo \<le> octet_code c \<and> octet_code c \<le> hi \<longrightarrow> P c)\<close>
| \<open>octets_satisfy P (Alt a b) = (octets_satisfy P a \<and> octets_satisfy P b)\<close>
| \<open>octets_satisfy P (Seq a b) = (octets_satisfy P a \<and> octets_satisfy P b)\<close>
| \<open>octets_satisfy P (Rep lo hi a) = octets_satisfy P a\<close>

lemma lang_Seq_E:
  assumes \<open>w \<in> lang (a \<odot> b)\<close>
  obtains u v where \<open>w = u @ v\<close> \<open>u \<in> lang a\<close> \<open>v \<in> lang b\<close>
  using assms by auto

lemma octets_satisfy_lang:
  \<open>octets_satisfy P a \<Longrightarrow> w \<in> lang a \<Longrightarrow> \<forall>c \<in> set w. P c\<close>
proof (induction a arbitrary: w)
  case Eps
  then show ?case by simp
next
  case (Range lo hi)
  then show ?case by auto
next
  case (Alt a b)
  from Alt.prems(1) have sa: \<open>octets_satisfy P a\<close> and sb: \<open>octets_satisfy P b\<close> by simp_all
  from Alt.prems(2) have \<open>w \<in> lang a \<or> w \<in> lang b\<close> by simp
  then show ?case
  proof (rule disjE)
    assume \<open>w \<in> lang a\<close>
    then show ?case by (rule Alt.IH(1)[OF sa])
  next
    assume \<open>w \<in> lang b\<close>
    then show ?case by (rule Alt.IH(2)[OF sb])
  qed
next
  case (Seq a b)
  from Seq.prems(1) have sa: \<open>octets_satisfy P a\<close> and sb: \<open>octets_satisfy P b\<close> by simp_all
  from Seq.prems(2) obtain u v where w: \<open>w = u @ v\<close> and u: \<open>u \<in> lang a\<close> and v: \<open>v \<in> lang b\<close>
    by (rule lang_Seq_E)
  have \<open>\<forall>c \<in> set u. P c\<close> by (rule Seq.IH(1)[OF sa u])
  moreover have \<open>\<forall>c \<in> set v. P c\<close> by (rule Seq.IH(2)[OF sb v])
  ultimately show ?case using w by (simp add: ball_Un)
next
  case (Rep lo hi a)
  from Rep.prems(1) have sa: \<open>octets_satisfy P a\<close> by simp
  from Rep.prems(2) obtain ws where ws: \<open>w = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> by auto
  show ?case
  proof (rule ballI)
    fix c assume \<open>c \<in> set w\<close>
    then obtain x where x: \<open>x \<in> set ws\<close> \<open>c \<in> set x\<close> using ws(1) by auto
    have \<open>x \<in> lang a\<close> by (rule subsetD[OF ws(2) x(1)])
    then have xP: \<open>\<forall>c \<in> set x. P c\<close> by (rule Rep.IH[OF sa])
    show \<open>P c\<close> by (rule bspec[OF xP x(2)])
  qed
qed

subsection \<open>Chunk size and chunk extension\<close>

text \<open>
  The octets that can end the chunk-size digits: what follows the digits is the start of a chunk extension (BWS, that is SP or HTAB, or @{verbatim \<open>";"\<close>}), or else the CR of the CRLF
  that ends the line. None of them is a hex digit.
\<close>

definition chunk_size_delimiter :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>chunk_size_delimiter c \<longleftrightarrow> c = CHR 0x20 \<or> c = CHR 0x09 \<or> c = CHR 0x3B \<or> c = CHR 0x0D\<close>

definition is_cr_or_lf :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>is_cr_or_lf c \<longleftrightarrow> c = CHR 0x0D \<or> c = CHR 0x0A\<close>

lemma chunk_size_octets_are_not_delimiters:
  \<open>octets_satisfy (\<lambda>c. \<not> chunk_size_delimiter c) chunk_size\<close>
  by eval

text \<open>RFC 9112 \<section>7.1: ``The chunk-size field is a string of hex digits'': the digits are not delimiters, so they end at the first delimiter.\<close>

lemma chunk_size_digits_are_not_delimiters:
  \<open>digits \<in> lang chunk_size \<Longrightarrow> \<forall>c \<in> set digits. \<not> chunk_size_delimiter c\<close>
  by (rule octets_satisfy_lang[OF chunk_size_octets_are_not_delimiters])

lemma chunk_ext_octets_are_not_cr_or_lf:
  \<open>octets_satisfy (\<lambda>c. \<not> is_cr_or_lf c) chunk_ext\<close>
  by eval

text \<open>RFC 9112 \<section>7.1.1: a chunk extension contains no CR or LF (it is made of whitespace, tokens and quoted strings).\<close>

lemma chunk_ext_contains_no_cr_or_lf:
  \<open>ext \<in> lang chunk_ext \<Longrightarrow> \<forall>c \<in> set ext. \<not> is_cr_or_lf c\<close>
  by (rule octets_satisfy_lang[OF chunk_ext_octets_are_not_cr_or_lf])

text \<open>
  One @{text \<open>BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ]\<close>} of the chunk extension.
  It starts with BWS (SP and HTAB only) followed by the @{verbatim \<open>";"\<close>}, so its first octet is SP, HTAB or @{verbatim \<open>";"\<close>}.
\<close>

definition chunk_ext_item :: abnf where
  \<open>chunk_ext_item =
    BWS \<odot> ci '';'' \<odot> BWS \<odot> chunk_ext_name \<odot> Opt (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val)\<close>

lemma chunk_ext_eq_Star: \<open>chunk_ext = Star chunk_ext_item\<close>
  unfolding chunk_ext_def chunk_ext_item_def by (rule refl)

lemma BWS_octets_are_whitespace:
  \<open>octets_satisfy (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) BWS\<close>
  by eval

lemma semicolon_octets:
  \<open>octets_satisfy (\<lambda>c. c = CHR 0x3B) (ci '';'')\<close>
  by eval

lemma semicolon_not_empty: \<open>[] \<notin> lang (ci '';'')\<close>
  by (simp only: lang_iff_rm) eval

lemma chunk_ext_item_starts_with_delimiter:
  assumes \<open>item \<in> lang chunk_ext_item\<close>
  shows \<open>item \<noteq> [] \<and> chunk_size_delimiter (hd item)\<close>
proof -
  from assms obtain u1 u2 u3 u4 where item: \<open>item = u1 @ u2 @ u3 @ u4\<close>
    and u1: \<open>u1 \<in> lang BWS\<close> and u2: \<open>u2 \<in> lang (ci '';'')\<close>
    unfolding chunk_ext_item_def by (rule lang_Seq4_E)
  have u1_octets: \<open>\<forall>c \<in> set u1. c = CHR 0x20 \<or> c = CHR 0x09\<close>
    by (rule octets_satisfy_lang[OF BWS_octets_are_whitespace u1])
  have u2_octets: \<open>\<forall>c \<in> set u2. c = CHR 0x3B\<close>
    by (rule octets_satisfy_lang[OF semicolon_octets u2])
  have u2_nonempty: \<open>u2 \<noteq> []\<close> using u2 semicolon_not_empty by (rule_tac notI, simp)
  show ?thesis
  proof (cases u1)
    case Nil
    from u2_nonempty obtain c u2' where u2c: \<open>u2 = c # u2'\<close> by (cases u2) simp_all
    then have \<open>c = CHR 0x3B\<close> using u2_octets by simp
    then show ?thesis using Nil item u2c by (simp add: chunk_size_delimiter_def)
  next
    case (Cons c u1')
    then have \<open>c = CHR 0x20 \<or> c = CHR 0x09\<close> using u1_octets by simp
    then show ?thesis using Cons item by (auto simp: chunk_size_delimiter_def)
  qed
qed

lemma chunk_ext_starts_with_delimiter:
  assumes \<open>ext \<in> lang chunk_ext\<close> \<open>ext \<noteq> []\<close>
  shows \<open>chunk_size_delimiter (hd ext)\<close>
proof -
  from assms(1) obtain items where items: \<open>ext = concat items\<close> \<open>set items \<subseteq> lang chunk_ext_item\<close>
    by (auto simp: chunk_ext_eq_Star Star_def)
  show ?thesis
  proof (cases items)
    case Nil
    then show ?thesis using items(1) assms(2) by simp
  next
    case (Cons item items')
    have \<open>item \<in> lang chunk_ext_item\<close> using items(2) Cons by simp
    then have item: \<open>item \<noteq> []\<close> \<open>chunk_size_delimiter (hd item)\<close>
      by (rule chunk_ext_item_starts_with_delimiter[THEN conjunct1], rule chunk_ext_item_starts_with_delimiter[THEN conjunct2])
    from item(1) have \<open>hd ext = hd item\<close> using items(1) Cons by (cases item) simp_all
    with item(2) show ?thesis by simp
  qed
qed

text \<open>The octet after the digits: the first octet of the chunk extension if there is one, else the CR of the CRLF.\<close>

lemma chunk_size_followed_by_delimiter:
  assumes \<open>ext \<in> lang chunk_ext\<close>
  shows \<open>ext @ crlf_octets @ rest \<noteq> [] \<and> chunk_size_delimiter (hd (ext @ crlf_octets @ rest))\<close>
proof (cases \<open>ext = []\<close>)
  case True
  then show ?thesis by (simp add: chunk_size_delimiter_def)
next
  case False
  then show ?thesis using chunk_ext_starts_with_delimiter[OF assms False] by simp
qed

subsection \<open>The head of a chunk is determined by the input\<close>

lemma digits_end_at_first_delimiter:
  assumes \<open>\<forall>c \<in> set digits. \<not> chunk_size_delimiter c\<close> \<open>\<forall>c \<in> set digits'. \<not> chunk_size_delimiter c\<close>
    \<open>tail \<noteq> []\<close> \<open>chunk_size_delimiter (hd tail)\<close> \<open>tail' \<noteq> []\<close> \<open>chunk_size_delimiter (hd tail')\<close>
    \<open>digits @ tail = digits' @ tail'\<close>
  shows \<open>digits = digits' \<and> tail = tail'\<close>
  using assms
proof (induction digits arbitrary: digits')
  case Nil
  show ?case
  proof (cases digits')
    case Nil
    then show ?thesis using \<open>[] @ tail = digits' @ tail'\<close> by simp
  next
    case (Cons c rest)
    have \<open>tail = c # rest @ tail'\<close> using Nil.prems(7) Cons by simp
    then show ?thesis using Nil.prems(2,4) Cons by simp
  qed
next
  case (Cons c digits_rest)
  show ?case
  proof (cases digits')
    case Nil
    have \<open>tail' = c # digits_rest @ tail\<close> using Cons.prems(7) Nil by simp
    then show ?thesis using Cons.prems(1,6) by simp
  next
    case (Cons c' digits'_rest)
    have eq: \<open>c = c'\<close> \<open>digits_rest @ tail = digits'_rest @ tail'\<close>
      using Cons.prems(7) Cons by simp_all
    have \<open>digits_rest = digits'_rest \<and> tail = tail'\<close>
      by (rule Cons.IH[of digits'_rest]) (use Cons.prems Cons eq(2) in simp_all)
    then show ?thesis using eq(1) Cons by simp
  qed
qed

lemma split_at_first_crlf:
  assumes \<open>\<forall>c \<in> set u. \<not> is_cr_or_lf c\<close> \<open>\<forall>c \<in> set u'. \<not> is_cr_or_lf c\<close>
    \<open>u @ crlf_octets @ v = u' @ crlf_octets @ v'\<close>
  shows \<open>u = u' \<and> v = v'\<close>
  using assms
proof (induction u arbitrary: u')
  case Nil
  show ?case
  proof (cases u')
    case Nil
    then show ?thesis using \<open>[] @ crlf_octets @ v = u' @ crlf_octets @ v'\<close> by simp
  next
    case (Cons c rest)
    then show ?thesis using Nil.prems by (simp add: is_cr_or_lf_def)
  qed
next
  case (Cons c u_rest)
  show ?case
  proof (cases u')
    case Nil
    then show ?thesis using Cons.prems by (simp add: is_cr_or_lf_def)
  next
    case (Cons c' u'_rest)
    have eq: \<open>c = c'\<close> \<open>u_rest @ crlf_octets @ v = u'_rest @ crlf_octets @ v'\<close>
      using Cons.prems(3) Cons by simp_all
    have \<open>u_rest = u'_rest \<and> v = v'\<close>
      by (rule Cons.IH[of u'_rest]) (use Cons.prems Cons eq(2) in simp_all)
    then show ?thesis using eq(1) Cons by simp
  qed
qed

text \<open>
  The head @{text \<open>chunk-size [ chunk-ext ] CRLF\<close>} of a chunk: the digits end at the first non-hex octet (so before the extension or the CRLF), and the extension ends at the first CR
  (it has none inside), so the digits, the extension and the rest of the input are determined.
\<close>

lemma chunk_head_unique:
  assumes \<open>digits \<in> lang chunk_size\<close> \<open>digits' \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close> \<open>ext' \<in> lang chunk_ext\<close>
    \<open>digits @ ext @ crlf_octets @ rest = digits' @ ext' @ crlf_octets @ rest'\<close>
  shows \<open>digits = digits' \<and> ext = ext' \<and> rest = rest'\<close>
proof -
  have \<open>digits = digits' \<and> ext @ crlf_octets @ rest = ext' @ crlf_octets @ rest'\<close>
    by (rule digits_end_at_first_delimiter[OF chunk_size_digits_are_not_delimiters[OF assms(1)]
          chunk_size_digits_are_not_delimiters[OF assms(2)]
          chunk_size_followed_by_delimiter[OF assms(3), THEN conjunct1] chunk_size_followed_by_delimiter[OF assms(3), THEN conjunct2]
          chunk_size_followed_by_delimiter[OF assms(4), THEN conjunct1] chunk_size_followed_by_delimiter[OF assms(4), THEN conjunct2]
          assms(5)])
  then have digits: \<open>digits = digits'\<close> and tails: \<open>ext @ crlf_octets @ rest = ext' @ crlf_octets @ rest'\<close> by simp_all
  have \<open>ext = ext' \<and> rest = rest'\<close>
    by (rule split_at_first_crlf[OF chunk_ext_contains_no_cr_or_lf[OF assms(3)] chunk_ext_contains_no_cr_or_lf[OF assms(4)] tails])
  with digits show ?thesis by simp
qed

text \<open>
  Same head, same size, hence same data: the chunk-data is delimited by its length, the value of the chunk-size (RFC 9112 \<section>7.1: ``a string of hex digits indicating the size of the
  chunk-data in octets''), not by its content, which may be any octets.
\<close>

lemma length_determines_data:
  assumes \<open>length data = length data'\<close> \<open>data @ rest = data' @ rest'\<close>
  shows \<open>data = data' \<and> rest = rest'\<close>
  using assms(2) assms(1) by simp

subsection \<open>The trailer section ends at its first empty line\<close>

definition trailer_line :: abnf where
  \<open>trailer_line = field_line \<odot> CRLF\<close>

lemma trailer_section_eq_Star: \<open>trailer_section = Star trailer_line\<close>
  unfolding trailer_section_def trailer_line_def by (rule refl)

lemma field_line_not_empty: \<open>[] \<notin> lang field_line\<close>
  by (simp only: lang_iff_rm) eval

lemma field_line_octets_are_not_cr_or_lf:
  \<open>octets_satisfy (\<lambda>c. \<not> is_cr_or_lf c) field_line\<close>
  by eval

text \<open>
  RFC 9112 \<section>7.1.2 / RFC 9110 \<section>5.1, \<section>5.5: a trailer line is a non-empty @{text field_line} (it starts with a token) without CR or LF, followed by CRLF.
  So the first octet of a trailer line is never CR, and the first CRLF in a trailer line is the one that ends it.
\<close>

lemma trailer_line_E:
  assumes \<open>line \<in> lang trailer_line\<close>
  obtains field where \<open>line = field @ crlf_octets\<close> \<open>field \<noteq> []\<close> \<open>\<forall>c \<in> set field. \<not> is_cr_or_lf c\<close>
proof -
  from assms obtain field crlf where \<open>line = field @ crlf\<close> \<open>field \<in> lang field_line\<close> \<open>crlf \<in> lang CRLF\<close>
    unfolding trailer_line_def by (rule lang_Seq_E)
  then have line: \<open>line = field @ crlf_octets\<close> by (simp add: lang_CRLF)
  have \<open>field \<noteq> []\<close> using \<open>field \<in> lang field_line\<close> field_line_not_empty by (rule_tac notI, simp)
  moreover have \<open>\<forall>c \<in> set field. \<not> is_cr_or_lf c\<close>
    by (rule octets_satisfy_lang[OF field_line_octets_are_not_cr_or_lf \<open>field \<in> lang field_line\<close>])
  ultimately show ?thesis using line that by simp
qed

lemma trailer_lines_end_at_first_empty_line:
  assumes \<open>\<forall>line \<in> set lines. line \<in> lang trailer_line\<close> \<open>\<forall>line \<in> set lines'. line \<in> lang trailer_line\<close>
    \<open>concat lines @ crlf_octets @ rest = concat lines' @ crlf_octets @ rest'\<close>
  shows \<open>concat lines = concat lines' \<and> rest = rest'\<close>
  using assms
proof (induction lines arbitrary: lines')
  case Nil
  show ?case
  proof (cases lines')
    case Nil
    then show ?thesis using \<open>concat [] @ crlf_octets @ rest = concat lines' @ crlf_octets @ rest'\<close> by simp
  next
    case (Cons line' lines1')
    from Nil.prems(2) Cons have \<open>line' \<in> lang trailer_line\<close> by simp
    then obtain field' where field': \<open>line' = field' @ crlf_octets\<close> \<open>field' \<noteq> []\<close> \<open>\<forall>c \<in> set field'. \<not> is_cr_or_lf c\<close>
      by (rule trailer_line_E)
    from field'(2) obtain c field'_rest where \<open>field' = c # field'_rest\<close> by (cases field') simp_all
    then show ?thesis using Nil.prems(3) Cons field'(1,3) by (simp add: is_cr_or_lf_def)
  qed
next
  case (Cons line lines1)
  from Cons.prems(1) have \<open>line \<in> lang trailer_line\<close> by simp
  then obtain field where field: \<open>line = field @ crlf_octets\<close> \<open>field \<noteq> []\<close> \<open>\<forall>c \<in> set field. \<not> is_cr_or_lf c\<close>
    by (rule trailer_line_E)
  show ?case
  proof (cases lines')
    case Nil
    from field(2) obtain c field_rest where \<open>field = c # field_rest\<close> by (cases field) simp_all
    then show ?thesis using Cons.prems(3) Nil field(1,3) by (simp add: is_cr_or_lf_def)
  next
    case (Cons line' lines1')
    from Cons.prems(2) Cons have \<open>line' \<in> lang trailer_line\<close> by simp
    then obtain field' where field': \<open>line' = field' @ crlf_octets\<close> \<open>field' \<noteq> []\<close> \<open>\<forall>c \<in> set field'. \<not> is_cr_or_lf c\<close>
      by (rule trailer_line_E)
    have eq: \<open>field @ crlf_octets @ (concat lines1 @ crlf_octets @ rest) = field' @ crlf_octets @ (concat lines1' @ crlf_octets @ rest')\<close>
      using Cons.prems(3) Cons field(1) field'(1) by simp
    have split: \<open>field = field' \<and> concat lines1 @ crlf_octets @ rest = concat lines1' @ crlf_octets @ rest'\<close>
      by (rule split_at_first_crlf[OF field(3) field'(3) eq])
    have \<open>concat lines1 = concat lines1' \<and> rest = rest'\<close>
      by (rule Cons.IH[of lines1']) (use Cons.prems Cons split in simp_all)
    then show ?thesis using split field(1) field'(1) Cons by simp
  qed
qed

text \<open>
  A trailer section ends at its first empty line: if @{text \<open>trailer @ CRLF @ rest\<close>} and @{text \<open>trailer' @ CRLF @ rest'\<close>} are the same octets,
  with @{text trailer} and @{text trailer'} trailer sections, then they are the same trailer section followed by the same rest.
  In particular a trailer section never begins with CRLF (unless it is empty) and never contains CRLF CRLF.
\<close>

lemma trailer_section_ends_at_first_empty_line:
  assumes \<open>trailer \<in> lang trailer_section\<close> \<open>trailer' \<in> lang trailer_section\<close>
    \<open>trailer @ crlf_octets @ rest = trailer' @ crlf_octets @ rest'\<close>
  shows \<open>trailer = trailer' \<and> rest = rest'\<close>
proof -
  from assms(1) obtain lines where lines: \<open>trailer = concat lines\<close> \<open>set lines \<subseteq> lang trailer_line\<close>
    by (auto simp: trailer_section_eq_Star Star_def)
  from assms(2) obtain lines' where lines': \<open>trailer' = concat lines'\<close> \<open>set lines' \<subseteq> lang trailer_line\<close>
    by (auto simp: trailer_section_eq_Star Star_def)
  have \<open>concat lines = concat lines' \<and> rest = rest'\<close>
    by (rule trailer_lines_end_at_first_empty_line[of lines lines' rest rest'])
       (use lines lines' assms(3) in \<open>simp_all add: subset_eq\<close>)
  then show ?thesis using lines(1) lines'(1) by simp
qed

subsection \<open>Prefix-freeness\<close>

text \<open>The two ways a chunked body can be decoded, as an elimination rule with the equations spelled out.\<close>

lemma chunked_body_decodes_cases:
  assumes \<open>chunked_body_decodes body content trailer\<close>
  obtains (last_chunk_case) digits ext
    where \<open>digits \<in> lang chunk_size\<close> \<open>hex_value digits = 0\<close> \<open>ext \<in> lang chunk_ext\<close> \<open>trailer \<in> lang trailer_section\<close>
      \<open>body = digits @ ext @ crlf_octets @ trailer @ crlf_octets\<close> \<open>content = []\<close>
  | (data_chunk_case) digits ext data rest rest_content
    where \<open>digits \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close> \<open>data \<in> lang chunk_data\<close> \<open>length data = hex_value digits\<close>
      \<open>chunked_body_decodes rest rest_content trailer\<close>
      \<open>body = digits @ ext @ crlf_octets @ data @ crlf_octets @ rest\<close> \<open>content = data @ rest_content\<close>
  using assms by (cases rule: chunked_body_decodes.cases) blast+

text \<open>
  The theorem, by induction on the derivation of the shorter body. At each step the head of the first chunk of the two bodies is the same (@{text chunk_head_unique}), so they are the
  same kind of step: a last chunk is not a data chunk, because its size is 0 while the size of a data chunk is positive (@{text chunk_data_size_pos});
  two last chunks have the same trailer and nothing after the final CRLF (@{text trailer_section_ends_at_first_empty_line}); two data chunks have the same data
  (@{text length_determines_data}) and the rest of the bodies are decoded by the induction hypothesis.
\<close>

theorem chunked_body_decodes_prefix_free:
  assumes \<open>chunked_body_decodes body content trailer\<close>
  shows \<open>chunked_body_decodes (body @ following) content' trailer' \<Longrightarrow>
    following = [] \<and> content' = content \<and> trailer' = trailer\<close>
  using assms
proof (induction arbitrary: following content' trailer')
  case (decodes_last digits ext trailer)
  from decodes_last.prems show ?case
  proof (cases rule: chunked_body_decodes_cases)
    case (last_chunk_case digits' ext')
    have head: \<open>digits' = digits \<and> ext' = ext \<and> trailer' @ crlf_octets = trailer @ crlf_octets @ following\<close>
      by (rule chunk_head_unique[OF last_chunk_case(1) decodes_last.hyps(1) last_chunk_case(3) decodes_last.hyps(3)])
         (use last_chunk_case(5) in simp)
    have \<open>trailer' = trailer \<and> [] = following\<close>
      by (rule trailer_section_ends_at_first_empty_line[OF last_chunk_case(4) decodes_last.hyps(4)])
         (use head in simp)
    then show ?thesis using last_chunk_case(6) by simp
  next
    case (data_chunk_case digits' ext' data rest rest_content)
    have head: \<open>digits' = digits \<and> ext' = ext \<and> data @ crlf_octets @ rest = trailer @ crlf_octets @ following\<close>
      by (rule chunk_head_unique[OF data_chunk_case(1) decodes_last.hyps(1) data_chunk_case(2) decodes_last.hyps(3)])
         (use data_chunk_case(6) in simp)
    have \<open>0 < hex_value digits'\<close> by (rule chunk_data_size_pos[OF data_chunk_case(3) data_chunk_case(4)])
    then show ?thesis using decodes_last.hyps(2) head by simp
  qed
next
  case (decodes_chunk digits ext data rest content trailer)
  from decodes_chunk.prems show ?case
  proof (cases rule: chunked_body_decodes_cases)
    case (last_chunk_case digits' ext')
    have head: \<open>digits = digits' \<and> ext = ext' \<and> data @ crlf_octets @ rest @ following = trailer' @ crlf_octets\<close>
      by (rule chunk_head_unique[OF decodes_chunk.hyps(1) last_chunk_case(1) decodes_chunk.hyps(2) last_chunk_case(3)])
         (use last_chunk_case(5) in simp)
    have \<open>0 < hex_value digits\<close> by (rule chunk_data_size_pos[OF decodes_chunk.hyps(3) decodes_chunk.hyps(4)])
    then show ?thesis using last_chunk_case(2) head by simp
  next
    case (data_chunk_case digits' ext' data' rest' rest_content)
    have head: \<open>digits = digits' \<and> ext = ext' \<and> data @ crlf_octets @ rest @ following = data' @ crlf_octets @ rest'\<close>
      by (rule chunk_head_unique[OF decodes_chunk.hyps(1) data_chunk_case(1) decodes_chunk.hyps(2) data_chunk_case(2)])
         (use data_chunk_case(6) in simp)
    have same_length: \<open>length data = length data'\<close>
      using decodes_chunk.hyps(4) data_chunk_case(4) head by simp
    have same_data: \<open>data = data' \<and> rest @ following = rest'\<close>
    proof -
      have \<open>data = data' \<and> crlf_octets @ rest @ following = crlf_octets @ rest'\<close>
        by (rule length_determines_data[OF same_length]) (use head in simp)
      then show ?thesis by simp
    qed
    have decodes_rest: \<open>chunked_body_decodes (rest @ following) rest_content trailer'\<close>
      using data_chunk_case(5) same_data by simp
    have \<open>following = [] \<and> rest_content = content \<and> trailer' = trailer\<close>
      by (rule decodes_chunk.IH[OF decodes_rest])
    then show ?thesis using data_chunk_case(7) same_data by simp
  qed
qed

text \<open>
  Consequences. A complete chunked body is decoded in only one way, and no proper prefix of a complete chunked body is itself a complete chunked body.
\<close>

corollary chunked_body_decodes_unique:
  assumes \<open>chunked_body_decodes body content trailer\<close> \<open>chunked_body_decodes body content' trailer'\<close>
  shows \<open>content' = content \<and> trailer' = trailer\<close>
proof -
  have decodes: \<open>chunked_body_decodes (body @ []) content' trailer'\<close> using assms(2) by simp
  have \<open>([] :: octet list) = [] \<and> content' = content \<and> trailer' = trailer\<close>
    by (rule chunked_body_decodes_prefix_free[OF assms(1) decodes])
  then show ?thesis by simp
qed

corollary chunked_body_no_proper_prefix_decodes:
  assumes \<open>chunked_body_decodes body content trailer\<close> \<open>body = prefix @ following\<close> \<open>following \<noteq> []\<close>
  shows \<open>\<not> chunked_body_decodes prefix content' trailer'\<close>
proof (rule notI)
  assume prefix: \<open>chunked_body_decodes prefix content' trailer'\<close>
  have \<open>chunked_body_decodes (prefix @ following) content trailer\<close> using assms(1,2) by simp
  then have \<open>following = []\<close> using chunked_body_decodes_prefix_free[OF prefix] by simp
  with assms(3) show False by simp
qed

text \<open>
  The same in the terms of @{const body_complete} of @{text Framing}: with chunked framing, a body is complete at exactly one place in the stream. For a concrete stream that is
  cut short this replaces the evaluation of @{const chunked_decode_exec} on each prefix (@{text chunked_no_prefix_complete}); it is the hypothesis that
  @{text body_no_complete_prefix_not_well_formed} needs for a chunked body.
\<close>

corollary chunked_body_complete_prefix_free:
  assumes \<open>body_complete Chunked_framing body\<close> \<open>body_complete Chunked_framing (body @ following)\<close>
  shows \<open>following = []\<close>
proof -
  from assms(1) obtain content trailer where \<open>chunked_body_decodes body content trailer\<close>
    by (auto simp: body_complete_def)
  moreover from assms(2) obtain content' trailer' where \<open>chunked_body_decodes (body @ following) content' trailer'\<close>
    by (auto simp: body_complete_def)
  ultimately show ?thesis using chunked_body_decodes_prefix_free by blast
qed

corollary chunked_body_complete_no_proper_prefix_complete:
  assumes \<open>body_complete Chunked_framing body\<close> \<open>body = prefix @ following\<close> \<open>following \<noteq> []\<close>
  shows \<open>\<not> body_complete Chunked_framing prefix\<close>
proof (rule notI)
  assume prefix: \<open>body_complete Chunked_framing prefix\<close>
  have \<open>body_complete Chunked_framing (prefix @ following)\<close> using assms(1,2) by simp
  then have \<open>following = []\<close> by (rule chunked_body_complete_prefix_free[OF prefix])
  with assms(3) show False by simp
qed

end
