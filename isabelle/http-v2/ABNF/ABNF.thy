theory ABNF
  imports Main
begin

section \<open>Deep embedding of ABNF\<close>

text \<open>
  RFC 5234 (ABNF) as extended by RFC 7405 (@{verbatim \<open>%s\<close>} / @{verbatim \<open>%i\<close>} string prefixes).

  A character in ABNF is a non-negative integer (RFC 5234 \<section>2.3). All grammars in this session are over
  octets, i.e.\ Isabelle's 8-bit @{typ char}, so that a string literal such as @{text \<open>''GET''\<close>} is an
  octet list and @{text \<open>CHR 0x0D\<close>} is CR.
\<close>

type_synonym octet = char

text \<open>The code (0..255) of an octet; @{text \<open>CHR 0x41\<close>} has code @{text \<open>0x41\<close>}.\<close>

definition octet_code :: \<open>octet \<Rightarrow> nat\<close> where
  \<open>octet_code c = of_char c\<close>

datatype abnf =
    Eps
  | Range nat nat
  | Alt abnf abnf
  | Seq abnf abnf
  | Rep nat \<open>nat option\<close> abnf

text \<open>
  Constructors, with the RFC 5234 construct each one stands for:
  \<^item> @{text Eps}: the empty string (matches nothing and consumes nothing, e.g.\ @{verbatim \<open>0<x>\<close>}).
  \<^item> @{text \<open>Range lo hi\<close>}: one octet whose code is in @{text \<open>lo..hi\<close>}, @{verbatim \<open>%xLO-HI\<close>} (\<section>3.4).
  \<^item> @{text \<open>Alt a b\<close>}: alternatives @{verbatim \<open>a / b\<close>} (\<section>3.2).
  \<^item> @{text \<open>Seq a b\<close>}: concatenation @{verbatim \<open>a b\<close>} (\<section>3.1).
  \<^item> @{text \<open>Rep lo hi a\<close>}: repetition @{verbatim \<open><lo>*<hi>a\<close>} (\<section>3.6); @{text \<open>hi = None\<close>} means unbounded.

  Notation, chosen so that a transcription can follow the token order of the RFC text:
  \<^item> @{text \<open>a \<oplus> b\<close>} for @{verbatim \<open>a / b\<close>}, infixr, precedence 60 (loosest, but above @{verbatim \<open>=\<close>});
  \<^item> @{text \<open>a \<odot> b\<close>} for the concatenation @{verbatim \<open>a b\<close>}, infixr, precedence 65 (binds tighter than \<oplus>);
  \<^item> function application binds tighter than both, so @{verbatim \<open>*DIGIT SP\<close>} is @{text \<open>Star DIGIT \<odot> SP\<close>}
    and a group @{verbatim \<open>(a / b)\<close>} is written with parentheses, @{text \<open>(a \<oplus> b) \<odot> c\<close>}.
  This matches RFC 5234 \<section>3.10 (concatenation binds tighter than alternation; repetition tighter still).
  Because both operators are associative on languages, the bracketing of chains does not matter semantically.
\<close>

notation Alt (infixr \<open>\<oplus>\<close> 60)
notation Seq (infixr \<open>\<odot>\<close> 65)

subsection \<open>Convenience constructors\<close>

text \<open>
  RFC 5234 \<section>3.6 Variable Repetition: ``The full form is @{verbatim \<open><a>*<b>element\<close>} where @{verbatim \<open><a>\<close>} and
  @{verbatim \<open><b>\<close>} are optional decimal values, indicating at least @{verbatim \<open><a>\<close>} and at most @{verbatim \<open><b>\<close>}
  occurrences of the element. Default values are 0 and infinity so that @{verbatim \<open>*<element>\<close>} allows any number,
  including zero; @{verbatim \<open>1*<element>\<close>} requires at least one; @{verbatim \<open>3*3<element>\<close>} allows exactly 3; and
  @{verbatim \<open>1*2<element>\<close>} allows one or two.''

  The RFC forms map as follows (@{text \<open>Plus\<close>} is already a constant of HOL, hence @{text \<open>Plus1\<close>}):
  \<^item> @{text \<open>Rep_m_n m n a\<close>}: @{verbatim \<open><m>*<n>a\<close>};
  \<^item> @{text \<open>Rep_from m a\<close>}: @{verbatim \<open><m>*a\<close>};  @{text \<open>Rep_upto n a\<close>}: @{verbatim \<open>*<n>a\<close>};
  \<^item> @{text \<open>Star a\<close>}: @{verbatim \<open>*a\<close>};  @{text \<open>Plus1 a\<close>}: @{verbatim \<open>1*a\<close>}.
\<close>

definition Rep_m_n :: \<open>nat \<Rightarrow> nat \<Rightarrow> abnf \<Rightarrow> abnf\<close> where
  \<open>Rep_m_n m n a = Rep m (Some n) a\<close>

definition Rep_from :: \<open>nat \<Rightarrow> abnf \<Rightarrow> abnf\<close> where
  \<open>Rep_from m a = Rep m None a\<close>

definition Rep_upto :: \<open>nat \<Rightarrow> abnf \<Rightarrow> abnf\<close> where
  \<open>Rep_upto n a = Rep 0 (Some n) a\<close>

definition Star :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>Star a = Rep 0 None a\<close>

definition Plus1 :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>Plus1 a = Rep 1 None a\<close>

text \<open>
  RFC 5234 \<section>3.7 Specific Repetition: ``A rule of the form @{verbatim \<open><n>element\<close>} is equivalent to
  @{verbatim \<open><n>*<n>element\<close>}. That is, exactly @{verbatim \<open><n>\<close>} occurrences of @{verbatim \<open><element>\<close>}.
  Thus, @{verbatim \<open>2DIGIT\<close>} is a 2-digit number, and @{verbatim \<open>3ALPHA\<close>} is a string of three alphabetic
  characters.'' Written @{text \<open>Times n a\<close>}.
\<close>

definition Times :: \<open>nat \<Rightarrow> abnf \<Rightarrow> abnf\<close> where
  \<open>Times n a = Rep n (Some n) a\<close>

text \<open>
  RFC 5234 \<section>3.8 Optional Sequence: ``Square brackets enclose an optional element sequence:
  @{verbatim \<open>[foo bar]\<close>} is equivalent to @{verbatim \<open>*1(foo bar)\<close>}.'' Written @{text \<open>Opt a\<close>}.
\<close>

definition Opt :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>Opt a = Rep 0 (Some 1) a\<close>

subsection \<open>Terminal values\<close>

text \<open>
  RFC 5234 \<section>2.3 Terminal Values: ``Terminals are specified by one or more numeric characters [...]
  @{verbatim \<open>CR = %x0D\<close>} [...] A concatenated string of such values is specified compactly, using a period
  (".") to indicate a separation of characters within that value. Hence: @{verbatim \<open>CRLF = %d13.10\<close>}.''

  @{text \<open>Octet c\<close>} is the single octet @{verbatim \<open>%xNN\<close>}; @{text \<open>Octets cs\<close>} is the dotted form
  @{verbatim \<open>%x48.54.54.50\<close>}, written @{text \<open>Octets [CHR 0x48, CHR 0x54, CHR 0x54, CHR 0x50]\<close>}.
\<close>

definition Octet :: \<open>octet \<Rightarrow> abnf\<close> where
  \<open>Octet c = Range (octet_code c) (octet_code c)\<close>

primrec Octets :: \<open>octet list \<Rightarrow> abnf\<close> where
  \<open>Octets [] = Eps\<close>
| \<open>Octets (c # cs) = Octet c \<odot> Octets cs\<close>

text \<open>
  RFC 7405 \<section>2.1: ``Literal text strings in ABNF may be either case sensitive or case insensitive. [...]
  @{verbatim \<open>%s\<close>} = case-sensitive, @{verbatim \<open>%i\<close>} = case-insensitive. [...] having no prefix means that the
  string is case insensitive and is equivalent to having the @{verbatim \<open>%i\<close>} prefix.'' Hence
  @{verbatim \<open>%s"aBc"\<close>} matches only @{verbatim \<open>aBc\<close>}.

  @{text \<open>str s\<close>} is @{verbatim \<open>%s"s"\<close>}: the octets of @{text s} in order, case-sensitively.
\<close>

abbreviation str :: \<open>octet list \<Rightarrow> abnf\<close> where
  \<open>str s \<equiv> Octets s\<close>

text \<open>
  RFC 5234 \<section>2.3: ``ABNF strings are case insensitive and the character set for these strings is US-ASCII.
  Hence: @{verbatim \<open>rulename = "abc"\<close>} and @{verbatim \<open>rulename = "aBc"\<close>} will match "abc", "Abc", "aBc", "abC",
  "ABc", "aBC", "AbC", and "ABC".'' Only the 52 ASCII letters have a case; every other octet (digits, punctuation,
  octets above 0x7F) matches only itself.

  @{text \<open>ci s\<close>} is @{verbatim \<open>"s"\<close>} (equivalently @{verbatim \<open>%i"s"\<close>}).
\<close>

definition ci_octet :: \<open>octet \<Rightarrow> abnf\<close> where
  \<open>ci_octet c =
    (if 0x41 \<le> octet_code c \<and> octet_code c \<le> 0x5A then Octet c \<oplus> Octet (char_of (octet_code c + 0x20))
     else if 0x61 \<le> octet_code c \<and> octet_code c \<le> 0x7A then Octet c \<oplus> Octet (char_of (octet_code c - 0x20))
     else Octet c)\<close>

primrec ci :: \<open>octet list \<Rightarrow> abnf\<close> where
  \<open>ci [] = Eps\<close>
| \<open>ci (c # cs) = ci_octet c \<odot> ci cs\<close>

text \<open>
  Alternatives over single octets, e.g.\ the RFC 9110 rule @{verbatim \<open>"!" / "#" / "$"\<close>} where each
  alternative is a (case-insensitive) one-octet literal. @{text \<open>Any_of cs\<close>} is the alternation of the
  case-sensitive octets @{text cs}; it is only used for characters that have no case (punctuation), where
  @{verbatim \<open>%s\<close>} and the default case-insensitive reading coincide. @{text \<open>Any_of []\<close>} matches nothing.
\<close>

primrec Any_of :: \<open>octet list \<Rightarrow> abnf\<close> where
  \<open>Any_of [] = abnf.Range 1 0\<close>
| \<open>Any_of (c # cs) = Octet c \<oplus> Any_of cs\<close>

section \<open>Language semantics\<close>

text \<open>
  The formal meaning of an ABNF expression is the set of octet lists it matches, following RFC 5234 \<section>3:
  \<^item> \<section>3.1 concatenation: a string is in @{text \<open>Seq a b\<close>} iff it is a string of @{text a} followed by a string of @{text b};
  \<^item> \<section>3.2 alternatives: union;
  \<^item> \<section>3.4 value range: one octet with a code in the range;
  \<^item> \<section>3.6 repetition: a concatenation of at least @{text lo} and at most @{text hi} strings of the element.
\<close>

primrec lang :: \<open>abnf \<Rightarrow> octet list set\<close> where
  \<open>lang Eps = {[]}\<close>
| \<open>lang (Range lo hi) = {[c] | c. lo \<le> octet_code c \<and> octet_code c \<le> hi}\<close>
| \<open>lang (Alt a b) = lang a \<union> lang b\<close>
| \<open>lang (Seq a b) = {u @ v | u v. u \<in> lang a \<and> v \<in> lang b}\<close>
| \<open>lang (Rep lo hi a) =
    {concat ws | ws. set ws \<subseteq> lang a \<and> lo \<le> length ws \<and> (case hi of None \<Rightarrow> True | Some n \<Rightarrow> length ws \<le> n)}\<close>

lemma lang_Octet: \<open>lang (Octet c) = {[c]}\<close>
  by (auto simp: Octet_def octet_code_def)

lemma lang_Octets: \<open>lang (Octets cs) = {cs}\<close>
  by (induction cs) (auto simp: lang_Octet)

section \<open>Executable matcher\<close>

text \<open>
  @{text \<open>rm e w\<close>} lists the possible remainders after matching a prefix of @{text w} with @{text e}.
  For repetition the number of iterations is bounded by a fuel argument, which is sufficient because an empty
  iteration can always be dropped once the minimum is met: the fuel is @{text \<open>max lo (length w)\<close>}.
\<close>

primrec rep_rm ::
  \<open>(octet list \<Rightarrow> octet list list) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option \<Rightarrow> octet list \<Rightarrow> octet list list\<close>
where
  \<open>rep_rm step 0 lo hi w = (if lo = 0 then [w] else [])\<close>
| \<open>rep_rm step (Suc fuel) lo hi w =
    remdups
      ((if lo = 0 then [w] else []) @
       (if hi = Some 0 then []
        else concat (map (rep_rm step fuel (lo - 1) (map_option (\<lambda>n. n - 1) hi)) (step w))))\<close>

primrec rm :: \<open>abnf \<Rightarrow> octet list \<Rightarrow> octet list list\<close> where
  \<open>rm Eps w = [w]\<close>
| \<open>rm (Range lo hi) w =
    (case w of
      [] \<Rightarrow> []
    | c # cs \<Rightarrow> if lo \<le> octet_code c \<and> octet_code c \<le> hi then [cs] else [])\<close>
| \<open>rm (Alt a b) w = remdups (rm a w @ rm b w)\<close>
| \<open>rm (Seq a b) w = remdups (concat (map (rm b) (rm a w)))\<close>
| \<open>rm (Rep lo hi a) w = rep_rm (rm a) (max lo (length w)) lo hi w\<close>

lemma rep_rm_iff:
  assumes step: \<open>\<And>w rest. rest \<in> set (step w) \<longleftrightarrow> (\<exists>pre. pre @ rest = w \<and> pre \<in> L)\<close>
  shows \<open>rest \<in> set (rep_rm step fuel lo hi w) \<longleftrightarrow>
    (\<exists>ws. set ws \<subseteq> L \<and> concat ws @ rest = w \<and> lo \<le> length ws \<and> length ws \<le> fuel \<and>
      (\<forall>n. hi = Some n \<longrightarrow> length ws \<le> n))\<close>
proof (induction fuel arbitrary: lo hi w)
  case 0
  then show ?case
    by (cases \<open>lo = 0\<close>) (auto intro: exI[of _ \<open>[]\<close>])
next
  case (Suc fuel)
  show ?case
  proof
    assume \<open>rest \<in> set (rep_rm step (Suc fuel) lo hi w)\<close>
    then consider
      (stop) \<open>lo = 0\<close> \<open>rest = w\<close>
    | (more) mid where \<open>hi \<noteq> Some 0\<close> \<open>mid \<in> set (step w)\<close>
        \<open>rest \<in> set (rep_rm step fuel (lo - 1) (map_option (\<lambda>n. n - 1) hi) mid)\<close>
      by (auto split: if_splits)
    then show \<open>\<exists>ws. set ws \<subseteq> L \<and> concat ws @ rest = w \<and> lo \<le> length ws \<and> length ws \<le> Suc fuel \<and>
        (\<forall>n. hi = Some n \<longrightarrow> length ws \<le> n)\<close>
    proof cases
      case stop
      then show ?thesis by (auto intro: exI[of _ \<open>[]\<close>])
    next
      case more
      from more(2) step obtain pre where pre: \<open>pre @ mid = w\<close> \<open>pre \<in> L\<close> by blast
      from more(3)[unfolded Suc.IH]
      obtain ws where ws: \<open>set ws \<subseteq> L\<close> \<open>concat ws @ rest = mid\<close> \<open>lo - 1 \<le> length ws\<close>
        \<open>length ws \<le> fuel\<close> \<open>\<forall>n. map_option (\<lambda>n. n - 1) hi = Some n \<longrightarrow> length ws \<le> n\<close>
        by blast
      show ?thesis
      proof (rule exI[of _ \<open>pre # ws\<close>], intro conjI)
        show \<open>set (pre # ws) \<subseteq> L\<close> using pre ws by simp
        show \<open>concat (pre # ws) @ rest = w\<close> using pre ws by simp
        show \<open>lo \<le> length (pre # ws)\<close> using ws by simp
        show \<open>length (pre # ws) \<le> Suc fuel\<close> using ws by simp
        show \<open>\<forall>n. hi = Some n \<longrightarrow> length (pre # ws) \<le> n\<close>
          using ws(5) more(1) by (auto simp: map_option_case split: option.splits)
      qed
    qed
  next
    assume \<open>\<exists>ws. set ws \<subseteq> L \<and> concat ws @ rest = w \<and> lo \<le> length ws \<and> length ws \<le> Suc fuel \<and>
      (\<forall>n. hi = Some n \<longrightarrow> length ws \<le> n)\<close>
    then obtain ws where ws: \<open>set ws \<subseteq> L\<close> \<open>concat ws @ rest = w\<close> \<open>lo \<le> length ws\<close>
      \<open>length ws \<le> Suc fuel\<close> \<open>\<forall>n. hi = Some n \<longrightarrow> length ws \<le> n\<close>
      by blast
    show \<open>rest \<in> set (rep_rm step (Suc fuel) lo hi w)\<close>
    proof (cases ws)
      case Nil
      with ws show ?thesis by simp
    next
      case (Cons pre tail)
      have mid: \<open>concat tail @ rest \<in> set (step w)\<close>
        using step ws Cons by (auto intro: exI[of _ pre])
      have \<open>rest \<in> set (rep_rm step fuel (lo - 1) (map_option (\<lambda>n. n - 1) hi) (concat tail @ rest))\<close>
        unfolding Suc.IH
      proof (rule exI[of _ tail], intro conjI)
        show \<open>set tail \<subseteq> L\<close> using ws Cons by simp
        show \<open>concat tail @ rest = concat tail @ rest\<close> ..
        show \<open>lo - 1 \<le> length tail\<close> using ws Cons by simp
        show \<open>length tail \<le> fuel\<close> using ws Cons by simp
        show \<open>\<forall>n. map_option (\<lambda>n. n - 1) hi = Some n \<longrightarrow> length tail \<le> n\<close>
          using ws Cons by (auto simp: map_option_case split: option.splits)
      qed
      moreover have \<open>hi \<noteq> Some 0\<close> using ws Cons by auto
      ultimately show ?thesis using mid by (auto simp: image_iff)
    qed
  qed
qed

text \<open>Dropping empty iterations: any repetition can be rewritten with at most @{text \<open>max lo (length w)\<close>} iterations.\<close>

lemma length_le_length_concat: \<open>\<forall>x \<in> set xs. x \<noteq> [] \<Longrightarrow> length xs \<le> length (concat xs)\<close>
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases x) auto
qed

lemma concat_filter_nonempty: \<open>concat (filter (\<lambda>x. x \<noteq> []) xs) = concat xs\<close>
  by (induction xs) auto

lemma rep_drop_empty:
  fixes ws :: \<open>octet list list\<close>
  assumes \<open>set ws \<subseteq> L\<close> \<open>concat ws = pre\<close> \<open>lo \<le> length ws\<close> \<open>\<forall>n. hi = Some n \<longrightarrow> length ws \<le> n\<close>
  shows \<open>\<exists>ws'. set ws' \<subseteq> L \<and> concat ws' = pre \<and> lo \<le> length ws' \<and> length ws' \<le> max lo (length pre) \<and>
    (\<forall>n. hi = Some n \<longrightarrow> length ws' \<le> n)\<close>
proof -
  let ?nonempty = \<open>filter (\<lambda>x. x \<noteq> []) ws\<close>
  let ?padding = \<open>replicate (lo - length ?nonempty) ([] :: octet list)\<close>
  have concat_nonempty: \<open>concat ?nonempty = pre\<close>
    using assms(2) by (simp add: concat_filter_nonempty)
  have len_nonempty: \<open>length ?nonempty \<le> length pre\<close>
  proof -
    have \<open>length ?nonempty \<le> length (concat ?nonempty)\<close>
      by (rule length_le_length_concat) auto
    then show ?thesis using concat_nonempty by simp
  qed
  have len_le: \<open>length ?nonempty \<le> length ws\<close> by simp
  show ?thesis
  proof (rule exI[of _ \<open>?nonempty @ ?padding\<close>], intro conjI)
    show \<open>set (?nonempty @ ?padding) \<subseteq> L\<close>
    proof (cases \<open>lo - length ?nonempty = 0\<close>)
      case True
      then show ?thesis using assms(1) by auto
    next
      case False
      then have \<open>length ?nonempty < length ws\<close> using assms(3) by simp
      then have \<open>[] \<in> set ws\<close>
      proof (rule contrapos_pp)
        assume \<open>[] \<notin> set ws\<close>
        then have \<open>filter (\<lambda>x. x \<noteq> []) ws = ws\<close> by (intro filter_True) auto
        then show \<open>\<not> length ?nonempty < length ws\<close> by simp
      qed
      then show ?thesis using assms(1) by auto
    qed
    show \<open>concat (?nonempty @ ?padding) = pre\<close> using concat_nonempty by simp
    show \<open>lo \<le> length (?nonempty @ ?padding)\<close> by simp
    show \<open>length (?nonempty @ ?padding) \<le> max lo (length pre)\<close> using len_nonempty by simp
    show \<open>\<forall>n. hi = Some n \<longrightarrow> length (?nonempty @ ?padding) \<le> n\<close>
    proof (intro allI impI)
      fix n assume \<open>hi = Some n\<close>
      then have \<open>length ws \<le> n\<close> using assms(4) by blast
      then show \<open>length (?nonempty @ ?padding) \<le> n\<close> using assms(3) len_le by (simp; arith)
    qed
  qed
qed

theorem rm_iff: \<open>rest \<in> set (rm e w) \<longleftrightarrow> (\<exists>pre. pre @ rest = w \<and> pre \<in> lang e)\<close>
proof (induction e arbitrary: w rest)
  case Eps
  then show ?case by simp
next
  case (Range lo hi)
  then show ?case
    by (cases w) auto
next
  case (Alt a b)
  then show ?case by auto
next
  case (Seq a b)
  show ?case
  proof
    assume \<open>rest \<in> set (rm (a \<odot> b) w)\<close>
    then obtain mid where mid: \<open>mid \<in> set (rm a w)\<close> \<open>rest \<in> set (rm b mid)\<close> by auto
    from mid(1) Seq.IH(1) obtain u where u: \<open>u @ mid = w\<close> \<open>u \<in> lang a\<close> by blast
    from mid(2) Seq.IH(2) obtain v where v: \<open>v @ rest = mid\<close> \<open>v \<in> lang b\<close> by blast
    have in_seq: \<open>u @ v \<in> lang (a \<odot> b)\<close> using u(2) v(2) by (simp only: lang.simps mem_Collect_eq; blast)
    show \<open>\<exists>pre. pre @ rest = w \<and> pre \<in> lang (a \<odot> b)\<close>
    proof (rule exI[of _ \<open>u @ v\<close>], intro conjI)
      show \<open>(u @ v) @ rest = w\<close> using u(1) v(1) by simp
      show \<open>u @ v \<in> lang (a \<odot> b)\<close> by (rule in_seq)
    qed
  next
    assume \<open>\<exists>pre. pre @ rest = w \<and> pre \<in> lang (a \<odot> b)\<close>
    then obtain u v where uv: \<open>u @ v @ rest = w\<close> \<open>u \<in> lang a\<close> \<open>v \<in> lang b\<close> by auto
    have \<open>v @ rest \<in> set (rm a w)\<close> using Seq.IH(1) uv by auto
    moreover have \<open>rest \<in> set (rm b (v @ rest))\<close> using Seq.IH(2) uv(3) by auto
    ultimately show \<open>rest \<in> set (rm (a \<odot> b) w)\<close> by (auto simp: image_iff)
  qed
next
  case (Rep lo hi a)
  have step: \<open>\<And>w rest. rest \<in> set (rm a w) \<longleftrightarrow> (\<exists>pre. pre @ rest = w \<and> pre \<in> lang a)\<close>
    by (rule Rep.IH)
  show ?case
  proof
    assume \<open>rest \<in> set (rm (Rep lo hi a) w)\<close>
    then have in_rep: \<open>rest \<in> set (rep_rm (rm a) (max lo (length w)) lo hi w)\<close> by simp
    from in_rep[unfolded rep_rm_iff[OF step]] obtain ws where ws: \<open>set ws \<subseteq> lang a\<close> \<open>concat ws @ rest = w\<close>
      \<open>lo \<le> length ws\<close> \<open>length ws \<le> max lo (length w)\<close> \<open>\<forall>n. hi = Some n \<longrightarrow> length ws \<le> n\<close>
      by (elim exE conjE) simp
    then show \<open>\<exists>pre. pre @ rest = w \<and> pre \<in> lang (Rep lo hi a)\<close>
      by (auto intro!: exI[of _ \<open>concat ws\<close>] exI[of _ ws] split: option.splits)
  next
    assume \<open>\<exists>pre. pre @ rest = w \<and> pre \<in> lang (Rep lo hi a)\<close>
    then obtain pre ws where pre: \<open>pre @ rest = w\<close> \<open>pre = concat ws\<close> \<open>set ws \<subseteq> lang a\<close>
      \<open>lo \<le> length ws\<close> \<open>\<forall>n. hi = Some n \<longrightarrow> length ws \<le> n\<close>
      by (auto split: option.splits)
    from rep_drop_empty[OF pre(3) pre(2)[symmetric] pre(4,5)]
    obtain ws' where ws': \<open>set ws' \<subseteq> lang a\<close> \<open>concat ws' = pre\<close> \<open>lo \<le> length ws'\<close>
      \<open>length ws' \<le> max lo (length pre)\<close> \<open>\<forall>n. hi = Some n \<longrightarrow> length ws' \<le> n\<close>
      by blast
    have \<open>max lo (length pre) \<le> max lo (length w)\<close> using pre(1) by auto
    with ws' have \<open>length ws' \<le> max lo (length w)\<close> by simp
    then have \<open>rest \<in> set (rep_rm (rm a) (max lo (length w)) lo hi w)\<close>
      unfolding rep_rm_iff[OF step]
      using ws' pre(1) by (auto intro!: exI[of _ ws'])
    then show \<open>rest \<in> set (rm (Rep lo hi a) w)\<close> by simp
  qed
qed

theorem lang_iff_rm: \<open>w \<in> lang e \<longleftrightarrow> [] \<in> set (rm e w)\<close>
  by (simp add: rm_iff)

text \<open>
  Examples use @{thm lang_iff_rm} to turn membership into a computation with @{command value}/@{method eval}.
\<close>

section \<open>Examples\<close>

lemma \<open>''abc'' \<in> lang (str ''abc'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''abd'' \<notin> lang (str ''abc'')\<close>
  by (subst lang_iff_rm) eval

text \<open>Case sensitivity: RFC 7405 @{verbatim \<open>%s"aBc"\<close>} versus the RFC 5234 default @{verbatim \<open>"aBc"\<close>}.\<close>

lemma \<open>''aBc'' \<in> lang (str ''aBc'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''abc'' \<notin> lang (str ''aBc'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''AbC'' \<in> lang (ci ''aBc'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''ABC'' \<in> lang (ci ''aBc'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''ab'' \<notin> lang (ci ''aBc'')\<close>
  by (subst lang_iff_rm) eval

text \<open>Only ASCII letters fold: @{verbatim \<open>@\<close>} (0x40) and @{verbatim \<open>[\<close>} (0x5B) are not the letters adjacent in code.\<close>

lemma \<open>''`'' \<notin> lang (ci ''@'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''['' \<notin> lang (ci ''{'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''@'' \<in> lang (ci ''@'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''1'' \<in> lang (ci ''1'')\<close>
  by (subst lang_iff_rm) eval

text \<open>Alternatives and concatenation.\<close>

lemma \<open>''b'' \<in> lang (str ''a'' \<oplus> str ''b'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''c'' \<notin> lang (str ''a'' \<oplus> str ''b'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''aba'' \<in> lang (str ''a'' \<odot> str ''b'' \<odot> str ''a'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''ab'' \<notin> lang (str ''a'' \<odot> str ''b'' \<odot> str ''a'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''abc'' \<notin> lang (str ''a'' \<odot> str ''b'' \<oplus> str ''c'' \<odot> str ''d'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''cd'' \<in> lang (str ''a'' \<odot> str ''b'' \<oplus> str ''c'' \<odot> str ''d'')\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''ad'' \<notin> lang (str ''a'' \<odot> str ''b'' \<oplus> str ''c'' \<odot> str ''d'')\<close>
  by (subst lang_iff_rm) eval

text \<open>Value ranges: @{verbatim \<open>%x30-39\<close>} is the digits.\<close>

lemma \<open>''0'' \<in> lang (Range 0x30 0x39)\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''9'' \<in> lang (Range 0x30 0x39)\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''/'' \<notin> lang (Range 0x30 0x39)\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'':'' \<notin> lang (Range 0x30 0x39)\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'''' \<notin> lang (Range 0x30 0x39)\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''12'' \<notin> lang (Range 0x30 0x39)\<close>
  by (subst lang_iff_rm) eval

text \<open>Dotted octet concatenation @{verbatim \<open>%x48.54.54.50\<close>} equals @{verbatim \<open>%s"HTTP"\<close>}.\<close>

lemma \<open>lang (Octets [CHR 0x48, CHR 0x54, CHR 0x54, CHR 0x50]) = lang (str ''HTTP'')\<close>
  by (simp add: lang_Octets)

text \<open>Repetition: @{verbatim \<open>3DIGIT\<close>}, @{verbatim \<open>1*DIGIT\<close>}, @{verbatim \<open>*DIGIT\<close>}, @{verbatim \<open>1*2DIGIT\<close>}, @{verbatim \<open>[DIGIT]\<close>}.\<close>

lemma \<open>''123'' \<in> lang (Times 3 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''12'' \<notin> lang (Times 3 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''1234'' \<notin> lang (Times 3 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'''' \<notin> lang (Plus1 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''0'' \<in> lang (Plus1 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''20260'' \<in> lang (Plus1 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''12a'' \<notin> lang (Plus1 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'''' \<in> lang (Star (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''007'' \<in> lang (Star (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'''' \<in> lang (Rep_m_n 0 3 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''12'' \<in> lang (Rep_m_n 1 2 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''123'' \<notin> lang (Rep_m_n 1 2 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'''' \<notin> lang (Rep_m_n 1 2 (Range 0x30 0x39))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'''' \<in> lang (Opt (str ''ab''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''ab'' \<in> lang (Opt (str ''ab''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''abab'' \<notin> lang (Opt (str ''ab''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''a'' \<notin> lang (Opt (str ''ab''))\<close>
  by (subst lang_iff_rm) eval

text \<open>@{verbatim \<open>0<x>\<close>} matches only the empty string, and an empty iteration may not be used to satisfy a minimum.\<close>

lemma \<open>'''' \<in> lang (Times 0 (str ''x''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''x'' \<notin> lang (Times 0 (str ''x''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>'''' \<in> lang (Times 2 (Opt (str ''x'')))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''x'' \<in> lang (Times 2 (Opt (str ''x'')))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''xxx'' \<notin> lang (Times 2 (Opt (str ''x'')))\<close>
  by (subst lang_iff_rm) eval

text \<open>Nested repetition with ambiguity, as in @{verbatim \<open>*(WSP / CRLF WSP)\<close>}-style rules.\<close>

lemma \<open>''aaaa'' \<in> lang (Star (str ''a'' \<oplus> str ''aa''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''aab'' \<notin> lang (Star (str ''a'' \<oplus> str ''aa''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''abab'' \<in> lang (Star (str ''ab'' \<oplus> Eps))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''!#'' \<in> lang (Star (Any_of ''!#''))\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''!$'' \<notin> lang (Star (Any_of ''!#''))\<close>
  by (subst lang_iff_rm) eval

end
