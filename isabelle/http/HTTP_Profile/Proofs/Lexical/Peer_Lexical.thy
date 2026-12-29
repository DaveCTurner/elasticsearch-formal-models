theory Peer_Lexical
  imports Peer_Reading HTTP_Spec.Bare_LF_Stream
begin

section \<open>Lexical facts: which octets a grammatical request can contain\<close>

text \<open>
  The anti-smuggling proof (theory @{text Peer_Boundary}) rests on one observation: a request that the profile accepts has, after the lenient repairs of the profile, a head made of
  grammatical lines, and the grammar leaves out exactly the octets that the repairs of a peer act on (CR, LF and NUL inside a line, SP or HTAB at the start of a header line). So a repair of a
  peer ``never fires'' on a profile-accepted stream: the octets it would act on are not there. This theory collects the facts about the grammar that this needs, as lemmas about the
  words of the ABNF rules.

  \<^item> @{text abnf_nonempty}: an ABNF expression without the empty word, so that a method or a request-target is not empty.
  \<^item> @{text no_sep_ctl}: no SP, HTAB, VT, FF, CR, LF, NUL (the separators of a lenient request-line and the control octets a peer replaces).
  \<^item> The facts about a field line (@{text field_line_facts}) and about the words of a request line.
  \<^item> @{text crlf_free}: a line without CRLF, with uniqueness of the split of a text into CRLF-terminated lines.
\<close>

subsection \<open>Words of the grammar that are not empty\<close>

primrec abnf_nonempty :: \<open>abnf \<Rightarrow> bool\<close> where
  \<open>abnf_nonempty Eps = False\<close>
| \<open>abnf_nonempty (Range lo hi) = True\<close>
| \<open>abnf_nonempty (Alt a b) = (abnf_nonempty a \<and> abnf_nonempty b)\<close>
| \<open>abnf_nonempty (Seq a b) = (abnf_nonempty a \<or> abnf_nonempty b)\<close>
| \<open>abnf_nonempty (Rep lo hi a) = (1 \<le> lo \<and> abnf_nonempty a)\<close>

lemma abnf_nonempty_lang: \<open>abnf_nonempty a \<Longrightarrow> w \<in> lang a \<Longrightarrow> w \<noteq> []\<close>
proof (induction a arbitrary: w)
  case Eps then show ?case by simp
next
  case (Range lo hi) then show ?case by auto
next
  case (Alt a b) then show ?case by auto
next
  case (Seq a b) then show ?case by auto
next
  case (Rep lo hi a)
  from Rep.prems(2) obtain ws where ws: \<open>w = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> \<open>lo \<le> length ws\<close> by auto
  from Rep.prems(1) have \<open>1 \<le> lo\<close> \<open>abnf_nonempty a\<close> by simp_all
  from ws(3) \<open>1 \<le> lo\<close> obtain x xs where \<open>ws = x # xs\<close> by (cases ws) auto
  with ws(2) have \<open>x \<in> lang a\<close> by simp
  from Rep.IH[OF \<open>abnf_nonempty a\<close> this] show ?case using ws(1) \<open>ws = x # xs\<close> by simp
qed

definition separator_or_control :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>separator_or_control c \<longleftrightarrow> c = sp_octet \<or> c = htab_octet \<or> c = vt_octet \<or> c = ff_octet \<or> c = cr_octet \<or> c = lf_octet \<or> c = nul_octet\<close>

definition ctl_octet :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>ctl_octet c \<longleftrightarrow> c = cr_octet \<or> c = lf_octet \<or> c = nul_octet\<close>

lemma token_nonnull: \<open>abnf_nonempty token\<close>
  unfolding token_def Plus1_def by eval

lemma token_no_sep_ctl: \<open>octets_satisfy (\<lambda>c. \<not> separator_or_control c) token\<close>
  unfolding token_def Plus1_def separator_or_control_def by eval

lemma token_no_colon: \<open>octets_satisfy (\<lambda>c. c \<noteq> colon_octet) token\<close>
  unfolding token_def Plus1_def by eval

lemma request_target_nonnull: \<open>abnf_nonempty request_target\<close>
  unfolding request_target_def by eval

lemma request_target_no_sep_ctl: \<open>octets_satisfy (\<lambda>c. \<not> separator_or_control c) request_target\<close>
  unfolding request_target_def separator_or_control_def by eval

lemma field_value_no_ctl: \<open>octets_satisfy (\<lambda>c. \<not> ctl_octet c) field_value\<close>
  unfolding field_value_def ctl_octet_def by eval

lemma OWS_no_ctl: \<open>octets_satisfy (\<lambda>c. ows_octet c) OWS\<close>
  unfolding OWS_def ows_octet_def by eval

lemma method_facts:
  assumes \<open>m \<in> lang method\<close>
  shows \<open>m \<noteq> []\<close> \<open>\<forall>c \<in> set m. \<not> separator_or_control c\<close>
  using assms abnf_nonempty_lang[OF token_nonnull] octets_satisfy_lang[OF token_no_sep_ctl] unfolding method_def by blast+

lemma target_facts:
  assumes \<open>t \<in> lang request_target\<close>
  shows \<open>t \<noteq> []\<close> \<open>\<forall>c \<in> set t. \<not> separator_or_control c\<close>
  using assms abnf_nonempty_lang[OF request_target_nonnull] octets_satisfy_lang[OF request_target_no_sep_ctl] by blast+

lemma ows_not_ctl: \<open>ows_octet c \<Longrightarrow> \<not> ctl_octet c\<close>
  unfolding ows_octet_def ctl_octet_def by (erule disjE; simp)

subsection \<open>Field lines\<close>

lemma field_line_facts:
  assumes \<open>parses_field_line l nv\<close>
  shows \<open>l \<noteq> []\<close> \<open>\<not> starts_ws l\<close> \<open>\<forall>c \<in> set l. \<not> ctl_octet c\<close>
proof -
  obtain n v where nv: \<open>nv = (n, v)\<close> by (cases nv)
  from assms nv obtain o1 o2 where p: \<open>n \<in> lang field_name\<close> \<open>v \<in> lang field_value\<close> \<open>o1 \<in> lang OWS\<close> \<open>o2 \<in> lang OWS\<close>
    \<open>l = n @ colon_octet # o1 @ v @ o2\<close> by (auto elim: parses_field_line_E)
  have n1: \<open>n \<noteq> []\<close> using abnf_nonempty_lang[OF token_nonnull] p(1) unfolding field_name_def .
  have n2: \<open>\<forall>c \<in> set n. \<not> separator_or_control c\<close> using octets_satisfy_lang[OF token_no_sep_ctl] p(1) unfolding field_name_def .
  have v1: \<open>\<forall>c \<in> set v. \<not> ctl_octet c\<close> using octets_satisfy_lang[OF field_value_no_ctl p(2)] .
  have o1': \<open>\<forall>c \<in> set o1. ows_octet c\<close> using octets_satisfy_lang[OF OWS_no_ctl p(3)] .
  have o2': \<open>\<forall>c \<in> set o2. ows_octet c\<close> using octets_satisfy_lang[OF OWS_no_ctl p(4)] .
  show \<open>l \<noteq> []\<close> using p(5) by simp
  from n1 obtain a n' where \<open>n = a # n'\<close> by (cases n) auto
  with n2 have \<open>\<not> separator_or_control a\<close> by simp
  then have \<open>\<not> ows_octet a\<close> unfolding separator_or_control_def ows_octet_def by simp
  then show \<open>\<not> starts_ws l\<close> using p(5) \<open>n = a # n'\<close> unfolding starts_ws_def by simp
  have \<open>\<forall>c \<in> set n. \<not> ctl_octet c\<close> using n2 unfolding separator_or_control_def ctl_octet_def by auto
  moreover have \<open>\<forall>c \<in> set o1. \<not> ctl_octet c\<close> \<open>\<forall>c \<in> set o2. \<not> ctl_octet c\<close>
    using o1' o2' ows_not_ctl by blast+
  moreover have \<open>\<not> ctl_octet colon_octet\<close> unfolding ctl_octet_def by simp
  ultimately show \<open>\<forall>c \<in> set l. \<not> ctl_octet c\<close> unfolding p(5) using v1 by (simp add: ball_Un)
qed

subsection \<open>Lines without CRLF\<close>

text \<open>
  A text is split into lines at CRLF. If the lines themselves contain no CRLF (and no LF at all, for the lines of a head: see @{text lf_free}) the split is unique.
\<close>

definition lf_free :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>lf_free l \<longleftrightarrow> lf_octet \<notin> set l\<close>

lemma lf_free_unique_line:
  assumes \<open>lf_free l1\<close> \<open>lf_free l2\<close> \<open>l1 @ crlf_octets @ r1 = l2 @ crlf_octets @ r2\<close>
  shows \<open>l1 = l2 \<and> r1 = r2\<close>
proof -
  have e: \<open>(l1 @ [cr_octet]) @ [lf_octet] @ r1 = (l2 @ [cr_octet]) @ [lf_octet] @ r2\<close> using assms(3) by simp
  have c1: \<open>lf_octet \<notin> set (l1 @ [cr_octet])\<close> using assms(1) unfolding lf_free_def by simp
  have c2: \<open>lf_octet \<notin> set (l2 @ [cr_octet])\<close> using assms(2) unfolding lf_free_def by simp
  from first_lf_unique[OF c1 c2 e] have \<open>l1 @ [cr_octet] = l2 @ [cr_octet]\<close> .
  moreover from assms(3) have \<open>l1 @ [cr_octet] = l2 @ [cr_octet] \<Longrightarrow> r1 = r2\<close> by auto
  ultimately show ?thesis by auto
qed

lemma empty_line_clash:
  assumes \<open>crlf_octets @ b1 = l @ crlf_octets @ r\<close> \<open>l \<noteq> []\<close> \<open>lf_free l\<close>
  shows \<open>P\<close>
proof -
  from assms(2) obtain c l' where l: \<open>l = c # l'\<close> by (cases l) auto
  with assms(1) have c: \<open>c = cr_octet\<close> and r: \<open>lf_octet # b1 = l' @ crlf_octets @ r\<close> by simp_all
  show ?thesis
  proof (cases l')
    case Nil then show ?thesis using r by simp
  next
    case (Cons d l'')
    with r have \<open>d = lf_octet\<close> by simp
    with assms(3) l Cons show ?thesis unfolding lf_free_def by simp
  qed
qed

text \<open>The render of a list of lines (each followed by CRLF) with the empty line and the body, unique for lines that are non-empty and LF-free.\<close>

lemma render_lines_unique:
  assumes \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) ls1\<close> \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) ls2\<close>
    \<open>render_lines ls1 @ crlf_octets @ b1 = render_lines ls2 @ crlf_octets @ b2\<close>
  shows \<open>ls1 = ls2 \<and> b1 = b2\<close>
  using assms
proof (induction ls1 arbitrary: ls2)
  case Nil
  then show ?case
  proof (cases ls2)
    case Nil then show ?thesis using Nil.prems by (simp add: render_lines_def)
  next
    case (Cons l2 ls2')
    with Nil.prems have \<open>crlf_octets @ b1 = l2 @ crlf_octets @ render_lines ls2' @ crlf_octets @ b2\<close> by (simp add: render_lines_def)
    moreover from Nil.prems Cons have \<open>l2 \<noteq> []\<close> \<open>lf_free l2\<close> by simp_all
    ultimately show ?thesis by (rule empty_line_clash)
  qed
next
  case (Cons l1 ls1')
  then show ?case
  proof (cases ls2)
    case Nil
    with Cons.prems have \<open>l1 @ crlf_octets @ render_lines ls1' @ crlf_octets @ b1 = crlf_octets @ b2\<close> by (simp add: render_lines_def)
    moreover from Cons.prems have \<open>l1 \<noteq> []\<close> \<open>lf_free l1\<close> by simp_all
    ultimately show ?thesis by (rule empty_line_clash[OF sym])
  next
    case (Cons l2 ls2')
    with Cons.prems(3) have \<open>l1 @ crlf_octets @ (render_lines ls1' @ crlf_octets @ b1) = l2 @ crlf_octets @ (render_lines ls2' @ crlf_octets @ b2)\<close>
      by (simp add: render_lines_def)
    moreover from Cons.prems Cons have \<open>lf_free l1\<close> \<open>lf_free l2\<close> by simp_all
    ultimately have \<open>l1 = l2\<close> \<open>render_lines ls1' @ crlf_octets @ b1 = render_lines ls2' @ crlf_octets @ b2\<close>
      using lf_free_unique_line by blast+
    with Cons.IH[of ls2'] Cons.prems Cons show ?thesis by simp
  qed
qed

end
