theory Request_Unique
  imports Request_Model
begin

section \<open>Uniqueness of the decomposition of a request\<close>

text \<open>
  @{text parses_request_unique}: a raw octet string has at most one decomposition into an @{typ http_request}. The proof rests on lexical facts about the grammar:

  \<^item> the method, the request-target and the HTTP-version contain no SP and no CR, so the request-line ends at the first CR and its parts are separated by the first two SP;
  \<^item> a field line contains a colon, so it is not empty, and no CR, so the first empty line ends the header section and each field line ends at the first CRLF;
  \<^item> a field-name contains no colon; a field-value is empty or starts and ends with a non-whitespace octet, so the optional whitespace around it is exactly the
    maximal run of SP and HTAB on each side (the ambiguity of @{verbatim \<open>OWS field-value OWS\<close>} is only apparent).

  Nothing here depends on the leniency options: they act on the raw octets before the grammar (@{const normalise}).
\<close>

subsection \<open>Octets that cannot occur in a rule\<close>

primrec avoids :: \<open>octet \<Rightarrow> abnf \<Rightarrow> bool\<close> where
  \<open>avoids c Eps = True\<close>
| \<open>avoids c (abnf.Range lo hi) = (\<not> (lo \<le> octet_code c \<and> octet_code c \<le> hi))\<close>
| \<open>avoids c (a \<oplus> b) = (avoids c a \<and> avoids c b)\<close>
| \<open>avoids c (a \<odot> b) = (avoids c a \<and> avoids c b)\<close>
| \<open>avoids c (Rep lo hi a) = avoids c a\<close>

lemma avoids_lang: \<open>avoids c a \<Longrightarrow> w \<in> lang a \<Longrightarrow> c \<notin> set w\<close>
proof (induction a arbitrary: w)
  case (Rep lo hi a)
  then obtain ws where \<open>w = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> by auto
  with Rep.IH Rep.prems(1) show ?case by auto
qed auto

lemma avoids_tokens: \<open>avoids sp_octet token\<close> \<open>avoids cr_octet token\<close> \<open>avoids colon_octet token\<close>
  by eval+

lemma avoids_request_target: \<open>avoids sp_octet request_target\<close> \<open>avoids cr_octet request_target\<close>
  by eval+

lemma avoids_HTTP_version: \<open>avoids cr_octet HTTP_version\<close>
  by eval

lemma avoids_field_value: \<open>avoids cr_octet field_value\<close>
  by eval

lemma avoids_OWS: \<open>avoids cr_octet OWS\<close>
  by eval

subsection \<open>Whitespace around a field value\<close>

lemma lang_OWS_ows: \<open>w \<in> lang OWS \<Longrightarrow> \<forall>c \<in> set w. ows_octet c\<close>
proof -
  assume \<open>w \<in> lang OWS\<close>
  then obtain ws where wc: \<open>w = concat ws\<close> and ok: \<open>\<forall>x \<in> set ws. x \<in> lang SP \<or> x \<in> lang HTAB\<close>
    unfolding OWS_def Star_def by auto
  show ?thesis
  proof (rule ballI)
    fix c assume cin: \<open>c \<in> set w\<close>
    have \<open>\<exists>x \<in> set ws. c \<in> set x\<close> using cin wc by (simp only: set_concat Union_iff image_iff, blast)
    then obtain x where xin: \<open>x \<in> set ws\<close> and cx: \<open>c \<in> set x\<close> by (rule bexE)
    from bspec[OF ok xin] show \<open>ows_octet c\<close>
    proof (rule disjE)
      assume \<open>x \<in> lang SP\<close>
      then have xe: \<open>x = [CHR 0x20]\<close> unfolding SP_def lang_Octet by (rule singletonD)
      have \<open>c \<in> {CHR 0x20}\<close> using cx unfolding xe by (simp only: list.set)
      then show ?thesis unfolding ows_octet_def by (rule disjI1[OF singletonD])
    next
      assume \<open>x \<in> lang HTAB\<close>
      then have xe: \<open>x = [CHR 0x09]\<close> unfolding HTAB_def lang_Octet by (rule singletonD)
      have \<open>c \<in> {CHR 0x09}\<close> using cx unfolding xe by (simp only: list.set)
      then show ?thesis unfolding ows_octet_def by (rule disjI2[OF singletonD])
    qed
  qed
qed

lemma lang_field_vchar_E: \<open>w \<in> lang field_vchar \<Longrightarrow> \<exists>c. w = [c] \<and> \<not> ows_octet c\<close>
proof -
  assume \<open>w \<in> lang field_vchar\<close>
  then obtain c where c: \<open>w = [c]\<close> \<open>0x21 \<le> octet_code c \<and> octet_code c \<le> 0x7E \<or> 0x80 \<le> octet_code c \<and> octet_code c \<le> 0xFF\<close>
    unfolding field_vchar_def VCHAR_def obs_text_def by (simp only: lang.simps) blast
  have codes: \<open>octet_code sp_octet = 0x20\<close> \<open>octet_code htab_octet = 9\<close> by eval+
  have \<open>\<not> ows_octet c\<close>
  proof
    assume \<open>ows_octet c\<close>
    then have \<open>octet_code c = 0x20 \<or> octet_code c = 9\<close> unfolding ows_octet_def using codes by metis
    with c(2) show False by auto
  qed
  with c(1) show ?thesis by blast
qed

lemma lang_Opt_E: \<open>w \<in> lang (Opt a) \<Longrightarrow> w = [] \<or> w \<in> lang a\<close>
proof -
  assume \<open>w \<in> lang (Opt a)\<close>
  then obtain ws where \<open>w = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> \<open>length ws \<le> 1\<close>
    unfolding Opt_def by (simp only: lang.simps option.case) blast
  then show ?thesis by (cases ws) auto
qed

definition outer_not_ows :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>outer_not_ows w \<longleftrightarrow> w \<noteq> [] \<and> \<not> ows_octet (hd w) \<and> \<not> ows_octet (last w)\<close>

lemma field_content_outer: \<open>w \<in> lang field_content \<Longrightarrow> outer_not_ows w\<close>
proof -
  assume \<open>w \<in> lang field_content\<close>
  then obtain first rest where w: \<open>w = first @ rest\<close> \<open>first \<in> lang field_vchar\<close>
    \<open>rest \<in> lang (Opt (Plus1 (SP \<oplus> HTAB \<oplus> field_vchar) \<odot> field_vchar))\<close>
    unfolding field_content_def by auto
  from w(2) obtain c where c: \<open>first = [c]\<close> \<open>\<not> ows_octet c\<close> using lang_field_vchar_E by blast
  from lang_Opt_E[OF w(3)] show ?thesis
  proof
    assume \<open>rest = []\<close>
    with w(1) c show ?thesis by (simp add: outer_not_ows_def)
  next
    assume \<open>rest \<in> lang (Plus1 (SP \<oplus> HTAB \<oplus> field_vchar) \<odot> field_vchar)\<close>
    then obtain mid end_octets where \<open>rest = mid @ end_octets\<close> \<open>end_octets \<in> lang field_vchar\<close> by auto
    then obtain d where d: \<open>end_octets = [d]\<close> \<open>\<not> ows_octet d\<close> using lang_field_vchar_E by blast
    with w(1) c \<open>rest = mid @ end_octets\<close> show ?thesis by (simp add: outer_not_ows_def)
  qed
qed

lemma field_value_outer: \<open>w \<in> lang field_value \<Longrightarrow> w = [] \<or> outer_not_ows w\<close>
proof -
  assume \<open>w \<in> lang field_value\<close>
  then obtain ws where ws: \<open>w = concat ws\<close> \<open>\<forall>x \<in> set ws. outer_not_ows x\<close>
    unfolding field_value_def Star_def using field_content_outer by auto
  have \<open>concat ws = [] \<or> outer_not_ows (concat ws)\<close> if \<open>\<forall>x \<in> set ws. outer_not_ows x\<close> for ws
    using that
  proof (induction ws)
    case Nil
    then show ?case by simp
  next
    case (Cons x xs)
    then show ?case
      by (cases \<open>concat xs = []\<close>) (auto simp: outer_not_ows_def)
  qed
  with ws show ?thesis by blast
qed

lemma trim_ows_surround:
  assumes \<open>\<forall>c \<in> set ows1. ows_octet c\<close> \<open>\<forall>c \<in> set ows2. ows_octet c\<close> \<open>field_val = [] \<or> outer_not_ows field_val\<close>
  shows \<open>trim_ows (ows1 @ field_val @ ows2) = field_val\<close>
proof (cases \<open>field_val = []\<close>)
  case True
  have "dropWhile ows_octet (rev ows2 @ rev ows1) = []"
    by (rule iffD2[OF dropWhile_eq_Nil_conv]) (use assms(1,2) in auto)
  then have "rtrim_ows (ows1 @ field_val @ ows2) = []"
    using True by (simp add: rtrim_ows_def)
  then show ?thesis
    using True by (simp add: trim_ows_def ltrim_ows_def)
next
  case False
  with assms(3) have ends: \<open>\<not> ows_octet (hd field_val)\<close> \<open>\<not> ows_octet (last field_val)\<close> by (simp_all add: outer_not_ows_def)
  from False obtain init_v last_v where v: \<open>field_val = init_v @ [last_v]\<close> by (auto intro: rev_exhaust)
  with ends(2) have last_v: \<open>\<not> ows_octet last_v\<close> by simp
  have rt: \<open>rtrim_ows (ows1 @ field_val @ ows2) = ows1 @ field_val\<close>
    using assms(2) last_v by (simp add: rtrim_ows_def v dropWhile_append)
  from False ends(1) obtain first_v rest_v where w: \<open>field_val = first_v # rest_v\<close> \<open>\<not> ows_octet first_v\<close>
    by (cases field_val) auto
  have \<open>ltrim_ows (ows1 @ field_val) = field_val\<close>
    using assms(1) w by (simp add: ltrim_ows_def dropWhile_append)
  with rt show ?thesis by (simp add: trim_ows_def)
qed

subsection \<open>Splitting at a delimiter\<close>

lemma split_at_delimiter:
  assumes \<open>x \<notin> set a\<close> \<open>x \<notin> set b\<close> \<open>a @ x # r = b @ x # s\<close>
  shows \<open>a = b \<and> r = s\<close>
  using assms
proof (induction a arbitrary: b)
  case Nil
  then show ?case by (cases b) auto
next
  case (Cons c a)
  then show ?case by (cases b) auto
qed

subsection \<open>Field lines\<close>

lemma parses_field_line_E:
  assumes \<open>parses_field_line line (name, field_val)\<close>
  obtains ows1 ows2 where \<open>name \<in> lang field_name\<close> \<open>field_val \<in> lang field_value\<close> \<open>ows1 \<in> lang OWS\<close> \<open>ows2 \<in> lang OWS\<close>
    \<open>line = name @ colon_octet # ows1 @ field_val @ ows2\<close>
  using assms unfolding parses_field_line_def by auto

lemma parses_field_line_no_cr:
  assumes \<open>parses_field_line line nv\<close>
  shows \<open>cr_octet \<notin> set line\<close>
proof -
  obtain name field_val where nv: \<open>nv = (name, field_val)\<close> by (cases nv)
  from assms nv obtain ows1 ows2 where p: \<open>name \<in> lang field_name\<close> \<open>field_val \<in> lang field_value\<close> \<open>ows1 \<in> lang OWS\<close> \<open>ows2 \<in> lang OWS\<close>
    \<open>line = name @ colon_octet # ows1 @ field_val @ ows2\<close>
    by (auto elim: parses_field_line_E)
  have \<open>cr_octet \<notin> set name\<close> using avoids_lang[OF avoids_tokens(2)] p(1) by (simp add: field_name_def)
  moreover have \<open>cr_octet \<notin> set field_val\<close> using avoids_lang[OF avoids_field_value p(2)] .
  moreover have \<open>cr_octet \<notin> set ows1\<close> \<open>cr_octet \<notin> set ows2\<close> using avoids_lang[OF avoids_OWS] p(3,4) by blast+
  ultimately show ?thesis using p(5) by auto
qed

lemma parses_field_line_nonempty: \<open>parses_field_line line nv \<Longrightarrow> line \<noteq> []\<close>
  unfolding parses_field_line_def by (cases nv) auto

lemma parses_field_line_unique:
  assumes \<open>parses_field_line line nv1\<close> \<open>parses_field_line line nv2\<close>
  shows \<open>nv1 = nv2\<close>
proof -
  obtain n1 v1 where nv1: \<open>nv1 = (n1, v1)\<close> by (cases nv1)
  obtain n2 v2 where nv2: \<open>nv2 = (n2, v2)\<close> by (cases nv2)
  from assms nv1 obtain a1 b1 where p1: \<open>n1 \<in> lang field_name\<close> \<open>v1 \<in> lang field_value\<close> \<open>a1 \<in> lang OWS\<close> \<open>b1 \<in> lang OWS\<close>
    \<open>line = n1 @ colon_octet # a1 @ v1 @ b1\<close>
    by (auto elim: parses_field_line_E)
  from assms nv2 obtain a2 b2 where p2: \<open>n2 \<in> lang field_name\<close> \<open>v2 \<in> lang field_value\<close> \<open>a2 \<in> lang OWS\<close> \<open>b2 \<in> lang OWS\<close>
    \<open>line = n2 @ colon_octet # a2 @ v2 @ b2\<close>
    by (auto elim: parses_field_line_E)
  have \<open>colon_octet \<notin> set n1\<close> \<open>colon_octet \<notin> set n2\<close>
    using avoids_lang[OF avoids_tokens(3)] p1(1) p2(1) by (simp_all add: field_name_def)
  from split_at_delimiter[OF this, of \<open>a1 @ v1 @ b1\<close> \<open>a2 @ v2 @ b2\<close>] p1(5) p2(5)
  have n: \<open>n1 = n2\<close> and r: \<open>a1 @ v1 @ b1 = a2 @ v2 @ b2\<close> by auto
  have \<open>v1 = trim_ows (a1 @ v1 @ b1)\<close>
    by (rule sym, rule trim_ows_surround[OF lang_OWS_ows lang_OWS_ows field_value_outer]; fact)
  moreover have \<open>v2 = trim_ows (a2 @ v2 @ b2)\<close>
    by (rule sym, rule trim_ows_surround[OF lang_OWS_ows lang_OWS_ows field_value_outer]; fact)
  ultimately show ?thesis using n r nv1 nv2 by simp
qed

subsection \<open>The header section\<close>

lemma header_lines_unique:
  assumes \<open>list_all (\<lambda>l. l \<noteq> [] \<and> cr_octet \<notin> set l) lines1\<close> \<open>list_all (\<lambda>l. l \<noteq> [] \<and> cr_octet \<notin> set l) lines2\<close>
    \<open>concat (map (\<lambda>l. l @ crlf_octets) lines1) @ crlf_octets @ body1 = concat (map (\<lambda>l. l @ crlf_octets) lines2) @ crlf_octets @ body2\<close>
  shows \<open>lines1 = lines2 \<and> body1 = body2\<close>
  using assms
proof (induction lines1 arbitrary: lines2)
  case Nil
  then show ?case
    by (cases lines2) (auto simp: neq_Nil_conv)
next
  case (Cons l1 lines1)
  then obtain l2 lines2' where l2: \<open>lines2 = l2 # lines2'\<close>
    by (cases lines2) (auto simp: neq_Nil_conv)
  from Cons.prems l2 have \<open>cr_octet \<notin> set l1\<close> \<open>cr_octet \<notin> set l2\<close> by simp_all
  from split_at_delimiter[OF this, of \<open>lf_octet # concat (map (\<lambda>l. l @ crlf_octets) lines1) @ crlf_octets @ body1\<close>
      \<open>lf_octet # concat (map (\<lambda>l. l @ crlf_octets) lines2') @ crlf_octets @ body2\<close>] Cons.prems(3) l2
  have \<open>l1 = l2\<close> and \<open>concat (map (\<lambda>l. l @ crlf_octets) lines1) @ crlf_octets @ body1 = concat (map (\<lambda>l. l @ crlf_octets) lines2') @ crlf_octets @ body2\<close>
    by auto
  with Cons.IH[of lines2'] Cons.prems l2 show ?case by simp
qed

lemma list_all2_parses_field_line_unique:
  \<open>list_all2 parses_field_line lines fields1 \<Longrightarrow> list_all2 parses_field_line lines fields2 \<Longrightarrow> fields1 = fields2\<close>
proof (induction lines arbitrary: fields1 fields2)
  case Nil
  then show ?case by simp
next
  case (Cons line lines)
  from Cons.prems obtain nv1 rest1 nv2 rest2 where
    \<open>fields1 = nv1 # rest1\<close> \<open>fields2 = nv2 # rest2\<close> \<open>parses_field_line line nv1\<close> \<open>parses_field_line line nv2\<close>
    \<open>list_all2 parses_field_line lines rest1\<close> \<open>list_all2 parses_field_line lines rest2\<close>
    by (auto simp: list_all2_Cons1)
  with Cons.IH parses_field_line_unique show ?case by blast
qed

subsection \<open>The theorem\<close>

lemma request_head_unique:
  assumes \<open>sp_octet \<notin> set method1\<close> \<open>sp_octet \<notin> set method2\<close> \<open>sp_octet \<notin> set target1\<close> \<open>sp_octet \<notin> set target2\<close>
    \<open>cr_octet \<notin> set version1\<close> \<open>cr_octet \<notin> set version2\<close>
    \<open>method1 @ sp_octet # target1 @ sp_octet # version1 @ crlf_octets @ rest1 =
      method2 @ sp_octet # target2 @ sp_octet # version2 @ crlf_octets @ rest2\<close>
  shows \<open>method1 = method2 \<and> target1 = target2 \<and> version1 = version2 \<and> rest1 = rest2\<close>
proof -
  from split_at_delimiter[OF assms(1,2)] assms(7)
  have \<open>method1 = method2\<close> \<open>target1 @ sp_octet # version1 @ crlf_octets @ rest1 = target2 @ sp_octet # version2 @ crlf_octets @ rest2\<close>
    by blast+
  moreover from split_at_delimiter[OF assms(3,4) this(2)]
  have \<open>target1 = target2\<close> \<open>version1 @ crlf_octets @ rest1 = version2 @ crlf_octets @ rest2\<close>
    by blast+
  moreover from split_at_delimiter[OF assms(5,6) this(2)[simplified]]
  have \<open>version1 = version2\<close> \<open>rest1 = rest2\<close>
    by (blast, simp)
  ultimately show ?thesis by blast
qed

theorem parses_request_unique:
  assumes \<open>parses_request raw req1\<close> \<open>parses_request raw req2\<close>
  shows \<open>req1 = req2\<close>
proof -
  from assms(1) obtain lines1 where
    a: \<open>req_method req1 \<in> lang method\<close> \<open>req_target req1 \<in> lang request_target\<close> \<open>req_version req1 \<in> lang HTTP_version\<close>
       \<open>list_all2 parses_field_line lines1 (req_fields req1)\<close>
       \<open>raw = req_method req1 @ sp_octet # req_target req1 @ sp_octet # req_version req1 @ crlf_octets @
         (concat (map (\<lambda>l. l @ crlf_octets) lines1) @ crlf_octets @ req_body req1)\<close>
    unfolding parses_request_def by auto
  from assms(2) obtain lines2 where
    b: \<open>req_method req2 \<in> lang method\<close> \<open>req_target req2 \<in> lang request_target\<close> \<open>req_version req2 \<in> lang HTTP_version\<close>
       \<open>list_all2 parses_field_line lines2 (req_fields req2)\<close>
       \<open>raw = req_method req2 @ sp_octet # req_target req2 @ sp_octet # req_version req2 @ crlf_octets @
         (concat (map (\<lambda>l. l @ crlf_octets) lines2) @ crlf_octets @ req_body req2)\<close>
    unfolding parses_request_def by auto
  have sp: \<open>sp_octet \<notin> set (req_method req1)\<close> \<open>sp_octet \<notin> set (req_method req2)\<close>
    \<open>sp_octet \<notin> set (req_target req1)\<close> \<open>sp_octet \<notin> set (req_target req2)\<close>
    using avoids_lang[OF avoids_tokens(1)] avoids_lang[OF avoids_request_target(1)] a(1,2) b(1,2) by (simp_all add: method_def)
  have cr: \<open>cr_octet \<notin> set (req_version req1)\<close> \<open>cr_octet \<notin> set (req_version req2)\<close>
    using avoids_lang[OF avoids_HTTP_version] a(3) b(3) by blast+
  from request_head_unique[OF sp(1,2,3,4) cr, of "concat (map (\<lambda>l. l @ crlf_octets) lines1) @ crlf_octets @ req_body req1"
      "concat (map (\<lambda>l. l @ crlf_octets) lines2) @ crlf_octets @ req_body req2"] a(5) b(5)
  have m: \<open>req_method req1 = req_method req2\<close> and t: \<open>req_target req1 = req_target req2\<close> and v: \<open>req_version req1 = req_version req2\<close> and
    r3: \<open>concat (map (\<lambda>l. l @ crlf_octets) lines1) @ crlf_octets @ req_body req1 =
      concat (map (\<lambda>l. l @ crlf_octets) lines2) @ crlf_octets @ req_body req2\<close>
    by metis+
  have ok: \<open>list_all2 parses_field_line lines (fields :: (octet list \<times> octet list) list) \<Longrightarrow> list_all (\<lambda>l. l \<noteq> [] \<and> cr_octet \<notin> set l) lines\<close> for lines fields
    by (induction rule: list_all2_induct) (auto dest: parses_field_line_nonempty parses_field_line_no_cr)
  from header_lines_unique[OF ok[OF a(4)] ok[OF b(4)] r3]
  have l: \<open>lines1 = lines2\<close> and body: \<open>req_body req1 = req_body req2\<close> by blast+
  from list_all2_parses_field_line_unique[OF a(4) b(4)[folded l]]
  have \<open>req_fields req1 = req_fields req2\<close> .
  with m t v body show ?thesis by (intro http_request.equality) simp_all
qed

corollary parse_unique: \<open>parses_request raw req1 \<Longrightarrow> parses_request raw req2 \<Longrightarrow> req1 = req2\<close>
  by (rule parses_request_unique)

end
