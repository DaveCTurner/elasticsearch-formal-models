theory Profile_Bridge
  imports Framing_Bridge HTTP_Profile.Peer_ES_Shape
begin

section \<open>Overview\<close>

text \<open>
  The profile side of the contract parts for the message head. The decoder (theories @{text Initial_Stage}, @{text Read_Header_Stage}) hands over a head
  @{text \<open>CRLF^k l CRLF L1 CRLF ... Ln CRLF CRLF\<close>}; this theory shows that the profile reads exactly that head, so that the profile's verdict on the message
  can be computed from the facts the decoder established.
  \<^enum> Section 1: @{const head_lines} and @{const normalise} of such a head (cut at the first CRLF, strip leading pairs, fold continuation lines, join the three words).
  \<^enum> Section 2: the raw lines of the head against the folded lines (what is left of a raw line in the folded line it belongs to). This is where the lexical rows
    R9112-2.2-09 (no whitespace line after the start line), R9112-5.1-01 (no whitespace before the colon) and R9110-5.5-04 (no CR, LF or NUL in a field value) are decided.
\<close>

section \<open>1. The profile's reading of a head\<close>

lemma take_line_cut:
  assumes \<open>lf_octet \<notin> set l\<close>
  shows \<open>take_line False acc (l @ crlf_s @ r) = Some (rev acc @ l, r)\<close>
  using assms
proof (induction l arbitrary: acc)
  case Nil then show ?case by (simp add:)
next
  case (Cons c l)
  from Cons have \<open>c \<noteq> lf_octet\<close> \<open>lf_octet \<notin> set l\<close> by auto
  with Cons.IH[of \<open>c # acc\<close>] show ?case by simp
qed

lemma split_head_n_built:
  assumes \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close> \<open>length Ls < n\<close>
  shows \<open>split_head_n n False (join_lines_crlf Ls @ crlf_s @ B) = Some (Ls, B)\<close>
  using assms
proof (induction Ls arbitrary: n)
  case Nil
  then obtain m where n: \<open>n = Suc m\<close> by (cases n) auto
  have tl: \<open>take_line False [] (crlf_s @ B) = Some ([], B)\<close> using take_line_cut[of \<open>[]\<close> \<open>[]\<close> B] by simp
  show ?case by (simp only: n join_lines_crlf_def split_head_n.simps(2) list.map concat.simps append.left_neutral tl) simp
next
  case (Cons x Ls)
  then obtain m where n: \<open>n = Suc m\<close> by (cases n) auto
  from Cons.prems have x: \<open>x \<noteq> []\<close> \<open>lf_octet \<notin> set x\<close> and r: \<open>\<forall>y \<in> set Ls. y \<noteq> [] \<and> lf_octet \<notin> set y\<close> and lt: \<open>length Ls < m\<close>
    by (auto simp: n)
  have tl: \<open>take_line False [] (join_lines_crlf (x # Ls) @ crlf_s @ B) = Some (x, join_lines_crlf Ls @ crlf_s @ B)\<close>
    using take_line_cut[of x \<open>[]\<close> \<open>join_lines_crlf Ls @ crlf_s @ B\<close>] x(2) by (simp add: join_lines_crlf_def)
  show ?case using x(1) Cons.IH[OF r lt] by (simp only: n split_head_n.simps(2) tl option.case(2) prod.case if_not_P) simp
qed

lemma strip_leading_crlf_rep:
  assumes \<open>X = [] \<or> (hd X \<noteq> cr_octet \<and> hd X \<noteq> lf_octet)\<close>
  shows \<open>strip_leading False (repeated_crlf k @ X) = X\<close>
  using assms
proof (induction k)
  case 0 then show ?case by (cases X) (auto simp: repeated_crlf_def)
next
  case (Suc k) then show ?case by (simp add: repeated_crlf_def)
qed

lemma length_lines_crlf: \<open>length Ls \<le> length (join_lines_crlf Ls)\<close>
  by (induction Ls) (simp_all add: join_lines_crlf_def)

lemma head_lines_built:
  assumes \<open>l \<noteq> []\<close> \<open>hd l \<noteq> cr_octet\<close> \<open>hd l \<noteq> lf_octet\<close> \<open>lf_octet \<notin> set l\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
  shows \<open>head_lines (lenient es_profile_config) (repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B) = Some (l # Ls, B)\<close>
proof -
  have s: \<open>strip_leading False (repeated_crlf k @ (l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B)) = l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B\<close>
    using assms(1,2,3) by (intro strip_leading_crlf_rep) (cases l; simp)
  have eq: \<open>l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B = join_lines_crlf (l # Ls) @ crlf_s @ B\<close> by (simp add: join_lines_crlf_def)
  have all: \<open>\<forall>x \<in> set (l # Ls). x \<noteq> [] \<and> lf_octet \<notin> set x\<close> using assms by auto
  have lt: \<open>length (l # Ls) < length (join_lines_crlf (l # Ls) @ crlf_s @ B) + 1\<close>
    using length_lines_crlf[of \<open>l # Ls\<close>] by simp
  have h: \<open>split_head_n (length (join_lines_crlf (l # Ls) @ crlf_s @ B) + 1) False (join_lines_crlf (l # Ls) @ crlf_s @ B) = Some (l # Ls, B)\<close>
    by (rule split_head_n_built[OF all lt])
  have \<open>split_head_n (length (l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B) + 1) False (l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B) = Some (l # Ls, B)\<close>
    by (simp only: eq h)
  then show ?thesis using s by (simp add: head_lines_def es_profile_config_leniency es_profile_leniency_def Let_def del: split_head_n.simps)
qed

lemma normalise_built:
  assumes \<open>head_lines (lenient es_profile_config) msg = Some (l # Ls, B)\<close>
  shows \<open>normalise (lenient es_profile_config) msg = render_lines (lenient_start_line l # foldl obs_fold_step [] Ls) @ crlf_s @ B\<close>
  using assms by (simp add: normalise_def es_repair_lines fold_obs_eq render_lines_def)

lemma parses_request_built:
  assumes \<open>split_words_acc [] l = [w0, w1, w2]\<close> \<open>w0 \<in> lang method\<close> \<open>w1 \<in> lang request_target\<close> \<open>w2 \<in> lang HTTP_version\<close>
    \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close>
  shows \<open>parses_request (render_lines (lenient_start_line l # foldl obs_fold_step [] Ls) @ crlf_s @ B)
    \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr>\<close>
  using assms unfolding parses_request_def lenient_start_line_def render_lines_def
  by (intro exI[of _ \<open>foldl obs_fold_step [] Ls\<close>]) simp

section \<open>2. The raw lines of the head against the folded lines\<close>

text \<open>
  The profile folds a continuation line (leading SP or HTAB) into the line before it (@{const obs_fold_step}). The lexical rows look at the raw lines, so each raw line
  has to be located in the folded line it ended up in. @{text raw_line_in_folded} says: a raw line is covered, up to SP and HTAB, by a folded line, and a raw line that
  is not a continuation is, without its trailing whitespace, a prefix of that folded line.
\<close>

lemma rtrim_ows_split: \<open>\<exists>t. w = rtrim_ows w @ t \<and> (\<forall>c \<in> set t. ows_octet c)\<close>
proof -
  have \<open>rev w = takeWhile ows_octet (rev w) @ dropWhile ows_octet (rev w)\<close> by simp
  then have \<open>w = rev (dropWhile ows_octet (rev w)) @ rev (takeWhile ows_octet (rev w))\<close> by (metis rev_append rev_rev_ident)
  moreover have \<open>\<forall>c \<in> set (rev (takeWhile ows_octet (rev w))). ows_octet c\<close> by (auto dest: set_takeWhileD)
  ultimately show ?thesis unfolding rtrim_ows_def by blast
qed

lemma rtrim_ows_idem: \<open>rtrim_ows (rtrim_ows w) = rtrim_ows w\<close>
  unfolding rtrim_ows_def by simp

lemma rtrim_ows_prefix: \<open>\<exists>c. rtrim_ows (rtrim_ows w @ r) = rtrim_ows w @ c\<close>
proof (cases \<open>\<forall>x \<in> set r. ows_octet x\<close>)
  case True
  have \<open>rtrim_ows (rtrim_ows w @ r) = rtrim_ows (rtrim_ows w)\<close>
  proof -
    have \<open>dropWhile ows_octet (rev r @ rev (rtrim_ows w)) = dropWhile ows_octet (rev (rtrim_ows w))\<close>
      by (rule dropWhile_append2) (use True in simp)
    then show ?thesis unfolding rtrim_ows_def by simp
  qed
  then show ?thesis using rtrim_ows_idem by (intro exI[of _ \<open>[]\<close>]) simp
next
  case False
  then obtain x where x: \<open>x \<in> set (rev r)\<close> \<open>\<not> ows_octet x\<close> by auto
  have \<open>dropWhile ows_octet (rev r @ rev (rtrim_ows w)) = dropWhile ows_octet (rev r) @ rev (rtrim_ows w)\<close>
    by (rule dropWhile_append1[of x \<open>rev r\<close> ows_octet, OF x])
  then show ?thesis unfolding rtrim_ows_def by (intro exI[of _ \<open>rev (dropWhile ows_octet (rev r))\<close>]) simp
qed

definition soundness_covers_profile :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>soundness_covers_profile l f \<longleftrightarrow> (\<forall>c \<in> set l. c \<in> set f \<or> ows_octet c) \<and> (\<not> starts_ws l \<longrightarrow> (\<exists>r. f = rtrim_ows l @ r))\<close>

lemma soundness_covers_profile_step:
  assumes \<open>f \<in> set acc\<close> \<open>soundness_covers_profile l f\<close>
  shows \<open>\<exists>f' \<in> set (obs_fold_step acc y). soundness_covers_profile l f'\<close>
proof (cases \<open>acc \<noteq> [] \<and> starts_ws y\<close>)
  case False
  with assms show ?thesis unfolding obs_fold_step_def by (intro bexI[of _ f]) auto
next
  case True
  then obtain xs x where acc: \<open>acc = xs @ [x]\<close> by (metis rev_exhaust)
  from assms(1) acc have \<open>f \<in> set (butlast acc) \<or> f = last acc\<close> by auto
  then show ?thesis
  proof
    assume \<open>f \<in> set (butlast acc)\<close>
    with True assms(2) show ?thesis unfolding obs_fold_step_def by (intro bexI[of _ f]) auto
  next
    assume fl: \<open>f = last acc\<close>
    define f' where \<open>f' = rtrim_ows f @ [sp_octet] @ ltrim_ows y\<close>
    have mem: \<open>f' \<in> set (obs_fold_step acc y)\<close> using True fl unfolding obs_fold_step_def f'_def by simp
    have \<open>soundness_covers_profile l f'\<close> unfolding soundness_covers_profile_def
    proof (intro conjI ballI impI)
      fix c assume c: \<open>c \<in> set l\<close>
      from assms(2) c have \<open>c \<in> set f \<or> ows_octet c\<close> unfolding soundness_covers_profile_def by blast
      then show \<open>c \<in> set f' \<or> ows_octet c\<close>
        using rtrim_keeps[of c f] unfolding f'_def by auto
    next
      assume ns: \<open>\<not> starts_ws l\<close>
      from assms(2) ns obtain r where \<open>f = rtrim_ows l @ r\<close> unfolding soundness_covers_profile_def by blast
      then obtain d where \<open>rtrim_ows f = rtrim_ows l @ d\<close> using rtrim_ows_prefix by metis
      then show \<open>\<exists>r. f' = rtrim_ows l @ r\<close> unfolding f'_def by auto
    qed
    with mem show ?thesis by blast
  qed
qed

lemma soundness_covers_profile_foldl:
  assumes \<open>f \<in> set acc\<close> \<open>soundness_covers_profile l f\<close>
  shows \<open>\<exists>f' \<in> set (foldl obs_fold_step acc Ls). soundness_covers_profile l f'\<close>
  using assms
proof (induction Ls arbitrary: acc f)
  case Nil then show ?case by auto
next
  case (Cons y Ls)
  from soundness_covers_profile_step[OF Cons.prems]
  obtain f1 where f1: \<open>f1 \<in> set (obs_fold_step acc y)\<close> \<open>soundness_covers_profile l f1\<close> by blast
  from Cons.IH[OF f1] show ?case by simp
qed

lemma fold_cover:
  assumes \<open>l \<in> set Ls\<close>
  shows \<open>\<exists>f \<in> set (foldl obs_fold_step acc Ls). soundness_covers_profile l f\<close>
  using assms
proof (induction Ls arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons x Ls)
  show ?case
  proof (cases \<open>l = x\<close>)
    case False
    with Cons.prems have \<open>l \<in> set Ls\<close> by simp
    from Cons.IH[OF this, of \<open>obs_fold_step acc x\<close>]
    show ?thesis by simp
  next
    case True
    have \<open>\<exists>f0 \<in> set (obs_fold_step acc x). soundness_covers_profile x f0\<close>
    proof (cases \<open>acc \<noteq> [] \<and> starts_ws x\<close>)
      case False
      obtain t where t: \<open>x = rtrim_ows x @ t\<close> using rtrim_ows_split by blast
      with False show ?thesis unfolding obs_fold_step_def soundness_covers_profile_def by (intro bexI[of _ x]) auto
    next
      case True
      define f0 where \<open>f0 = rtrim_ows (last acc) @ [sp_octet] @ ltrim_ows x\<close>
      have \<open>f0 \<in> set (obs_fold_step acc x)\<close> using True unfolding obs_fold_step_def f0_def by simp
      moreover have \<open>soundness_covers_profile x f0\<close> using True ltrim_keeps[of _ x] unfolding soundness_covers_profile_def f0_def by auto
      ultimately show ?thesis by blast
    qed
    then obtain f0 where \<open>f0 \<in> set (obs_fold_step acc x)\<close> \<open>soundness_covers_profile x f0\<close> by blast
    from soundness_covers_profile_foldl[OF this] True
    show ?thesis by simp
  qed
qed

section \<open>3. The lexical rows\<close>

text \<open>
  Rows R9112-2.2-09, R9112-5.1-01 and R9110-5.5-04 of the requirement table are @{text Lexical}: they are decided on the raw lines of the head. Under the hypothesis that
  the folded lines are field lines (what the decoder established, @{text read_headers_sound}) none of them fires.
\<close>

lemma field_name_facts:
  assumes \<open>n \<in> lang field_name\<close>
  shows \<open>n \<noteq> []\<close> \<open>\<forall>c \<in> set n. c \<noteq> colon_octet \<and> \<not> ows_octet c\<close>
proof -
  show \<open>n \<noteq> []\<close> using abnf_nonempty_lang[OF token_nonnull] assms unfolding field_name_def .
  have a: \<open>\<forall>c \<in> set n. c \<noteq> colon_octet\<close> using octets_satisfy_lang[OF token_no_colon] assms unfolding field_name_def .
  have b: \<open>\<forall>c \<in> set n. \<not> separator_or_control c\<close> using octets_satisfy_lang[OF token_no_sep_ctl] assms unfolding field_name_def .
  show \<open>\<forall>c \<in> set n. c \<noteq> colon_octet \<and> \<not> ows_octet c\<close> using a b unfolding separator_or_control_def ows_octet_def by auto
qed

lemma list_all2_in: \<open>list_all2 P xs ys \<Longrightarrow> x \<in> set xs \<Longrightarrow> \<exists>y. P x y\<close>
  by (induction rule: list_all2_induct) auto

lemma first_line_not_ws:
  assumes \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close> \<open>Ls \<noteq> []\<close>
  shows \<open>\<not> starts_ws (hd Ls)\<close>
proof
  assume sw: \<open>starts_ws (hd Ls)\<close>
  obtain h hs where hh: \<open>Ls = h # hs\<close> using assms(2) by (cases Ls) auto
  have e: \<open>foldl obs_fold_step [] Ls = foldl obs_fold_step [h] hs\<close> using hh by (simp add: obs_fold_step_def)
  have \<open>foldl obs_fold_step [h] hs \<noteq> []\<close> by (rule foldl_fold_step_nonempty) simp
  moreover have \<open>starts_ws (hd (foldl obs_fold_step [h] hs))\<close> using fold_obs_head_ws[of \<open>[h]\<close> hs] sw hh by simp
  ultimately obtain f fs' where \<open>foldl obs_fold_step [h] hs = f # fs'\<close> \<open>starts_ws f\<close> by (cases \<open>foldl obs_fold_step [h] hs\<close>) auto
  with assms(1) e obtain nv where \<open>parses_field_line f nv\<close> by (auto simp: list_all2_Cons1)
  then show False using field_line_facts(2) \<open>starts_ws f\<close> by blast
qed

lemma lex_2_2_09:
  assumes \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close>
  shows \<open>\<not> pred_R9112_2_2_09 es_profile_config (l # Ls)\<close>
proof
  assume \<open>pred_R9112_2_2_09 es_profile_config (l # Ls)\<close>
  then have \<open>Ls \<noteq> []\<close> \<open>starts_ws (hd Ls)\<close>
    by (auto simp: pred_R9112_2_2_09_def es_profile_config_leniency es_profile_leniency_def)
  with first_line_not_ws[OF assms] show False by simp
qed

lemma folded_line_facts:
  assumes \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close> \<open>f \<in> set (foldl obs_fold_step [] Ls)\<close>
  shows \<open>\<exists>n o1 v o2. n \<in> lang field_name \<and> f = n @ colon_octet # o1 @ v @ o2 \<and> (\<forall>c \<in> set f. \<not> ctl_octet c)\<close>
proof -
  from list_all2_in[OF assms(1) assms(2)] obtain nv where nv: \<open>parses_field_line f nv\<close> by blast
  obtain n0 v0 where nv0: \<open>nv = (n0, v0)\<close> by (cases nv)
  from nv nv0 obtain o1 o2 where \<open>n0 \<in> lang field_name\<close> \<open>f = n0 @ colon_octet # o1 @ v0 @ o2\<close> by (auto elim: parses_field_line_E)
  then obtain n v o1 o2 where \<open>n \<in> lang field_name\<close> \<open>f = n @ colon_octet # o1 @ v @ o2\<close> by blast
  then show ?thesis using field_line_facts(3)[OF nv] by blast
qed

lemma lex_5_5_04:
  assumes \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close>
  shows \<open>\<not> pred_R9110_5_5_04 es_profile_config (l # Ls)\<close>
proof
  assume \<open>pred_R9110_5_5_04 es_profile_config (l # Ls)\<close>
  then obtain x where x: \<open>x \<in> set Ls\<close> and
    bad: \<open>cr_octet \<in> set (field_value_text x) \<or> lf_octet \<in> set (field_value_text x) \<or> nul_octet \<in> set (field_value_text x)\<close>
    by (auto simp: pred_R9110_5_5_04_def es_profile_config_leniency es_profile_leniency_def)
  have sub: \<open>set (field_value_text x) \<subseteq> set x\<close>
    unfolding field_value_text_def after_colon_def by (auto dest: in_set_dropD set_dropWhileD)
  obtain c where c: \<open>c \<in> set (field_value_text x)\<close> \<open>ctl_octet c\<close> using bad unfolding ctl_octet_def by blast
  from c(1) sub have cx: \<open>c \<in> set x\<close> by blast
  from fold_cover[OF x, of \<open>[]\<close>] obtain f where f: \<open>f \<in> set (foldl obs_fold_step [] Ls)\<close> \<open>soundness_covers_profile x f\<close> by blast
  from cx f(2) have \<open>c \<in> set f \<or> ows_octet c\<close> unfolding soundness_covers_profile_def by blast
  then show False
  proof
    assume \<open>c \<in> set f\<close>
    with folded_line_facts[OF assms f(1)] c(2) show False by blast
  next
    assume \<open>ows_octet c\<close>
    with ows_not_ctl c(2) show False by blast
  qed
qed

lemma lex_5_1_01:
  assumes \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close>
  shows \<open>\<not> pred_R9112_5_1_01 es_profile_config (l # Ls)\<close>
proof
  assume \<open>pred_R9112_5_1_01 es_profile_config (l # Ls)\<close>
  then obtain x where x: \<open>x \<in> set Ls\<close> and w: \<open>ws_before_colon x\<close> by (auto simp: pred_R9112_5_1_01_def)
  from w obtain b where b: \<open>colon_octet \<in> set x\<close> \<open>b = takeWhile (\<lambda>c. c \<noteq> colon_octet) x\<close> \<open>b \<noteq> []\<close> \<open>ows_octet (last b)\<close>
    \<open>rtrim_ows b \<in> lang field_name\<close> unfolding ws_before_colon_def by (auto simp: Let_def)
  show False
  proof (cases \<open>starts_ws x\<close>)
    case True
    from True obtain a x' where xa: \<open>x = a # x'\<close> \<open>ows_octet a\<close> unfolding starts_ws_def by (cases x) auto
    then have ba: \<open>b = a # takeWhile (\<lambda>c. c \<noteq> colon_octet) x'\<close> using b(2) by (auto simp: ows_octet_def)
    from field_name_facts[OF b(5)] have rn: \<open>rtrim_ows b \<noteq> []\<close> \<open>\<forall>c \<in> set (rtrim_ows b). \<not> ows_octet c\<close> by blast+
    from rtrim_ows_split[of b] obtain t where bt: \<open>b = rtrim_ows b @ t\<close> by blast
    from rn(1) obtain h r' where hr: \<open>rtrim_ows b = h # r'\<close> by (cases \<open>rtrim_ows b\<close>) auto
    with bt ba have \<open>h = a\<close> by simp
    with rn(2) hr xa(2) show False by simp
  next
    case False
    from fold_cover[OF x, of \<open>[]\<close>] obtain f where f: \<open>f \<in> set (foldl obs_fold_step [] Ls)\<close> \<open>soundness_covers_profile x f\<close> by blast
    from f(2) False obtain r where fr: \<open>f = rtrim_ows x @ r\<close> unfolding soundness_covers_profile_def by blast
    from folded_line_facts[OF assms f(1)] obtain n o1 v o2 where fn: \<open>n \<in> lang field_name\<close> \<open>f = n @ colon_octet # o1 @ v @ o2\<close> by blast
    from rtrim_ows_split[of x] obtain t where xt: \<open>x = rtrim_ows x @ t\<close> \<open>\<forall>c \<in> set t. ows_octet c\<close> by blast
    have nco: \<open>\<not> ows_octet colon_octet\<close> unfolding ows_octet_def by eval
    have colon_in: \<open>colon_octet \<in> set (rtrim_ows x)\<close>
    proof (rule ccontr)
      assume \<open>colon_octet \<notin> set (rtrim_ows x)\<close>
      with b(1) xt(1) have \<open>colon_octet \<in> set t\<close> by (metis Un_iff set_append)
      with xt(2) nco show False by blast
    qed
    from field_name_facts[OF fn(1)] have nn: \<open>\<forall>c \<in> set n. c \<noteq> colon_octet \<and> \<not> ows_octet c\<close> \<open>n \<noteq> []\<close> by blast+
    have pc: \<open>\<And>w. colon_octet \<in> set w \<Longrightarrow> takeWhile (\<lambda>c. c \<noteq> colon_octet) (w @ s) = takeWhile (\<lambda>c. c \<noteq> colon_octet) w\<close> for s
      by (rule takeWhile_append1) auto
    have tw: \<open>takeWhile (\<lambda>c. c \<noteq> colon_octet) x = takeWhile (\<lambda>c. c \<noteq> colon_octet) (rtrim_ows x)\<close>
      using pc[OF colon_in, of t] xt(1) by simp
    have eqn: \<open>takeWhile (\<lambda>c. c \<noteq> colon_octet) f = n\<close>
      using fn(2) nn(1) by (simp add: takeWhile_append2)
    have \<open>takeWhile (\<lambda>c. c \<noteq> colon_octet) f = takeWhile (\<lambda>c. c \<noteq> colon_octet) (rtrim_ows x)\<close>
      using pc[OF colon_in, of r] fr by simp
    with tw eqn b(2) have bn: \<open>b = n\<close> by simp
    with b(4) nn(1) b(3) show False by (auto simp: last_in_set)
  qed
qed

section \<open>4. The profile accepts the head\<close>

text \<open>
  @{text profile_complete_of_head}: the verdict of the profile on a message whose head has the shape the decoder established. The rows that are about
  framing (R9112-6.3-02, -04, -05, -06, 6.1-12, 7.1-04, from @{text soundness_framing_bridge_profile_framing}) and about the body (R9112-7.1-02, the body being complete) are hypotheses here;
  the body classes supply them. The lexical rows are discharged by section 2, the grammar row by @{thm parses_request_sound}, the rows that cannot fire under
  @{const es_profile_config} (no limits, no known lists, obs-fold replaced) by unfolding.
\<close>

lemmas nonsel_simps = es_profile_selection_iff 
    rq_R9112_2_2_04_def 
    rq_R9112_2_2_09_def 
    rq_R9112_2_2_10_def 
    rq_R9112_3_02_def 
    rq_R9112_3_03_def 
    rq_R9112_3_2_06_def 
    rq_R9112_5_1_01_def 
    rq_R9112_5_2_02_def 
    rq_R9110_5_5_04_def 
    rq_R9112_6_1_09_def 
    rq_R9112_6_3_02_def 
    rq_R9112_6_3_04_def 
    rq_R9112_6_3_05_def 
    rq_R9112_6_3_06_def 
    rq_R9112_7_1_02_def 
    rq_R9112_7_1_04_def 
    rq_R9112_7_2_01_def 
    rq_R9110_6_2_06_def 
    rq_R9110_7_1_01_def 
    rq_R9110_9_3_6_02_def 
    rq_R9112_3_3_01_def 
    rq_R9112_6_1_12_def 
    rq_R9112_6_3_11_def 
    rq_R9112_7_1_1_02_def 
    rq_R9112_C_1_01_def 
    rq_R9110_4_2_1_02_def 
    rq_R9110_4_2_2_02_def 
    rq_R9110_4_2_4_02_def 
    rq_R9110_5_4_02_def 
    rq_R9110_6_2_07_def 
    rq_R9110_9_1_02_def 
    rq_R9110_9_3_1_01_def 
    rq_R9110_9_3_2_03_def 
    rq_R9110_9_3_5_01_def 
    rq_R9110_10_1_1_04a_def mkreq_def mkreq_content_on_def es_profile_observations_def es_profile_enforced_extra_def

lemma profile_complete_of_head:
  fixes w0 w1 w2 l Ls fs B k
  defines \<open>req \<equiv> \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr>\<close>
  assumes \<open>l \<noteq> []\<close> \<open>\<not> netty_iso_control (hd l)\<close> \<open>\<not> netty_control_or_whitespace (last l)\<close> \<open>lf_octet \<notin> set l\<close>
    \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
    \<open>split_words_acc [] l = [w0, w1, w2]\<close> \<open>w0 \<in> lang method\<close> \<open>w1 \<in> lang request_target\<close> \<open>w2 \<in> lang HTTP_version\<close>
    \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close>
    \<open>\<not> pred_R9112_6_3_02 es_profile_config req\<close> \<open>\<not> pred_R9112_6_3_04 es_profile_config req\<close> \<open>\<not> pred_R9112_6_3_05 es_profile_config req\<close>
    \<open>\<not> pred_R9112_7_1_02 es_profile_config req\<close> \<open>\<not> pred_R9112_7_1_04 es_profile_config req\<close>
    \<open>body_complete (body_framing es_profile_config req) B\<close> \<open>es_profile_request_ok req\<close>
  shows \<open>profile_complete (repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B)\<close>
proof -
  define msg where \<open>msg = repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B\<close>
  have hl: \<open>head_lines (lenient es_profile_config) msg = Some (l # Ls, B)\<close>
  proof -
    have k: \<open>octet_code cr_octet = 13\<close> \<open>octet_code lf_octet = 10\<close> by eval+
    have \<open>hd l \<noteq> cr_octet\<close> \<open>hd l \<noteq> lf_octet\<close> using assms(3) k unfolding netty_iso_control_def by auto
    then show ?thesis unfolding msg_def by (rule head_lines_built[OF assms(2) _ _ assms(5,6)])
  qed
  have nm: \<open>normalise (lenient es_profile_config) msg = render_lines (lenient_start_line l # foldl obs_fold_step [] Ls) @ crlf_s @ B\<close>
    by (rule normalise_built[OF hl])
  have pr: \<open>parses_request (normalise (lenient es_profile_config) msg) req\<close>
    unfolding nm req_def by (rule parses_request_built[OF assms(7-11)])
  have ho: \<open>es_profile_head_ok msg\<close> unfolding es_profile_head_ok_def hl using assms(3,4) by simp
  have cl: \<open>complete_request es_profile_config es_profile_selection msg\<close>
    unfolding complete_request_def
  proof (intro exI[of _ \<open>l # Ls\<close>] exI[of _ B] exI[of _ req] conjI hl pr)
    show \<open>body_complete (body_framing es_profile_config req) (req_body req)\<close> using assms(17) by (simp add: req_def)
    have lim: \<open>max_method_length es_profile_config = None\<close> \<open>max_target_length es_profile_config = None\<close> \<open>known_codings es_profile_config = None\<close>
      \<open>known_methods es_profile_config = None\<close> \<open>max_field_line_length es_profile_config = None\<close> \<open>max_field_value_length es_profile_config = None\<close>
      \<open>max_field_section_length es_profile_config = None\<close> by (simp_all add: es_profile_config_def)
    have gr: \<open>normalise (lenient es_profile_config) msg \<in> lang HTTP_message_request\<close> by (rule parses_request_sound[OF pr])
    show \<open>\<forall>e \<in> set requirement_table. es_profile_selection (fst e) \<longrightarrow> entry_ok es_profile_config msg req e\<close>
      unfolding requirement_table_def
      apply (simp only: list.set ball_simps fst_conv)
      apply (intro conjI impI)
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      apply ((simp add: nonsel_simps; fail) | (tactic \<open>defer_tac 1\<close>))
      subgoal by (simp add: entry_ok_def hl lex_2_2_09[OF assms(11)])
      subgoal by (simp add: entry_ok_def gr)
      subgoal by (simp add: entry_ok_def pred_R9112_3_02_def lim)
      subgoal by (simp add: entry_ok_def pred_R9112_3_03_def lim)
      subgoal by (simp add: entry_ok_def hl lex_5_1_01[OF assms(11)])
      subgoal by (simp add: entry_ok_def hl, simp add: pred_R9112_5_2_02_def es_profile_config_leniency es_profile_leniency_def)
      subgoal by (simp add: entry_ok_def hl lex_5_5_04[OF assms(11)])
      subgoal by (simp add: entry_ok_def pred_R9112_6_1_09_def lim)
      subgoal by (simp add: entry_ok_def assms(12))
      subgoal by (simp add: entry_ok_def assms(13))
      subgoal by (simp add: entry_ok_def assms(14))
      subgoal by (simp add: entry_ok_def assms(14))
      subgoal by (simp add: entry_ok_def assms(15))
      subgoal by (simp add: entry_ok_def assms(16))
      subgoal by (simp add: entry_ok_def pred_R9112_6_1_12_def assms(12))
      subgoal by (simp add: entry_ok_def hl pred_R9110_5_4_02_def lim)
      subgoal by (simp add: entry_ok_def pred_R9110_6_2_07_def)
      subgoal by (simp add: entry_ok_def pred_R9110_9_1_02_def lim)
      done
  qed
  show ?thesis unfolding profile_complete_def msg_def[symmetric] using cl ho pr assms(18) by blast
qed

end
