theory Peer_ES_Shape
  imports Peer_Lines Expected_Outcome
begin

section \<open>What Elasticsearch reads: the shape of a profile-complete message\<close>

text \<open>
  This theory unfolds @{const profile_complete} into plain facts about the octets (lemma @{text es_shape}):

  \<^item> the message is some empty lines (CRLF), then the raw lines of the head, each ended by CRLF, then the empty line, then the body;
  \<^item> the raw lines are non-empty and contain no LF (a LF inside a line would be a bare LF, which Elasticsearch does not take as a terminator, and the repaired line could not be parsed);
  \<^item> the words of the raw request-line are the method, target and version of the parse, and the repaired field lines are the field lines of the parse;
  \<^item> the first header line does not start with whitespace;
  \<^item> the body is the body of the unique parse.

  Everything that a peer does is compared with this shape in the theories @{text Peer_Head} and @{text Peer_Body}.
\<close>

subsection \<open>Words of the request-line\<close>

lemma ws_sep_SP: \<open>is_ws_sep sp_octet\<close>
  unfolding is_ws_sep_def ows_octet_def by simp

lemma separator_or_control_not_ws_sep: \<open>\<not> separator_or_control c \<Longrightarrow> \<not> is_ws_sep c\<close>
  unfolding separator_or_control_def is_ws_sep_def ows_octet_def by auto

lemma split_words_acc_words:
  \<open>\<forall>c \<in> set cur. \<not> is_ws_sep c \<Longrightarrow> w \<in> set (split_words_acc cur r) \<Longrightarrow> w \<noteq> [] \<and> (\<forall>c \<in> set w. \<not> is_ws_sep c)\<close>
proof (induction r arbitrary: cur w)
  case Nil then show ?case by (auto split: if_splits)
next
  case (Cons c r)
  show ?case
  proof (cases \<open>is_ws_sep c\<close>)
    case True
    have ih: \<open>w \<in> set (split_words_acc [] r) \<Longrightarrow> w \<noteq> [] \<and> (\<forall>c \<in> set w. \<not> is_ws_sep c)\<close> using Cons.IH[of \<open>[]\<close> w] by simp
    show ?thesis using Cons.prems True ih by (cases \<open>cur = []\<close>) auto
  next
    case False
    have \<open>\<forall>x \<in> set (c # cur). \<not> is_ws_sep x\<close> using Cons.prems(1) False by simp
    moreover have \<open>w \<in> set (split_words_acc (c # cur) r)\<close> using Cons.prems(2) False by simp
    ultimately show ?thesis by (rule Cons.IH)
  qed
qed

lemma split_words_acc_cover:
  \<open>c \<in> set cur \<or> c \<in> set r \<Longrightarrow> is_ws_sep c \<or> c \<in> set (concat (split_words_acc cur r))\<close>
proof (induction r arbitrary: cur)
  case Nil then show ?case by auto
next
  case (Cons d r)
  show ?case
  proof (cases \<open>is_ws_sep d\<close>)
    case True
    have ih: \<open>c \<in> set r \<Longrightarrow> is_ws_sep c \<or> c \<in> set (concat (split_words_acc [] r))\<close> using Cons.IH[of \<open>[]\<close>] by simp
    show ?thesis using Cons.prems True ih by (cases \<open>cur = []\<close>) auto
  next
    case False
    have \<open>c \<in> set (d # cur) \<or> c \<in> set r\<close> using Cons.prems by auto
    then show ?thesis using Cons.IH[of \<open>d # cur\<close>] False by simp
  qed
qed

lemma split_words_acc_run:
  \<open>\<forall>c \<in> set w. \<not> is_ws_sep c \<Longrightarrow> is_ws_sep s \<Longrightarrow>
    split_words_acc cur (w @ s # r) = (if rev w @ cur = [] then split_words_acc [] r else rev (rev w @ cur) # split_words_acc [] r)\<close>
  by (induction w arbitrary: cur) simp_all

lemma split_words_acc_tail:
  \<open>\<forall>c \<in> set w. \<not> is_ws_sep c \<Longrightarrow> split_words_acc cur w = (if rev w @ cur = [] then [] else [rev (rev w @ cur)])\<close>
  by (induction w arbitrary: cur) simp_all

lemma split_words_acc_three:
  assumes \<open>M \<noteq> []\<close> \<open>T \<noteq> []\<close> \<open>V \<noteq> []\<close> \<open>\<forall>c \<in> set M. \<not> is_ws_sep c\<close> \<open>\<forall>c \<in> set T. \<not> is_ws_sep c\<close> \<open>\<forall>c \<in> set V. \<not> is_ws_sep c\<close>
  shows \<open>split_words_acc [] (M @ [sp_octet] @ T @ [sp_octet] @ V) = [M, T, V]\<close>
  using assms by (simp add: split_words_acc_run[OF assms(4) ws_sep_SP] split_words_acc_run[OF assms(5) ws_sep_SP] split_words_acc_tail[OF assms(6)])

lemma sp_split_unique:
  \<open>sp_octet \<notin> set x \<Longrightarrow> sp_octet \<notin> set x' \<Longrightarrow> x @ sp_octet # y = x' @ sp_octet # y' \<Longrightarrow> x = x' \<and> y = y'\<close>
proof (induction x arbitrary: x')
  case Nil then show ?case by (cases x') auto
next
  case (Cons c x)
  show ?case
  proof (cases x')
    case Nil then show ?thesis using Cons.prems by auto
  next
    case (Cons d x'')
    have \<open>c = d\<close> using Cons.prems(3) Cons by simp
    moreover have \<open>x @ sp_octet # y = x'' @ sp_octet # y'\<close> using Cons.prems(3) Cons by simp
    ultimately show ?thesis using Cons.IH[of x''] Cons.prems(1,2) Cons by simp
  qed
qed

lemma three_words_unique:
  assumes \<open>a @ [sp_octet] @ b @ [sp_octet] @ c = M @ [sp_octet] @ T @ [sp_octet] @ V\<close>
    \<open>sp_octet \<notin> set a\<close> \<open>sp_octet \<notin> set b\<close> \<open>sp_octet \<notin> set M\<close> \<open>sp_octet \<notin> set T\<close>
  shows \<open>a = M \<and> b = T \<and> c = V\<close>
proof -
  have e: \<open>a @ sp_octet # (b @ sp_octet # c) = M @ sp_octet # (T @ sp_octet # V)\<close> using assms(1) by simp
  from sp_split_unique[OF assms(2) assms(4) e] have a: \<open>a = M\<close> and r: \<open>b @ sp_octet # c = T @ sp_octet # V\<close> by simp_all
  from sp_split_unique[OF assms(3) assms(5) r] show ?thesis using a by simp
qed

text \<open>
  If the profile's repair of the request-line (@{const lenient_start_line}) gives a start-line of the grammar, then the words of the raw line are its method, target and version, and every octet of the
  raw line is a separator or in one of the three words.
\<close>

lemma lenient_start_line_words:
  assumes \<open>lenient_start_line sl = M @ [sp_octet] @ T @ [sp_octet] @ V\<close> \<open>M \<in> lang method\<close> \<open>T \<in> lang request_target\<close> \<open>V \<in> lang HTTP_version\<close>
  shows \<open>split_words_acc [] sl = [M, T, V]\<close>
proof -
  note mf = method_facts[OF assms(2)] target_facts[OF assms(3)] version_facts[OF assms(4)]
  have nM: \<open>\<forall>c \<in> set M. \<not> is_ws_sep c\<close> using mf(2) separator_or_control_not_ws_sep by blast
  have nT: \<open>\<forall>c \<in> set T. \<not> is_ws_sep c\<close> using mf(4) separator_or_control_not_ws_sep by blast
  have nV: \<open>\<forall>c \<in> set V. \<not> is_ws_sep c\<close> using mf(6) separator_or_control_not_ws_sep by blast
  show ?thesis
  proof (cases \<open>\<exists>a b c. split_words_acc [] sl = [a, b, c]\<close>)
    case True
    then obtain a b c where w: \<open>split_words_acc [] sl = [a, b, c]\<close> by blast
    have ab: \<open>\<forall>x \<in> set [a, b, c]. x \<noteq> [] \<and> (\<forall>y \<in> set x. \<not> is_ws_sep y)\<close>
    proof
      fix x assume \<open>x \<in> set [a, b, c]\<close>
      then have \<open>x \<in> set (split_words_acc [] sl)\<close> using w by simp
      from split_words_acc_words[of \<open>[]\<close> x sl] this
      show \<open>x \<noteq> [] \<and> (\<forall>y \<in> set x. \<not> is_ws_sep y)\<close> by simp
    qed
    have sp: \<open>\<forall>x \<in> set [a, b, c]. sp_octet \<notin> set x\<close> using ab ws_sep_SP by auto
    have l: \<open>lenient_start_line sl = a @ [sp_octet] @ b @ [sp_octet] @ c\<close> using w unfolding lenient_start_line_def by simp
    have saa: \<open>sp_octet \<notin> set a\<close> and sab: \<open>sp_octet \<notin> set b\<close> using sp by simp_all
    have sM: \<open>sp_octet \<notin> set M\<close> and sT: \<open>sp_octet \<notin> set T\<close> using nM nT ws_sep_SP by auto
    have e: \<open>a @ [sp_octet] @ b @ [sp_octet] @ c = M @ [sp_octet] @ T @ [sp_octet] @ V\<close> by (rule trans[OF sym[OF l] assms(1)])
    from three_words_unique[OF e saa sab sM sT] show ?thesis using w by simp
  next
    case False
    then have \<open>lenient_start_line sl = sl\<close> unfolding lenient_start_line_def by (auto split: list.splits)
    with assms(1) have \<open>sl = M @ [sp_octet] @ T @ [sp_octet] @ V\<close> by simp
    then show ?thesis using split_words_acc_three[of M T V] mf nM nT nV by simp
  qed
qed

lemma lenient_start_line_cover:
  assumes \<open>split_words_acc [] sl = [M, T, V]\<close> \<open>c \<in> set sl\<close>
  shows \<open>is_ws_sep c \<or> c \<in> set M \<or> c \<in> set T \<or> c \<in> set V\<close>
  using split_words_acc_cover[of c \<open>[]\<close> sl] assms by auto

subsection \<open>Parsed requests\<close>

lemma parses_request_parts:
  assumes \<open>parses_request raw req\<close>
  obtains lines where
    \<open>req_method req \<in> lang method\<close> \<open>req_target req \<in> lang request_target\<close> \<open>req_version req \<in> lang HTTP_version\<close>
    \<open>list_all2 parses_field_line lines (req_fields req)\<close>
    \<open>raw = render_lines ((req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) # lines) @ crlf_octets @ req_body req\<close>
proof -
  from assms obtain lines where
    h1: \<open>req_method req \<in> lang method\<close> and h2: \<open>req_target req \<in> lang request_target\<close> and h3: \<open>req_version req \<in> lang HTTP_version\<close> and
    h4: \<open>list_all2 parses_field_line lines (req_fields req)\<close> and
    h5: \<open>raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def by blast
  show thesis by (rule that[OF h1 h2 h3 h4]) (simp add: h5 render_lines_def)
qed

lemma parsed_field_lines_facts:
  assumes \<open>list_all2 parses_field_line lines fs\<close>
  shows \<open>\<forall>l \<in> set lines. l \<noteq> [] \<and> \<not> starts_ws l \<and> (\<forall>c \<in> set l. \<not> ctl_octet c)\<close>
  using assms by (induction rule: list_all2_induct) (auto dest: field_line_facts)

lemma request_line_free:
  assumes \<open>M \<in> lang method\<close> \<open>T \<in> lang request_target\<close> \<open>V \<in> lang HTTP_version\<close>
  shows \<open>M @ [sp_octet] @ T @ [sp_octet] @ V \<noteq> []\<close> \<open>\<forall>c \<in> set (M @ [sp_octet] @ T @ [sp_octet] @ V). c \<noteq> cr_octet \<and> c \<noteq> lf_octet\<close>
proof -
  note mf = method_facts[OF assms(1)] target_facts[OF assms(2)] version_facts[OF assms(3)]
  show \<open>M @ [sp_octet] @ T @ [sp_octet] @ V \<noteq> []\<close> by simp
  have \<open>sp_octet \<noteq> cr_octet\<close> \<open>sp_octet \<noteq> lf_octet\<close> by eval+
  have spc: \<open>separator_or_control cr_octet\<close> \<open>separator_or_control lf_octet\<close> unfolding separator_or_control_def by simp_all
  have \<open>\<forall>c \<in> set (M @ [sp_octet] @ T @ [sp_octet] @ V). c \<noteq> cr_octet \<and> c \<noteq> lf_octet\<close>
  proof
    fix c assume \<open>c \<in> set (M @ [sp_octet] @ T @ [sp_octet] @ V)\<close>
    then have \<open>c \<in> set M \<or> c = sp_octet \<or> c \<in> set T \<or> c \<in> set V\<close> by auto
    then show \<open>c \<noteq> cr_octet \<and> c \<noteq> lf_octet\<close>
    proof (elim disjE)
      assume \<open>c \<in> set M\<close> then show ?thesis using mf(2) spc by blast
    next
      assume \<open>c = sp_octet\<close> then show ?thesis using \<open>sp_octet \<noteq> cr_octet\<close> \<open>sp_octet \<noteq> lf_octet\<close> by simp
    next
      assume \<open>c \<in> set T\<close> then show ?thesis using mf(4) spc by blast
    next
      assume \<open>c \<in> set V\<close> then show ?thesis using mf(6) spc by blast
    qed
  qed
  then show \<open>\<forall>c \<in> set (M @ [sp_octet] @ T @ [sp_octet] @ V). c \<noteq> cr_octet \<and> c \<noteq> lf_octet\<close> .
qed

subsection \<open>Repairs of the profile\<close>

lemma no_cr_crlf_free: \<open>cr_octet \<notin> set w \<Longrightarrow> crlf_free w\<close>
  by (induction w rule: crlf_free.induct) auto

lemma lenient_start_line_ok:
  assumes \<open>l \<noteq> []\<close> \<open>crlf_free l\<close>
  shows \<open>lenient_start_line l \<noteq> [] \<and> crlf_free (lenient_start_line l)\<close>
proof (cases \<open>\<exists>a b c. split_words_acc [] l = [a, b, c]\<close>)
  case True
  then obtain a b c where w: \<open>split_words_acc [] l = [a, b, c]\<close> by blast
  have ab: \<open>\<forall>x \<in> set [a, b, c]. x \<noteq> [] \<and> (\<forall>y \<in> set x. \<not> is_ws_sep y)\<close>
  proof
    fix x assume \<open>x \<in> set [a, b, c]\<close>
    then have \<open>x \<in> set (split_words_acc [] l)\<close> using w by simp
    from split_words_acc_words[of \<open>[]\<close> x l] this show \<open>x \<noteq> [] \<and> (\<forall>y \<in> set x. \<not> is_ws_sep y)\<close> by simp
  qed
  have cr: \<open>\<not> is_ws_sep cr_octet \<Longrightarrow> False\<close> unfolding is_ws_sep_def by simp
  have \<open>cr_octet \<notin> set (a @ [sp_octet] @ b @ [sp_octet] @ c)\<close> using ab cr by auto
  then show ?thesis using w ab unfolding lenient_start_line_def by (simp add: no_cr_crlf_free)
next
  case False
  then have \<open>lenient_start_line l = l\<close> unfolding lenient_start_line_def by (auto split: list.splits)
  then show ?thesis using assms by simp
qed

lemma es_repair_lines:
  \<open>repair_lines (lenient es_profile_config) (sl # hs) = lenient_start_line sl # fold_obs hs\<close>
  unfolding repair_lines_def es_profile_config_leniency es_profile_leniency_def by simp

lemma es_repair_lines_Nil: \<open>repair_lines (lenient es_profile_config) [] = []\<close>
  unfolding repair_lines_def by simp

lemma foldl_fold_step_nonempty: \<open>acc \<noteq> [] \<Longrightarrow> foldl obs_fold_step acc hs \<noteq> []\<close>
proof (induction hs arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons h hs)
  have \<open>obs_fold_step acc h \<noteq> []\<close> unfolding obs_fold_step_def by simp
  from Cons.IH[OF this] show ?case by simp
qed

subsection \<open>The shape\<close>

lemma es_shape:
  assumes \<open>profile_complete q\<close>
  obtains k sl hs plines req where
    \<open>q = leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ req_body req\<close>
    \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl # hs)\<close>
    \<open>split_words_acc [] sl = [req_method req, req_target req, req_version req]\<close>
    \<open>fold_obs hs = plines\<close> \<open>list_all2 parses_field_line plines (req_fields req)\<close>
    \<open>\<And>h hs'. hs = h # hs' \<Longrightarrow> \<not> starts_ws h\<close>
    \<open>parses_request (normalise (lenient es_profile_config) q) req\<close>
    \<open>es_profile_request_ok req\<close>
    \<open>body_complete (body_framing es_profile_config req) (req_body req)\<close>
proof -
  from assms obtain req where p1: \<open>parses_request (normalise (lenient es_profile_config) q) req\<close> and ok: \<open>es_profile_request_ok req\<close>
    unfolding profile_complete_def by blast
  from assms have cr: \<open>complete_request es_profile_config es_profile_selection q\<close> unfolding profile_complete_def by simp
  then obtain ls after req0 where hl: \<open>head_lines (lenient es_profile_config) q = Some (ls, after)\<close>
    and p0: \<open>parses_request (normalise (lenient es_profile_config) q) req0\<close> and bc0: \<open>body_complete (body_framing es_profile_config req0) (req_body req0)\<close>
    unfolding complete_request_def by blast
  have r0: \<open>req0 = req\<close> by (rule parses_request_unique[OF p0 p1])
  with bc0 have bc: \<open>body_complete (body_framing es_profile_config req) (req_body req)\<close> by simp
  have hl2: \<open>split_head_n (length (strip_leading False q) + 1) False (strip_leading False q) = Some (ls, after)\<close>
    using hl by (simp add: head_lines_def es_profile_config_leniency es_profile_leniency_def Let_def del: split_head_n.simps)
  from strip_leading_lead[of q] obtain k where kq: \<open>q = leading_crlfs k @ strip_leading False q\<close> by blast
  have wr: \<open>strip_leading False q = render_lines ls @ crlf_octets @ after\<close> using split_head_n_reconstructs[OF hl2] by (simp add: render_lines_def)
  have lsok: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) ls\<close> by (rule split_head_n_lines[OF hl2])
  have nrm: \<open>normalise (lenient es_profile_config) q = render_lines (repair_lines (lenient es_profile_config) ls) @ crlf_octets @ after\<close>
    unfolding normalise_def using hl by (simp add: render_lines_def)
  from parses_request_parts[OF p1] obtain lines where
    m: \<open>req_method req \<in> lang method\<close> \<open>req_target req \<in> lang request_target\<close> \<open>req_version req \<in> lang HTTP_version\<close> and
    ll: \<open>list_all2 parses_field_line lines (req_fields req)\<close> and
    pr: \<open>normalise (lenient es_profile_config) q = render_lines ((req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) # lines) @ crlf_octets @ req_body req\<close> .
  define L0 where \<open>L0 = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req\<close>
  note rl = request_line_free[OF m]
  have lf: \<open>\<forall>l \<in> set lines. l \<noteq> [] \<and> \<not> starts_ws l \<and> (\<forall>c \<in> set l. \<not> ctl_octet c)\<close> by (rule parsed_field_lines_facts[OF ll])
  have ls2: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> cr_octet \<notin> set l \<and> lf_octet \<notin> set l) (L0 # lines)\<close>
  proof -
    have cl: \<open>ctl_octet cr_octet\<close> \<open>ctl_octet lf_octet\<close> unfolding ctl_octet_def by simp_all
    show ?thesis using rl lf cl unfolding L0_def by (auto simp: list_all_iff)
  qed
  have lsne: \<open>ls \<noteq> []\<close>
  proof
    assume \<open>ls = []\<close>
    then have \<open>render_lines [] @ crlf_octets @ after = render_lines (L0 # lines) @ crlf_octets @ req_body req\<close> using nrm pr es_repair_lines_Nil unfolding L0_def by simp
    then have e: \<open>crlf_octets @ after = L0 @ crlf_octets @ concat (map (\<lambda>l. l @ crlf_octets) lines) @ crlf_octets @ req_body req\<close> by (simp add: render_lines_def)
    from rl(1) have ne: \<open>L0 \<noteq> []\<close> by (simp add: L0_def)
    then obtain c x where \<open>L0 = c # x\<close> by (cases L0) auto
    then have \<open>c = cr_octet\<close> using e by simp
    then have cin: \<open>c \<in> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close>
      using \<open>L0 = c # x\<close> unfolding L0_def by (metis list.set_intros(1))
    show False using rl(2) cin \<open>c = cr_octet\<close> by blast
  qed
  then obtain sl hs where lsd: \<open>ls = sl # hs\<close> by (cases ls) auto
  have slok: \<open>sl \<noteq> [] \<and> crlf_free sl\<close> and hsok: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) hs\<close> using lsok lsd by simp_all
  have fold_ok: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) (fold_obs hs)\<close>
    unfolding fold_obs_eq by (rule foldl_fold_step_ok[OF _ hsok]) simp
  have ls1: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) (lenient_start_line sl # fold_obs hs)\<close>
    using lenient_start_line_ok[OF conjunct1[OF slok] conjunct2[OF slok]] fold_ok by simp
  have eq: \<open>render_lines (lenient_start_line sl # fold_obs hs) @ crlf_octets @ after = render_lines (L0 # lines) @ crlf_octets @ req_body req\<close>
    using nrm pr lsd es_repair_lines unfolding L0_def by simp
  from render_lines_unique_crlf[OF ls1 ls2 eq] have u: \<open>lenient_start_line sl = L0\<close> \<open>fold_obs hs = lines\<close> \<open>after = req_body req\<close> by simp_all
  have words: \<open>split_words_acc [] sl = [req_method req, req_target req, req_version req]\<close>
    by (rule lenient_start_line_words[OF u(1)[unfolded L0_def] m])
  have sl_lf: \<open>lf_octet \<notin> set sl\<close>
  proof
    assume \<open>lf_octet \<in> set sl\<close>
    have wsl: \<open>\<not> is_ws_sep lf_octet\<close> unfolding is_ws_sep_def ows_octet_def by simp
    have lfs: \<open>separator_or_control lf_octet\<close> unfolding separator_or_control_def by simp
    note mf = method_facts(2)[OF m(1)] target_facts(2)[OF m(2)] version_facts(2)[OF m(3)]
    show False using lenient_start_line_cover[OF words \<open>lf_octet \<in> set sl\<close>] wsl lfs mf by blast
  qed
  have nolf: \<open>\<forall>y \<in> set (foldl obs_fold_step [] hs). lf_octet \<notin> set y\<close>
  proof
    fix y assume y: \<open>y \<in> set (foldl obs_fold_step [] hs)\<close>
    then have \<open>y \<in> set lines\<close> using u(2) unfolding fold_obs_eq by simp
    then show \<open>lf_octet \<notin> set y\<close> using lf unfolding ctl_octet_def by auto
  qed
  from foldl_fold_step_lf[OF nolf] have soundness_header_stage_lf: \<open>\<forall>y \<in> set hs. lf_octet \<notin> set y\<close> by simp
  have rawok: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl # hs)\<close>
    using slok sl_lf hsok soundness_header_stage_lf unfolding lf_free_def by (auto simp: list_all_iff)
  have hd_ws: \<open>\<And>h hs'. hs = h # hs' \<Longrightarrow> \<not> starts_ws h\<close>
  proof
    fix h hs' assume hh: \<open>hs = h # hs'\<close> and sw: \<open>starts_ws h\<close>
    have fs: \<open>obs_fold_step [] h = [h]\<close> unfolding obs_fold_step_def by simp
    have e1: \<open>foldl obs_fold_step [] hs = lines\<close> using u(2) unfolding fold_obs_eq by simp
    have e2: \<open>foldl obs_fold_step [] hs = foldl obs_fold_step [h] hs'\<close> using hh fs by simp
    have \<open>starts_ws (hd (foldl obs_fold_step [h] hs'))\<close> using fold_obs_head_ws[of \<open>[h]\<close> hs'] sw by simp
    then have \<open>starts_ws (hd lines)\<close> using e1 e2 by simp
    moreover have \<open>lines \<noteq> []\<close> using e1 e2 foldl_fold_step_nonempty[of \<open>[h]\<close> hs'] by simp
    ultimately show False using lf by (cases lines) auto
  qed
  have qshape: \<open>q = leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ req_body req\<close>
    using kq wr lsd u(3) by metis
  show thesis
    by (rule that[OF qshape rawok words u(2) ll hd_ws p1 ok bc])
qed

end
