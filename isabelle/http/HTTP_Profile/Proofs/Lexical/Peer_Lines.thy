theory Peer_Lines
  imports Peer_Shape Peer_Squash
begin

section \<open>Folding and the empty lines before the request-line\<close>

text \<open>
  Facts about the repairs of the profile (@{const strip_leading}, @{const fold_obs}, @{const lenient_start_line}) that keep the lines non-empty and CRLF-free, and do not lose a LF.
  They are the steps from the lines that the profile cuts to the lines of the parsed request (theory @{text Peer_ES_Shape}).
\<close>

subsection \<open>Version, the empty lines before the request-line\<close>

lemma HTTP_version_no_sep_ctl: \<open>octets_satisfy (\<lambda>c. \<not> separator_or_control c) HTTP_version\<close>
  unfolding HTTP_version_def separator_or_control_def by eval

lemma HTTP_version_nonnull: \<open>abnf_nonempty HTTP_version\<close>
  unfolding HTTP_version_def by eval

lemma version_facts:
  assumes \<open>v \<in> lang HTTP_version\<close>
  shows \<open>v \<noteq> []\<close> \<open>\<forall>c \<in> set v. \<not> separator_or_control c\<close>
  using assms abnf_nonempty_lang[OF HTTP_version_nonnull] octets_satisfy_lang[OF HTTP_version_no_sep_ctl] by blast+

definition leading_crlfs :: \<open>nat \<Rightarrow> octet list\<close> where
  \<open>leading_crlfs k = concat (replicate k crlf_octets)\<close>

lemma strip_leading_lead:
  \<open>\<exists>k. q = leading_crlfs k @ strip_leading False q \<and> (\<forall>r. strip_leading False q \<noteq> cr_octet # lf_octet # r)\<close>
proof (induction q rule: length_induct)
  case (1 q)
  show ?case
  proof (cases q)
    case Nil then show ?thesis by (auto intro: exI[of _ 0] simp: leading_crlfs_def)
  next
    case (Cons c r)
    show ?thesis
    proof (cases \<open>c = cr_octet\<close>)
      case False
      with Cons show ?thesis by (auto intro: exI[of _ 0] simp: leading_crlfs_def)
    next
      case crc: True
      show ?thesis
      proof (cases r)
        case Nil with crc Cons show ?thesis by (auto intro: exI[of _ 0] simp: leading_crlfs_def)
      next
        case (Cons d r')
        show ?thesis
        proof (cases \<open>d = lf_octet\<close>)
          case False
          with crc Cons \<open>q = c # r\<close> show ?thesis by (auto intro: exI[of _ 0] simp: leading_crlfs_def)
        next
          case True
          have l: \<open>length r' < length q\<close> using Cons \<open>q = c # r\<close> by simp
          from 1(1)[rule_format, OF l] obtain k where k: \<open>r' = leading_crlfs k @ strip_leading False r'\<close> \<open>\<forall>x. strip_leading False r' \<noteq> cr_octet # lf_octet # x\<close> by blast
          have s: \<open>strip_leading False q = strip_leading False r'\<close> using crc True Cons \<open>q = c # r\<close> by simp
          have \<open>q = leading_crlfs (Suc k) @ strip_leading False q\<close>
            using k(1) s crc True Cons \<open>q = c # r\<close> by (simp add: leading_crlfs_def)
          then show ?thesis using k(2) s by (auto intro: exI[of _ \<open>Suc k\<close>])
        qed
      qed
    qed
  qed
qed

subsection \<open>Folding of the field lines of the profile\<close>

definition obs_fold_step :: \<open>octet list list \<Rightarrow> octet list \<Rightarrow> octet list list\<close> where
  \<open>obs_fold_step acc l =
    (if acc \<noteq> [] \<and> starts_ws l then butlast acc @ [rtrim_ows (last acc) @ [sp_octet] @ ltrim_ows l] else acc @ [l])\<close>

lemma fold_obs_eq: \<open>fold_obs hs = foldl obs_fold_step [] hs\<close>
  unfolding fold_obs_def obs_fold_step_def by simp

lemma ltrim_crlf_free: \<open>crlf_free w \<Longrightarrow> crlf_free (ltrim_ows w)\<close>
  unfolding ltrim_ows_def by (metis takeWhile_dropWhile_id crlf_free_suffix)

lemma rtrim_crlf_free: \<open>crlf_free w \<Longrightarrow> crlf_free (rtrim_ows w)\<close>
proof -
  assume h: \<open>crlf_free w\<close>
  obtain u t where d: \<open>w = u @ t\<close> \<open>rtrim_ows w = u\<close> by (rule rtrim_ows_decomp)
  from h d show ?thesis by (metis crlf_free_prefix)
qed

lemma ltrim_keeps: \<open>c \<in> set w \<Longrightarrow> \<not> ows_octet c \<Longrightarrow> c \<in> set (ltrim_ows w)\<close>
  unfolding ltrim_ows_def by (induction w) auto

lemma rtrim_keeps: \<open>c \<in> set w \<Longrightarrow> \<not> ows_octet c \<Longrightarrow> c \<in> set (rtrim_ows w)\<close>
proof -
  assume h: \<open>c \<in> set w\<close> \<open>\<not> ows_octet c\<close>
  obtain u t where d: \<open>w = u @ t\<close> \<open>rtrim_ows w = u\<close> \<open>\<forall>x \<in> set t. ows_octet x\<close> \<open>u = [] \<or> \<not> ows_octet (last u)\<close> by (rule rtrim_ows_decomp)
  from h d show ?thesis by auto
qed

lemma obs_fold_step_ok:
  assumes \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) acc\<close> \<open>l \<noteq> []\<close> \<open>crlf_free l\<close>
  shows \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) (obs_fold_step acc l)\<close>
proof (cases \<open>acc \<noteq> [] \<and> starts_ws l\<close>)
  case True
  have a: \<open>acc = butlast acc @ [last acc]\<close> using True by simp
  have all: \<open>\<forall>x \<in> set acc. x \<noteq> [] \<and> crlf_free x\<close> using assms(1) by (simp add: list_all_iff)
  have b: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) (butlast acc)\<close> using all by (auto simp: list_all_iff dest: in_set_butlastD)
  have la: \<open>crlf_free (last acc)\<close> using all True by (simp add: last_in_set)
  have c1: \<open>crlf_free (rtrim_ows (last acc))\<close> by (rule rtrim_crlf_free[OF la])
  have c2: \<open>crlf_free (ltrim_ows l)\<close> by (rule ltrim_crlf_free[OF assms(3)])
  have sp1: \<open>crlf_free [sp_octet]\<close> by simp
  have spne: \<open>sp_octet \<noteq> cr_octet\<close> by eval
  have splf: \<open>sp_octet \<noteq> lf_octet\<close> by eval
  have \<open>crlf_free ([sp_octet] @ ltrim_ows l)\<close> using c2 sp1 spne by (subst crlf_free_append) simp
  then have \<open>crlf_free (rtrim_ows (last acc) @ ([sp_octet] @ ltrim_ows l))\<close> using c1 splf by (subst crlf_free_append) auto
  then show ?thesis using True b unfolding obs_fold_step_def by simp
next
  case False
  have e: \<open>obs_fold_step acc l = acc @ [l]\<close> unfolding obs_fold_step_def by (rule if_not_P[OF False])
  show ?thesis using assms e by (simp add: list_all_iff)
qed

lemma foldl_fold_step_ok:
  \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) acc \<Longrightarrow> list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) hs \<Longrightarrow>
    list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) (foldl obs_fold_step acc hs)\<close>
proof (induction hs arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons l hs)
  from obs_fold_step_ok[OF Cons.prems(1)] Cons.prems(2)
  have \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) (obs_fold_step acc l)\<close> by simp
  from Cons.IH[OF this] Cons.prems(2) show ?case by simp
qed

lemma foldl_fold_step_lf:
  \<open>\<forall>y \<in> set (foldl obs_fold_step acc hs). lf_octet \<notin> set y \<Longrightarrow>
    (\<forall>y \<in> set acc. lf_octet \<notin> set y) \<and> (\<forall>y \<in> set hs. lf_octet \<notin> set y)\<close>
proof (induction hs arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons l hs)
  from Cons.IH[of \<open>obs_fold_step acc l\<close>] Cons.prems
  have ih: \<open>(\<forall>y \<in> set (obs_fold_step acc l). lf_octet \<notin> set y)\<close> \<open>\<forall>y \<in> set hs. lf_octet \<notin> set y\<close> by simp_all
  have lf: \<open>\<not> ows_octet lf_octet\<close> unfolding ows_octet_def by simp
  show ?case
  proof (cases \<open>acc \<noteq> [] \<and> starts_ws l\<close>)
    case True
    have a: \<open>acc = butlast acc @ [last acc]\<close> using True by simp
    from ih(1) True have h: \<open>\<forall>y \<in> set (butlast acc). lf_octet \<notin> set y\<close> \<open>lf_octet \<notin> set (rtrim_ows (last acc) @ [sp_octet] @ ltrim_ows l)\<close>
      unfolding obs_fold_step_def by simp_all
    have \<open>lf_octet \<notin> set l\<close> using h(2) ltrim_keeps[OF _ lf] by auto
    have nl: \<open>lf_octet \<notin> set (last acc)\<close> using h(2) rtrim_keeps[OF _ lf] by auto
    have sa: \<open>set acc = set (butlast acc @ [last acc])\<close> by (rule arg_cong[OF a])
    have \<open>\<forall>y \<in> set acc. lf_octet \<notin> set y\<close> using sa h(1) nl by auto
    then show ?thesis using \<open>lf_octet \<notin> set l\<close> ih(2) by simp
  next
    case False
    with ih(1) show ?thesis unfolding obs_fold_step_def by (simp add: ih(2))
  qed
qed

lemma fold_obs_head_ws:
  assumes \<open>acc \<noteq> []\<close> \<open>starts_ws (hd acc)\<close>
  shows \<open>starts_ws (hd (foldl obs_fold_step acc hs))\<close>
  using assms
proof (induction hs arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons l hs)
  have \<open>obs_fold_step acc l \<noteq> [] \<and> starts_ws (hd (obs_fold_step acc l))\<close>
  proof (cases \<open>acc \<noteq> [] \<and> starts_ws l\<close>)
    case False
    with Cons.prems show ?thesis unfolding obs_fold_step_def by (cases acc) simp_all
  next
    case True
    obtain a list where acc: \<open>acc = a # list\<close> using True by (cases acc) auto
    have ha: \<open>starts_ws a\<close> using Cons.prems(2) acc by simp
    show ?thesis
    proof (cases list)
      case (Cons b bs)
      have \<open>obs_fold_step acc l = a # (butlast (b # bs) @ [rtrim_ows (last (b # bs)) @ sp_octet # ltrim_ows l])\<close>
        unfolding obs_fold_step_def using True acc Cons by simp
      then show ?thesis using ha by simp
    next
      case Nil
      have f: \<open>obs_fold_step acc l = [rtrim_ows a @ sp_octet # ltrim_ows l]\<close> unfolding obs_fold_step_def using True acc Nil by simp
      obtain u t where d: \<open>a = u @ t\<close> \<open>rtrim_ows a = u\<close> \<open>\<forall>x \<in> set t. ows_octet x\<close> \<open>u = [] \<or> \<not> ows_octet (last u)\<close> by (rule rtrim_ows_decomp)
      show ?thesis
      proof (cases u)
        case u: Nil
        show ?thesis using f d u unfolding starts_ws_def ows_octet_def by simp
      next
        case u: (Cons x xs)
        have \<open>hd a = x\<close> using d(1) u by simp
        with ha have \<open>ows_octet x\<close> unfolding starts_ws_def by simp
        then show ?thesis using f d u unfolding starts_ws_def by simp
      qed
    qed
  qed
  from Cons.IH[of \<open>obs_fold_step acc l\<close>] this show ?case by simp
qed

end
