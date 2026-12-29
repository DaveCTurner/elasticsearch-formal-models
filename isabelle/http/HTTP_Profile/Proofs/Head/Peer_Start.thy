theory Peer_Start
  imports Peer_Head
begin

section \<open>The request-line: no repair of a peer changes method, target or version\<close>

text \<open>
  The profile reads a request-line as three words separated by runs of separators (SP, HTAB, VT, FF, CR). A peer may do the same with a smaller set of separators (@{const peer_start_line}),
  and may replace a bare CR, LF or NUL by SP. If the result is a request-line of the grammar, then it has the same method, target and version as the profile's.
  Two facts do the work: SP is a separator for every peer, so the three words of the peer contain no SP; and the grammar allows exactly two SP in a request-line.
\<close>

subsection \<open>Words of the peer\<close>

lemma peer_words_cover: \<open>c \<in> set cur \<Longrightarrow> c \<in> set (concat (peer_words sep i cur r))\<close>
proof (induction r arbitrary: cur i)
  case Nil then show ?case by (cases cur) simp_all
next
  case (Cons d r)
  show ?case
  proof (cases \<open>sep d i\<close>)
    case True then show ?thesis using Cons.prems by (cases cur) auto
  next
    case False then show ?thesis using Cons.IH[of \<open>d # cur\<close> \<open>Suc i\<close>] Cons.prems by simp
  qed
qed

lemma peer_words_no_sep:
  assumes \<open>\<forall>j. sep c0 j\<close> \<open>c0 \<notin> set cur\<close> \<open>w \<in> set (peer_words sep i cur r)\<close>
  shows \<open>c0 \<notin> set w\<close>
  using assms
proof (induction r arbitrary: cur i)
  case Nil then show ?case by (auto split: if_splits)
next
  case (Cons d r)
  show ?case
  proof (cases \<open>sep d i\<close>)
    case True
    then show ?thesis using Cons.prems Cons.IH[of \<open>[]\<close> \<open>Suc i\<close>] by (auto split: if_splits)
  next
    case False
    have \<open>d \<noteq> c0\<close> using False Cons.prems(1) by auto
    then show ?thesis using False Cons.prems Cons.IH[of \<open>d # cur\<close> \<open>Suc i\<close>] by simp
  qed
qed

lemma peer_words_eq_split_words_acc:
  assumes \<open>\<forall>j c. sep c j \<longrightarrow> is_ws_sep c\<close> \<open>\<forall>c \<in> set cur. \<not> is_ws_sep c\<close>
    \<open>\<forall>w \<in> set (peer_words sep i cur r). \<forall>c \<in> set w. \<not> is_ws_sep c\<close>
  shows \<open>split_words_acc cur r = peer_words sep i cur r\<close>
  using assms
proof (induction r arbitrary: cur i)
  case Nil then show ?case by simp
next
  case (Cons d r)
  show ?case
  proof (cases \<open>sep d i\<close>)
    case True
    note sd = True
    then have wd: \<open>is_ws_sep d\<close> using Cons.prems(1) by blast
    show ?thesis
    proof (cases \<open>cur = []\<close>)
      case True
      then show ?thesis using sd True wd Cons.IH[of \<open>[]\<close> \<open>Suc i\<close>] Cons.prems by simp
    next
      case False
      then show ?thesis using sd False wd Cons.IH[of \<open>[]\<close> \<open>Suc i\<close>] Cons.prems by simp
    qed
  next
    case False
    have nw: \<open>\<not> is_ws_sep d\<close>
    proof
      assume wd: \<open>is_ws_sep d\<close>
      have \<open>d \<in> set (d # cur)\<close> by simp
      from peer_words_cover[OF this, of sep \<open>Suc i\<close> r]
      have \<open>d \<in> set (concat (peer_words sep (Suc i) (d # cur) r))\<close> .
      then show False using wd Cons.prems(3) False by auto
    qed
    show ?thesis using False nw Cons.IH[of \<open>d # cur\<close> \<open>Suc i\<close>] Cons.prems by simp
  qed
qed

subsection \<open>Counting SP\<close>

lemma count_sp_map_ctl: \<open>count_list (map control_to_sp w) sp_octet = count_list w sp_octet + length (filter ctl_octet w)\<close>
proof (induction w)
  case Nil then show ?case by simp
next
  case (Cons c w)
  show ?case
  proof (cases \<open>ctl_octet c\<close>)
    case True
    then have \<open>c \<noteq> sp_octet\<close> using sp_not_ctl by blast
    then show ?thesis using True Cons.IH by (simp add: control_to_sp_def)
  next
    case False
    then show ?thesis using Cons.IH by (simp add: control_to_sp_def)
  qed
qed

lemma filter_ctl_empty: \<open>length (filter ctl_octet w) = 0 \<Longrightarrow> \<forall>c \<in> set w. \<not> ctl_octet c\<close>
  by (simp add: filter_empty_conv)

lemma sp_not_in_word:
  assumes \<open>\<forall>c \<in> set w. \<not> separator_or_control c\<close> shows \<open>sp_octet \<notin> set w\<close>
  using assms unfolding separator_or_control_def by blast

subsection \<open>Characters that are separators are kept\<close>

lemma control_to_sp_ws_sep: \<open>c \<noteq> lf_octet \<Longrightarrow> c \<noteq> nul_octet \<Longrightarrow> is_ws_sep (control_to_sp c) = is_ws_sep c\<close>
  unfolding control_to_sp_def ctl_octet_def using ws_sep_SP
  by (cases \<open>c = cr_octet\<close>) (auto simp: is_ws_sep_def ows_octet_def)

lemma split_words_acc_map_ctl:
  assumes \<open>\<forall>c \<in> set cur \<union> set r. c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
  shows \<open>split_words_acc (map control_to_sp cur) (map control_to_sp r) = map (map control_to_sp) (split_words_acc cur r)\<close>
  using assms
proof (induction r arbitrary: cur)
  case Nil then show ?case by (simp add: rev_map)
next
  case (Cons d r)
  have wd: \<open>is_ws_sep (control_to_sp d) = is_ws_sep d\<close> using control_to_sp_ws_sep Cons.prems by simp
  show ?case
  proof (cases \<open>is_ws_sep d\<close>)
    case True
    note sd = True
    show ?thesis
    proof (cases \<open>cur = []\<close>)
      case True
      then show ?thesis using Cons.IH[of \<open>[]\<close>] Cons.prems by (simp add: sd wd True)
    next
      case False
      then show ?thesis using Cons.IH[of \<open>[]\<close>] Cons.prems by (simp add: sd wd False rev_map)
    qed
  next
    case False
    then show ?thesis using wd Cons.IH[of \<open>d # cur\<close>] Cons.prems by simp
  qed
qed

subsection \<open>The statement\<close>

lemma start_line_octets:
  assumes \<open>split_words_acc [] sl = [M, T, V]\<close> \<open>M \<in> lang method\<close> \<open>T \<in> lang request_target\<close> \<open>V \<in> lang HTTP_version\<close>
  shows \<open>\<forall>c \<in> set sl. c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
proof
  fix c assume c: \<open>c \<in> set sl\<close>
  note mf = method_facts(2)[OF assms(2)] target_facts(2)[OF assms(3)] version_facts(2)[OF assms(4)]
  have lfs: \<open>separator_or_control lf_octet\<close> \<open>separator_or_control nul_octet\<close> unfolding separator_or_control_def by simp_all
  have wl: \<open>\<not> is_ws_sep lf_octet\<close> \<open>\<not> is_ws_sep nul_octet\<close> unfolding is_ws_sep_def ows_octet_def by eval+
  from lenient_start_line_cover[OF assms(1) c] show \<open>c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
  proof (elim disjE)
    assume \<open>is_ws_sep c\<close> then show ?thesis using wl by auto
  next
    assume \<open>c \<in> set M\<close> then show ?thesis using mf(1) lfs by auto
  next
    assume \<open>c \<in> set T\<close> then show ?thesis using mf(2) lfs by auto
  next
    assume \<open>c \<in> set V\<close> then show ?thesis using mf(3) lfs by auto
  qed
qed

theorem start_line_agrees:
  assumes w: \<open>split_words_acc [] sl = [M, T, V]\<close> and m: \<open>M \<in> lang method\<close> \<open>T \<in> lang request_target\<close> \<open>V \<in> lang HTTP_version\<close>
    and fx: \<open>peer_fix_ctl s ofs 0 (peer_start_line s sl) = Some l'\<close>
    and l': \<open>l' = M' @ [sp_octet] @ T' @ [sp_octet] @ V'\<close> and m': \<open>M' \<in> lang method\<close> \<open>T' \<in> lang request_target\<close> \<open>V' \<in> lang HTTP_version\<close>
  shows \<open>M' = M \<and> T' = T \<and> V' = V\<close>
proof -
  note mf = method_facts(2)[OF m(1)] target_facts(2)[OF m(2)] version_facts(2)[OF m(3)]
  note mf' = method_facts(2)[OF m'(1)] target_facts(2)[OF m'(2)] version_facts(2)[OF m'(3)]
  note ne = method_facts(1)[OF m(1)] target_facts(1)[OF m(2)] version_facts(1)[OF m(3)]
  note ne' = method_facts(1)[OF m'(1)] target_facts(1)[OF m'(2)] version_facts(1)[OF m'(3)]
  have nws: \<open>\<And>X. \<forall>c \<in> set X. \<not> separator_or_control c \<Longrightarrow> \<forall>c \<in> set X. \<not> is_ws_sep c\<close> using separator_or_control_not_ws_sep by blast
  have lfn: \<open>\<forall>c \<in> set sl. c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close> by (rule start_line_octets[OF w m])
  have lfn_all: \<open>\<forall>c \<in> set [] \<union> set sl. c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close> using lfn by simp
  show ?thesis
  proof (cases \<open>peer_start_line s sl = sl\<close>)
    case True
    with fx have l'e: \<open>l' = map control_to_sp sl\<close> by (simp add: peer_fix_ctl_Some)
    have w1: \<open>split_words_acc [] l' = map (map control_to_sp) [M, T, V]\<close>
      using split_words_acc_map_ctl[OF lfn_all] w l'e by simp
    have noctl: \<open>\<And>X. \<forall>c \<in> set X. \<not> separator_or_control c \<Longrightarrow> map control_to_sp X = X\<close>
      by (rule map_ctl_to_sp_id) (simp add: separator_or_control_def ctl_octet_def)
    have \<open>split_words_acc [] l' = [M', T', V']\<close>
      unfolding l' by (rule split_words_acc_three[OF ne'(1) ne'(2) ne'(3) nws[OF mf'(1)] nws[OF mf'(2)] nws[OF mf'(3)]])
    with w1 noctl[OF mf(1)] noctl[OF mf(2)] noctl[OF mf(3)]
    show ?thesis by simp
  next
    case False
    have st: \<open>start_ws s\<close>
    proof (rule ccontr)
      assume \<open>\<not> start_ws s\<close>
      then have \<open>peer_start_line s sl = sl\<close> by (simp add: peer_start_line_def)
      with False show False by contradiction
    qed
    obtain a b c where abc: \<open>peer_words (\<lambda>c i. c = sp_octet \<or> ((c = htab_octet \<or> c = vt_octet \<or> c = ff_octet \<or> c = cr_octet) \<and> start_sep s i)) 0 [] sl = [a, b, c]\<close>
      \<open>peer_start_line s sl = a @ [sp_octet] @ b @ [sp_octet] @ c\<close>
    proof -
      define ws where \<open>ws = peer_words (\<lambda>c i. c = sp_octet \<or> ((c = htab_octet \<or> c = vt_octet \<or> c = ff_octet \<or> c = cr_octet) \<and> start_sep s i)) 0 [] sl\<close>
      have psl: \<open>peer_start_line s sl = (case ws of [a, b, c] \<Rightarrow> a @ [sp_octet] @ b @ [sp_octet] @ c | _ \<Rightarrow> sl)\<close>
        using st unfolding peer_start_line_def ws_def by simp
      have ex: \<open>\<exists>a b c. ws = [a, b, c]\<close>
      proof (rule ccontr)
        assume nex: \<open>\<not> (\<exists>a b c. ws = [a, b, c])\<close>
        have \<open>peer_start_line s sl = sl\<close> unfolding psl using nex by (auto split: list.splits)
        with False show False by contradiction
      qed
      then obtain a b c where \<open>ws = [a, b, c]\<close> by blast
      then show thesis using that psl unfolding ws_def by simp
    qed
    define sep where \<open>sep = (\<lambda>c i. c = sp_octet \<or> ((c = htab_octet \<or> c = vt_octet \<or> c = ff_octet \<or> c = cr_octet) \<and> start_sep s i))\<close>
    have l'e: \<open>l' = map control_to_sp a @ sp_octet # map control_to_sp b @ sp_octet # map control_to_sp c\<close>
    proof -
      have \<open>l' = map control_to_sp (a @ [sp_octet] @ b @ [sp_octet] @ c)\<close> using peer_fix_ctl_Some fx abc(2) by metis
      moreover have \<open>control_to_sp sp_octet = sp_octet\<close> using sp_not_ctl by (simp add: control_to_sp_def)
      ultimately show ?thesis by simp
    qed
    have abc1: \<open>peer_words sep 0 [] sl = [a, b, c]\<close> using abc(1) by (simp add: sep_def)
    have sepsp: \<open>\<forall>j. sep sp_octet j\<close> by (simp add: sep_def)
    have sepws: \<open>\<forall>j x. sep x j \<longrightarrow> is_ws_sep x\<close>
      unfolding sep_def is_ws_sep_def ows_octet_def by auto
    have inw: \<open>a \<in> set (peer_words sep 0 [] sl)\<close> \<open>b \<in> set (peer_words sep 0 [] sl)\<close> \<open>c \<in> set (peer_words sep 0 [] sl)\<close> using abc1 by simp_all
    have asp: \<open>sp_octet \<notin> set a\<close> \<open>sp_octet \<notin> set b\<close> \<open>sp_octet \<notin> set c\<close>
      using peer_words_no_sep[OF sepsp _ inw(1)] peer_words_no_sep[OF sepsp _ inw(2)] peer_words_no_sep[OF sepsp _ inw(3)] by simp_all
    have cnt: \<open>count_list l' sp_octet = 2\<close>
    proof -
      have z: \<open>\<And>X. sp_octet \<notin> set X \<Longrightarrow> count_list X sp_octet = 0\<close> by (simp add: count_list_0_iff)
      show ?thesis unfolding l' using z[OF sp_not_in_word[OF mf'(1)]] z[OF sp_not_in_word[OF mf'(2)]] z[OF sp_not_in_word[OF mf'(3)]] by simp
    qed
    have cnt2: \<open>count_list l' sp_octet = 2 + (length (filter ctl_octet a) + length (filter ctl_octet b) + length (filter ctl_octet c))\<close>
    proof -
      have z: \<open>\<And>X. sp_octet \<notin> set X \<Longrightarrow> count_list X sp_octet = 0\<close> by (simp add: count_list_0_iff)
      show ?thesis unfolding l'e using count_sp_map_ctl z asp by simp
    qed
    from cnt cnt2 have f0: \<open>length (filter ctl_octet a) = 0\<close> \<open>length (filter ctl_octet b) = 0\<close> \<open>length (filter ctl_octet c) = 0\<close> by simp_all
    have idm: \<open>\<And>X. length (filter ctl_octet X) = 0 \<Longrightarrow> map control_to_sp X = X\<close>
      by (rule map_ctl_to_sp_id) (simp add: filter_empty_conv)
    have l2: \<open>l' = a @ [sp_octet] @ b @ [sp_octet] @ c\<close> using l'e idm f0 by simp
    have l3: \<open>a @ [sp_octet] @ b @ [sp_octet] @ c = M' @ [sp_octet] @ T' @ [sp_octet] @ V'\<close> using l2 l' by simp
    have u: \<open>a = M' \<and> b = T' \<and> c = V'\<close>
      by (rule three_words_unique[OF l3 asp(1) asp(2) sp_not_in_word[OF mf'(1)] sp_not_in_word[OF mf'(2)]])
    have free: \<open>\<forall>x \<in> set (peer_words sep 0 [] sl). \<forall>y \<in> set x. \<not> is_ws_sep y\<close>
      using abc1 u nws[OF mf'(1)] nws[OF mf'(2)] nws[OF mf'(3)] by simp
    have \<open>split_words_acc [] sl = peer_words sep 0 [] sl\<close>
      by (rule peer_words_eq_split_words_acc[OF sepws _ free]) simp
    with abc1 w u show ?thesis by simp
  qed
qed

end
