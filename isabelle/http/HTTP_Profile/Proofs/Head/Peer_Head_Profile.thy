theory Peer_Head_Profile
  imports Peer_Fields
begin

section \<open>The head of a profile-complete message, as read by any peer\<close>

text \<open>
  Main result of this theory (@{text peer_head_exact}): let a message consist of leading empty lines, the raw lines of a head that the profile accepts (request-line, field lines), the empty line
  and any further octets @{text b'}. Whatever the script of the peer, if the peer reads a head from this message, then
  \<^item> it ends the head at the same octet as the profile, and the octets after it are exactly @{text b'}: no repair of the peer moves the boundary of the head;
  \<^item> its request-line has the same method, target and version, and its field lines are those of the profile up to runs of SP.

  The argument, in order: the leading empty lines are skipped by the peer or it rejects (a peer that skips only some of them reads an empty line as the end of an empty head);
  the peer cuts the lines at the same CRLF, since the lines of the head have no LF (so the choice ``a bare LF ends a line'' never fires); the fold of the obs-fold, the replacement of bare CR,
  LF, NUL and the request-line repair are repairs inside the lines only, and by theories @{text Peer_Start} and @{text Peer_Fields} they cannot change what the grammar sees.
  The same theory shows that reading a prefix of a message that contains a complete head gives the same head (@{text peer_head_extend}).
\<close>

subsection \<open>Skipping leading empty lines\<close>

lemma leading_crlfs_Suc: \<open>leading_crlfs (Suc k) = cr_octet # lf_octet # leading_crlfs k\<close>
  by (simp add: leading_crlfs_def)

lemma leading_crlfs_0[simp]: \<open>leading_crlfs 0 = []\<close>
  by (simp add: leading_crlfs_def)

lemma length_lead_crlf: \<open>length (leading_crlfs k) = 2 * k\<close>
  by (induction k) (simp_all add: leading_crlfs_def leading_crlfs_Suc)

lemma skip_leading_lead:
  assumes \<open>c1 \<noteq> lf_octet\<close> \<open>c2 \<noteq> lf_octet\<close>
  shows \<open>\<exists>i \<le> m. peer_skip s o1 (leading_crlfs m @ c1 # c2 # r) = (o1 + 2 * i, leading_crlfs (m - i) @ c1 # c2 # r)\<close>
proof (induction m arbitrary: o1)
  case 0 then show ?case using assms by (auto simp: leading_crlfs_def)
next
  case (Suc m)
  have w: \<open>leading_crlfs (Suc m) @ c1 # c2 # r = cr_octet # lf_octet # (leading_crlfs m @ c1 # c2 # r)\<close> by (simp add: leading_crlfs_Suc)
  show ?case
  proof (cases \<open>skip_lead s o1\<close>)
    case True
    from Suc.IH[of \<open>o1 + 2\<close>] obtain i where i: \<open>i \<le> m\<close> \<open>peer_skip s (o1 + 2) (leading_crlfs m @ c1 # c2 # r) = (o1 + 2 + 2 * i, leading_crlfs (m - i) @ c1 # c2 # r)\<close> by blast
    show ?thesis
      by (rule exI[of _ \<open>Suc i\<close>]) (use True i w in \<open>simp add: add.assoc\<close>)
  next
    case False
    show ?thesis
      by (rule exI[of _ 0]) (use False w in \<open>simp\<close>)
  qed
qed

lemma skip_extend:
  \<open>peer_skip s o1 w = (o2, w') \<Longrightarrow> 2 \<le> length w' \<Longrightarrow> peer_skip s o1 (w @ e) = (o2, w' @ e)\<close>
proof (induction s o1 w rule: peer_skip.induct)
  case (1 s off c1 c2 r)
  show ?case
  proof (cases \<open>c1 = cr_octet \<and> c2 = lf_octet \<and> skip_lead s off\<close>)
    case True
    then have \<open>peer_skip s (off + 2) r = (o2, w')\<close> using "1.prems" by simp
    from "1.IH"(1)[OF True this "1.prems"(2)] True show ?thesis by simp
  next
    case False
    note nf1 = False
    show ?thesis
    proof (cases \<open>c1 = lf_octet \<and> lf_term s off \<and> skip_lead s off\<close>)
      case True
      then have \<open>peer_skip s (Suc off) (c2 # r) = (o2, w')\<close> using "1.prems" nf1 by simp
      from "1.IH"(2)[OF nf1 True this "1.prems"(2)] True show ?thesis by simp
    next
      case False
      have \<open>peer_skip s off (c1 # c2 # r) = (off, c1 # c2 # r)\<close> by (simp only: peer_skip.simps(1) if_not_P[OF nf1], rule if_not_P[OF False])
      have \<open>peer_skip s off (c1 # c2 # r @ e) = (off, c1 # c2 # r @ e)\<close> by (simp only: peer_skip.simps(1) if_not_P[OF nf1], rule if_not_P[OF False])
      moreover from "1.prems"(1) \<open>peer_skip s off (c1 # c2 # r) = (off, c1 # c2 # r)\<close> have \<open>o2 = off \<and> w' = c1 # c2 # r\<close> by simp
      ultimately show ?thesis by simp
    qed
  qed
next
  case (2 s off c1)
  then show ?case by (auto split: if_splits)
next
  case (3 s off)
  then show ?case by simp
qed

lemma split_has_line_len: \<open>peer_split s F off w = Some (x # xs, b) \<Longrightarrow> 2 \<le> length w\<close>
proof (cases w)
  case Nil then show \<open>peer_split s F off w = Some (x # xs, b) \<Longrightarrow> 2 \<le> length w\<close> using split_Nil by blast
next
  case (Cons c w1)
  assume h: \<open>peer_split s F off w = Some (x # xs, b)\<close>
  show \<open>2 \<le> length w\<close>
  proof (cases w1)
    case Nil then show ?thesis using split_single[of s F off c \<open>x # xs\<close> b] h Cons by simp
  next
    case (Cons d w2) then show ?thesis using \<open>w = c # w1\<close> by simp
  qed
qed

lemma peer_head_Some:
  assumes \<open>peer_head s msg = Some (head, off, body)\<close>
  obtains off0 w ofs sl hsT fs sl1 where
    \<open>peer_skip s 0 msg = (off0, w)\<close> \<open>peer_split s (length w + 1) off0 w = Some ((ofs, sl) # hsT, body)\<close>
    \<open>peer_field_lines s hsT = Some fs\<close> \<open>peer_fix_ctl s ofs 0 (peer_start_line s sl) = Some sl1\<close>
    \<open>head = render_lines (sl1 # fs) @ crlf_octets\<close> \<open>off = length msg - length body\<close>
proof -
  obtain off0 w where sk: \<open>peer_skip s 0 msg = (off0, w)\<close> by (cases \<open>peer_skip s 0 msg\<close>)
  from assms sk obtain ls b0 where sp: \<open>peer_split s (length w + 1) off0 w = Some (ls, b0)\<close>
    unfolding peer_head_def by (auto simp del: peer_split.simps split: option.splits prod.splits)
  have ph: \<open>(case ls of [] \<Rightarrow> None
      | (ofs, sl) # hs \<Rightarrow> (case peer_field_lines s hs of None \<Rightarrow> None
          | Some fs \<Rightarrow> (case peer_fix_ctl s ofs 0 (peer_start_line s sl) of None \<Rightarrow> None
              | Some sl' \<Rightarrow> Some (render_lines (sl' # fs) @ crlf_octets, length msg - length b0, b0)))) = Some (head, off, body)\<close>
    using assms sk sp unfolding peer_head_def by (simp del: peer_split.simps)
  show thesis
  proof (cases ls)
    case Nil then show ?thesis using ph by simp
  next
    case (Cons x hsT)
    obtain ofs sl where x: \<open>x = (ofs, sl)\<close> by (cases x)
    from ph Cons x obtain fs where fl: \<open>peer_field_lines s hsT = Some fs\<close>
      by (cases \<open>peer_field_lines s hsT\<close>) auto
    from ph Cons x fl obtain sl1 where sl1: \<open>peer_fix_ctl s ofs 0 (peer_start_line s sl) = Some sl1\<close>
      by (cases \<open>peer_fix_ctl s ofs 0 (peer_start_line s sl)\<close>) auto
    from ph Cons x fl sl1 have hd: \<open>Some (render_lines (sl1 # fs) @ crlf_octets, length msg - length b0, b0) = Some (head, off, body)\<close>
      using ph by (simp only: Cons x list.case prod.case fl sl1 option.case)
    then have hd1: \<open>render_lines (sl1 # fs) @ crlf_octets = head \<and> length msg - length b0 = off \<and> b0 = body\<close>
      by (metis option.inject prod.inject)
    have hb: \<open>b0 = body\<close> and ho: \<open>length msg - length b0 = off\<close> and hh: \<open>render_lines (sl1 # fs) @ crlf_octets = head\<close> using hd1 by blast+
    have hd2: \<open>b0 = body\<close> \<open>head = render_lines (sl1 # fs) @ crlf_octets\<close> \<open>off = length msg - length body\<close>
      using hb ho hh by simp_all
    from sp hd2(1) Cons x have sp': \<open>peer_split s (length w + 1) off0 w = Some ((ofs, sl) # hsT, body)\<close> by simp
    show thesis by (rule that[OF sk sp' fl sl1 hd2(2) hd2(3)])
  qed
qed

subsection \<open>A peer that has read a head reads it again from an extension of the message\<close>

lemma peer_head_extend:
  assumes \<open>peer_head s p = Some (h, off, b)\<close>
  shows \<open>peer_head s (p @ e) = Some (h, off, b @ e)\<close>
proof -
  from assms obtain off0 w ofs sl hsT fs sl1 where
    sk: \<open>peer_skip s 0 p = (off0, w)\<close> and sp: \<open>peer_split s (length w + 1) off0 w = Some ((ofs, sl) # hsT, b)\<close>
    and fl: \<open>peer_field_lines s hsT = Some fs\<close> and sl1: \<open>peer_fix_ctl s ofs 0 (peer_start_line s sl) = Some sl1\<close>
    and hd: \<open>h = render_lines (sl1 # fs) @ crlf_octets\<close> and off: \<open>off = length p - length b\<close>
    by (rule peer_head_Some)
  have l2: \<open>2 \<le> length w\<close> using split_has_line_len sp by blast
  have sk2: \<open>peer_skip s 0 (p @ e) = (off0, w @ e)\<close> by (rule skip_extend[OF sk l2])
  have sp1: \<open>peer_split s (length w + 1) off0 (w @ e) = Some ((ofs, sl) # hsT, b @ e)\<close> using split_extend[OF sp] by simp
  have sp2: \<open>peer_split s (length (w @ e) + 1) off0 (w @ e) = Some ((ofs, sl) # hsT, b @ e)\<close>
  proof -
    have \<open>length (w @ e) + 1 = (length w + 1) + length e\<close> by simp
    then show ?thesis using split_more_fuel[OF sp1, of \<open>length e\<close>] by simp
  qed
  have off_eq: \<open>length (p @ e) - length (b @ e) = off\<close> using off by simp
  show ?thesis
    unfolding peer_head_def
    by (simp only: sk2 prod.case sp2 option.case list.case fl sl1 hd off_eq)
qed

subsection \<open>The head of a profile-accepted message\<close>

lemma peer_start_line_nonempty: \<open>sl \<noteq> [] \<Longrightarrow> peer_start_line s sl \<noteq> []\<close>
  unfolding peer_start_line_def by (auto split: list.splits)

lemma peer_headers_fold:
  assumes \<open>peer_headers s hsT = Some hs'\<close> \<open>\<And>h hs1. map snd hsT = h # hs1 \<Longrightarrow> \<not> starts_ws h\<close>
  shows \<open>peer_fold s [] hsT = Some hs'\<close>
proof (cases hsT)
  case Nil then show ?thesis using assms(1) by (simp add: peer_headers_def)
next
  case (Cons x xs)
  obtain ofs l where x: \<open>x = (ofs, l)\<close> by (cases x)
  have \<open>\<not> starts_ws l\<close> using assms(2)[of l \<open>map snd xs\<close>] Cons x by simp
  then show ?thesis using assms(1) Cons x by (simp add: peer_headers_def)
qed

lemma list_all2_set1_ex: \<open>list_all2 R xs ys \<Longrightarrow> x \<in> set xs \<Longrightarrow> \<exists>y \<in> set ys. R x y\<close>
proof -
  assume h: \<open>list_all2 R xs ys\<close> \<open>x \<in> set xs\<close>
  then obtain i where i: \<open>i < length xs\<close> \<open>xs ! i = x\<close> by (auto simp: in_set_conv_nth)
  have \<open>R (xs ! i) (ys ! i)\<close> using h(1) i(1) by (rule list_all2_nthD)
  moreover have \<open>ys ! i \<in> set ys\<close> using h(1) i(1) by (simp add: list_all2_lengthD)
  ultimately show ?thesis using i(2) by blast
qed

theorem peer_head_exact:
  assumes raw: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl # hs)\<close>
    and words: \<open>split_words_acc [] sl = [M, T, V]\<close> \<open>M \<in> lang method\<close> \<open>T \<in> lang request_target\<close> \<open>V \<in> lang HTTP_version\<close>
    and fo: \<open>fold_obs hs = plines\<close> \<open>list_all2 parses_field_line plines flds\<close>
    and hdws: \<open>\<And>h hs'. hs = h # hs' \<Longrightarrow> \<not> starts_ws h\<close>
    and ph: \<open>peer_head s (leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ b') = Some (head, off, body)\<close>
  shows \<open>\<exists>sl1 fs. head = render_lines (sl1 # fs) @ crlf_octets \<and> body = b' \<and> off = 2 * k + length (render_lines (sl # hs)) + 2 \<and>
      list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs) \<and> list_all2 squash_equal fs plines \<and>
      (\<forall>M' T' V'. sl1 = M' @ [sp_octet] @ T' @ [sp_octet] @ V' \<longrightarrow> M' \<in> lang method \<longrightarrow> T' \<in> lang request_target \<longrightarrow> V' \<in> lang HTTP_version \<longrightarrow>
         M' = M \<and> T' = T \<and> V' = V)\<close>
proof -
  define Y where \<open>Y = render_lines (sl # hs) @ crlf_octets @ b'\<close>
  from raw have sl0: \<open>sl \<noteq> []\<close> \<open>lf_octet \<notin> set sl\<close> by (simp_all add: lf_free_def)
  have hsraw: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) hs\<close> using raw by simp
  from sl0(1) obtain c1 sl1' where sl1': \<open>sl = c1 # sl1'\<close> by (cases sl) auto
  obtain c2 r where Yd: \<open>Y = c1 # c2 # r\<close> and cc: \<open>c1 \<noteq> lf_octet\<close> \<open>c2 \<noteq> lf_octet\<close>
  proof (cases sl1')
    case Nil
    have \<open>c2 = cr_octet\<close> if \<open>Y = c1 # c2 # r\<close> for c2 r using that Nil sl1' unfolding Y_def by (simp add: render_lines_Cons)
    have y: \<open>Y = c1 # cr_octet # (lf_octet # render_lines hs @ crlf_octets @ b')\<close> using Nil sl1' unfolding Y_def by (simp add: render_lines_Cons)
    show thesis by (rule that[OF y]) (use sl0 sl1' crlf_ne in auto)
  next
    case (Cons d sl2)
    have y: \<open>Y = c1 # d # (sl2 @ crlf_octets @ render_lines hs @ crlf_octets @ b')\<close> using Cons sl1' unfolding Y_def by (simp add: render_lines_Cons)
    show thesis by (rule that[OF y]) (use sl0 sl1' Cons in auto)
  qed
  obtain i where i: \<open>i \<le> k\<close> \<open>peer_skip s 0 (leading_crlfs k @ Y) = (0 + 2 * i, leading_crlfs (k - i) @ Y)\<close>
    using skip_leading_lead[OF cc, of k s 0 r] Yd by blast
  have phY: \<open>peer_head s (leading_crlfs k @ Y) = Some (head, off, body)\<close> using ph unfolding Y_def by simp
  from peer_head_Some[OF phY] obtain off0 w ofs sl2 hsT fs sl1 where
    sk: \<open>peer_skip s 0 (leading_crlfs k @ Y) = (off0, w)\<close> and sp: \<open>peer_split s (length w + 1) off0 w = Some ((ofs, sl2) # hsT, body)\<close>
    and fl: \<open>peer_field_lines s hsT = Some fs\<close> and fx: \<open>peer_fix_ctl s ofs 0 (peer_start_line s sl2) = Some sl1\<close>
    and hd: \<open>head = render_lines (sl1 # fs) @ crlf_octets\<close> and offd: \<open>off = length (leading_crlfs k @ Y) - length body\<close> .
  have wd: \<open>off0 = 2 * i\<close> \<open>w = leading_crlfs (k - i) @ Y\<close> using sk i by simp_all
  have ik: \<open>i = k\<close>
  proof (rule ccontr)
    assume \<open>i \<noteq> k\<close>
    then obtain j where j: \<open>k - i = Suc j\<close> using i(1) by (cases \<open>k - i\<close>) auto
    have \<open>w = crlf_octets @ (leading_crlfs j @ Y)\<close> using wd(2) j by (simp add: leading_crlfs_Suc)
    from split_after_crlf_empty[of s \<open>length w + 1\<close> off0 \<open>leading_crlfs j @ Y\<close> \<open>(ofs, sl2) # hsT\<close> body] sp this
    show False by simp
  qed
  have w: \<open>w = Y\<close> and o0: \<open>off0 = 2 * k\<close> using wd ik by simp_all
  have fuel: \<open>length (sl # hs) < length Y + 1\<close>
  proof -
    have \<open>length (sl # hs) \<le> length (render_lines (sl # hs))\<close> by (rule length_render_lines)
    then show ?thesis unfolding Y_def by simp
  qed
  have raw'': \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_octet \<notin> set l) (sl # hs)\<close> using raw unfolding lf_free_def .
  have ex: \<open>\<exists>tg. map snd tg = sl # hs \<and> peer_split s (length (render_lines (sl # hs) @ crlf_octets @ b') + 1) (2 * k) (render_lines (sl # hs) @ crlf_octets @ b') = Some (tg, b')\<close>
    using split_exact[OF raw'' fuel[unfolded Y_def], of s \<open>2 * k\<close> b'] .
  obtain tg where tg0: \<open>map snd tg = sl # hs \<and> peer_split s (length (render_lines (sl # hs) @ crlf_octets @ b') + 1) (2 * k) (render_lines (sl # hs) @ crlf_octets @ b') = Some (tg, b')\<close>
    using ex by (elim exE)
  have tg1: \<open>map snd tg = sl # hs\<close> using tg0 by (rule conjunct1)
  have tg2: \<open>peer_split s (length (render_lines (sl # hs) @ crlf_octets @ b') + 1) (2 * k) (render_lines (sl # hs) @ crlf_octets @ b') = Some (tg, b')\<close> using tg0 by (rule conjunct2)
  have sp2: \<open>peer_split s (length Y + 1) (2 * k) Y = Some (tg, b')\<close> using tg2 unfolding Y_def by simp
  from sp sp2 w o0 have tgeq: \<open>tg = (ofs, sl2) # hsT\<close> and bd: \<open>body = b'\<close> by simp_all
  from tg1 tgeq have sl2e: \<open>sl2 = sl\<close> and hsT: \<open>map snd hsT = hs\<close> by simp_all
  have offv: \<open>off = 2 * k + length (render_lines (sl # hs)) + 2\<close>
    using offd bd unfolding Y_def by (simp add: length_lead_crlf)
  \<comment> \<open>the field lines\<close>
  from fl obtain hs' where ph1: \<open>peer_headers s hsT = Some hs'\<close> and pf: \<open>peer_fix_lines s hs' = Some fs\<close>
    unfolding peer_field_lines_def by (cases \<open>peer_headers s hsT\<close>) auto
  have hdws': \<open>\<And>h hs1. map snd hsT = h # hs1 \<Longrightarrow> \<not> starts_ws h\<close> using hdws hsT by simp
  have fold: \<open>peer_fold s [] hsT = Some hs'\<close> by (rule peer_headers_fold[OF ph1 hdws'])
  have agree: \<open>list_all2 squash_equal (map snd hs') plines\<close>
    using peer_fold_agrees[OF fold, of \<open>[]\<close>] fo(1) hsT by (simp add: fold_obs_eq)
  have fsd: \<open>fs = map (\<lambda>x. map control_to_sp (snd x)) hs'\<close> by (rule peer_fix_lines_Some[OF pf])
  have pl: \<open>\<forall>l \<in> set plines. l \<noteq> [] \<and> \<not> starts_ws l \<and> (\<forall>c \<in> set l. \<not> ctl_octet c)\<close> by (rule parsed_field_lines_facts[OF fo(2)])
  have hs'facts: \<open>\<forall>x \<in> set (map snd hs'). x \<noteq> [] \<and> (\<forall>c \<in> set x. \<not> ctl_octet c)\<close>
  proof
    fix x assume x: \<open>x \<in> set (map snd hs')\<close>
    from list_all2_set1_ex[OF agree x] obtain p where p: \<open>p \<in> set plines\<close> \<open>squash_equal x p\<close> by blast
    have \<open>set x = set p\<close> using p(2) squash_sp_runs_set by metis
    moreover have \<open>x \<noteq> []\<close> using p squash_sp_runs_Nil_iff pl by metis
    ultimately show \<open>x \<noteq> [] \<and> (\<forall>c \<in> set x. \<not> ctl_octet c)\<close> using pl p(1) by auto
  qed
  have fs_id: \<open>fs = map snd hs'\<close>
    unfolding fsd
  proof (rule map_cong[OF refl])
    fix x assume x: \<open>x \<in> set hs'\<close>
    then have \<open>\<forall>c \<in> set (snd x). \<not> ctl_octet c\<close> using hs'facts by auto
    then show \<open>map control_to_sp (snd x) = snd x\<close> by (rule map_ctl_to_sp_id)
  qed
  have fs_ok: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) fs\<close>
    using hs'facts fs_id unfolding lf_free_def ctl_octet_def by (auto simp: list_all_iff)
  \<comment> \<open>the request-line\<close>
  have fx': \<open>peer_fix_ctl s ofs 0 (peer_start_line s sl) = Some sl1\<close> using fx sl2e by simp
  have sl1d: \<open>sl1 = map control_to_sp (peer_start_line s sl)\<close> by (rule peer_fix_ctl_Some[OF fx'])
  have sl1_ok: \<open>sl1 \<noteq> [] \<and> lf_free sl1\<close>
  proof -
    have \<open>peer_start_line s sl \<noteq> []\<close> by (rule peer_start_line_nonempty[OF sl0(1)])
    moreover have \<open>\<forall>c \<in> set sl1. \<not> ctl_octet c\<close> unfolding sl1d by (rule map_ctl_to_sp_no_ctl)
    ultimately show ?thesis using sl1d unfolding lf_free_def ctl_octet_def by auto
  qed
  have sla: \<open>\<forall>M' T' V'. sl1 = M' @ [sp_octet] @ T' @ [sp_octet] @ V' \<longrightarrow> M' \<in> lang method \<longrightarrow> T' \<in> lang request_target \<longrightarrow> V' \<in> lang HTTP_version \<longrightarrow> M' = M \<and> T' = T \<and> V' = V\<close>
    using start_line_agrees[OF words(1) words(2-4) fx'] by blast
  show ?thesis
    by (rule exI[of _ sl1], rule exI[of _ fs]) (use hd bd offv fs_ok sl1_ok sla agree fs_id in simp)
qed

end
