theory Peer_Head
  imports Peer_ES_Shape
begin

section \<open>The peer's reading of the head of a profile-complete message\<close>

text \<open>
  Part 1 of the proof of the anti-smuggling statements. Here we show, for a message that the profile accepts and for \<^emph>\<open>every\<close> script of a peer, what the peer's head reading
  @{const peer_head} can be: if it does not reject, then it cuts the head at exactly the place where Elasticsearch does, and the repaired head is the head of Elasticsearch up to runs of SP
  in the field values.

  \<^enum> Structural lemmas about the line cutting of the peer (cut at CRLF, the bare LF choice never fires on a head without bare LF), and a monotonicity lemma: if a peer has read the
    head of @{text p}, it reads the same head, with the longer body, of every extension of @{text p}.
  \<^enum> The repairs of the peer never change the boundary of a profile-accepted message: skipping leading empty lines, the obs-fold, bare CR / LF / NUL, the start-line.
\<close>

subsection \<open>Control octets replaced by SP\<close>

definition control_to_sp :: \<open>octet \<Rightarrow> octet\<close> where
  \<open>control_to_sp c = (if ctl_octet c then sp_octet else c)\<close>

lemma crlf_ne: \<open>cr_octet \<noteq> lf_octet\<close>
  by eval

lemma sp_not_ctl: \<open>\<not> ctl_octet sp_octet\<close>
  unfolding ctl_octet_def by eval

lemma peer_fix_ctl_Some: \<open>peer_fix_ctl s off i w = Some w' \<Longrightarrow> w' = map control_to_sp w\<close>
proof (induction w arbitrary: i w')
  case Nil then show ?case by simp
next
  case (Cons c r)
  show ?case
  proof (cases \<open>ctl_octet c\<close>)
    case True
    then have cond: \<open>c = cr_octet \<or> c = lf_octet \<or> c = nul_octet\<close> unfolding ctl_octet_def .
    from Cons.prems cond have h: \<open>(if ctl_sp s c off i then map_option (Cons sp_octet) (peer_fix_ctl s off (Suc i) r) else None) = Some w'\<close> by simp
    then obtain w1 where w1: \<open>peer_fix_ctl s off (Suc i) r = Some w1\<close> \<open>w' = sp_octet # w1\<close>
      by (cases \<open>ctl_sp s c off i\<close>) auto
    from Cons.IH[OF w1(1)] w1(2) True show ?thesis by (simp add: control_to_sp_def)
  next
    case False
    then have cond: \<open>\<not> (c = cr_octet \<or> c = lf_octet \<or> c = nul_octet)\<close> unfolding ctl_octet_def by simp
    from Cons.prems cond have h: \<open>map_option (Cons c) (peer_fix_ctl s off (Suc i) r) = Some w'\<close> by simp
    then obtain w1 where w1: \<open>peer_fix_ctl s off (Suc i) r = Some w1\<close> \<open>w' = c # w1\<close> by (cases \<open>peer_fix_ctl s off (Suc i) r\<close>) auto
    from Cons.IH[OF w1(1)] w1(2) False show ?thesis by (simp add: control_to_sp_def)
  qed
qed

lemma map_ctl_to_sp_id: \<open>\<forall>c \<in> set w. \<not> ctl_octet c \<Longrightarrow> map control_to_sp w = w\<close>
  by (rule map_idI) (simp add: control_to_sp_def)

lemma map_ctl_to_sp_no_ctl: \<open>\<forall>c \<in> set (map control_to_sp w). \<not> ctl_octet c\<close>
  using sp_not_ctl by (auto simp: control_to_sp_def)

lemma peer_fix_lines_Some:
  \<open>peer_fix_lines s xs = Some fs \<Longrightarrow> fs = map (\<lambda>x. map control_to_sp (snd x)) xs\<close>
proof (induction xs arbitrary: fs)
  case Nil then show ?case by (simp add: peer_fix_lines_def)
next
  case (Cons x xs)
  obtain o1 l where x: \<open>x = (o1, l)\<close> by (cases x)
  from Cons.prems x obtain y ys where y: \<open>peer_fix_ctl s o1 0 l = Some y\<close> \<open>peer_fix_lines s xs = Some ys\<close> \<open>fs = y # ys\<close>
    unfolding peer_fix_lines_def by (cases \<open>peer_fix_ctl s o1 0 l\<close>; cases \<open>those (map (\<lambda>(ofs, l). peer_fix_ctl s ofs 0 l) xs)\<close>) auto
  from peer_fix_ctl_Some[OF y(1)] Cons.IH[OF y(2)] y(3) x
  show ?case by simp
qed

subsection \<open>Cutting lines: the peer cuts at CRLF\<close>

text \<open>
  On octets without LF followed by CRLF the peer's line cutting returns the octets: whatever the script says about a bare LF.
\<close>

lemma take_line_exact:
  \<open>lf_octet \<notin> set l \<Longrightarrow> peer_take_line lf off acc (l @ cr_octet # lf_octet # r) = Some (rev acc @ l, r)\<close>
proof (induction l arbitrary: acc off)
  case Nil then show ?case using crlf_ne by simp
next
  case (Cons c l)
  then have \<open>c \<noteq> lf_octet\<close> by auto
  with Cons show ?case by simp
qed

lemma take_line_extend:
  \<open>peer_take_line lf off acc w = Some (l, r) \<Longrightarrow> peer_take_line lf off acc (w @ e) = Some (l, r @ e) \<and> length r < length w\<close>
proof (induction w arbitrary: acc off l r)
  case Nil then show ?case by simp
next
  case (Cons c w)
  show ?case
  proof (cases \<open>c = lf_octet \<and> (acc \<noteq> [] \<and> hd acc = cr_octet \<or> lf off)\<close>)
    case True then show ?thesis using Cons.prems by (auto split: if_splits)
  next
    case False
    then have step: \<open>peer_take_line lf off acc (c # w) = peer_take_line lf (Suc off) (c # acc) w\<close>
      and step2: \<open>peer_take_line lf off acc ((c # w) @ e) = peer_take_line lf (Suc off) (c # acc) (w @ e)\<close> by auto
    from Cons.prems step have \<open>peer_take_line lf (Suc off) (c # acc) w = Some (l, r)\<close> by simp
    from Cons.IH[OF this] step2 show ?thesis by simp
  qed
qed

subsection \<open>Splitting the head into lines\<close>

lemma render_lines_Cons: \<open>render_lines (l # ls) = l @ crlf_octets @ render_lines ls\<close>
  by (simp add: render_lines_def)

lemma render_lines_Nil: \<open>render_lines [] = []\<close>
  by (simp add: render_lines_def)

lemma length_render_lines: \<open>length ls \<le> length (render_lines ls)\<close>
  by (induction ls) (simp_all add: render_lines_Cons)

text \<open>
  Exactly the lines: the lines are non-empty and without LF, the empty line follows; the peer cuts them all (for any script), given enough fuel.
\<close>

lemma split_exact:
  assumes \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_octet \<notin> set l) ls\<close> \<open>length ls < F\<close>
  shows \<open>\<exists>tg. map snd tg = ls \<and> peer_split s F off (render_lines ls @ crlf_octets @ b) = Some (tg, b)\<close>
  using assms
proof (induction ls arbitrary: F off)
  case Nil
  then obtain n where F: \<open>F = Suc n\<close> by (cases F) auto
  have \<open>peer_take_line (lf_term s) off [] (crlf_octets @ b) = Some ([], b)\<close>
    using take_line_exact[of \<open>[]\<close> \<open>lf_term s\<close> off \<open>[]\<close> b] by simp
  then show ?case using F by (simp add: render_lines_Nil)
next
  case (Cons l ls)
  then obtain n where F: \<open>F = Suc n\<close> by (cases F) auto
  from Cons.prems have l: \<open>l \<noteq> []\<close> \<open>lf_octet \<notin> set l\<close> and ls: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_octet \<notin> set l) ls\<close> by simp_all
  have n: \<open>length ls < n\<close> using Cons.prems(2) F by simp
  obtain tg where tg: \<open>map snd tg = ls\<close> \<open>peer_split s n (off + (length (render_lines (l # ls) @ crlf_octets @ b) - length (render_lines ls @ crlf_octets @ b))) (render_lines ls @ crlf_octets @ b) = Some (tg, b)\<close>
    using Cons.IH[OF ls n, of \<open>off + (length (render_lines (l # ls) @ crlf_octets @ b) - length (render_lines ls @ crlf_octets @ b))\<close>] by blast
  have tl: \<open>peer_take_line (lf_term s) off [] (render_lines (l # ls) @ crlf_octets @ b) = Some (l, render_lines ls @ crlf_octets @ b)\<close>
    using take_line_exact[OF l(2), of \<open>lf_term s\<close> off \<open>[]\<close> \<open>render_lines ls @ crlf_octets @ b\<close>] by (simp add: render_lines_Cons)
  show ?case
    by (rule exI[of _ \<open>(off, l) # tg\<close>]) (use tg l tl F in \<open>simp add: render_lines_Cons\<close>)
qed

lemma split_more_fuel: \<open>peer_split s n off w = Some x \<Longrightarrow> peer_split s (n + k) off w = Some x\<close>
proof (induction n arbitrary: off w x)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases \<open>peer_take_line (lf_term s) off [] w\<close>)
    case None then show ?thesis using Suc.prems by simp
  next
    case (Some lr)
    obtain l r where lr: \<open>lr = (l, r)\<close> by (cases lr)
    show ?thesis
    proof (cases \<open>l = []\<close>)
      case True then show ?thesis using Suc.prems Some lr by simp
    next
      case False
      show ?thesis
      proof (cases \<open>peer_split s n (off + (length w - length r)) r\<close>)
        case None then show ?thesis using Suc.prems Some lr False by simp
      next
        case (Some y)
        obtain ls b where y: \<open>y = (ls, b)\<close> by (cases y)
        from Suc.prems \<open>peer_take_line (lf_term s) off [] w = Some lr\<close> lr False Some y
        have x: \<open>x = ((off, l) # ls, b)\<close> by simp
        from Suc.IH[of \<open>off + (length w - length r)\<close> r y] Some y
        have \<open>peer_split s (n + k) (off + (length w - length r)) r = Some (ls, b)\<close> by simp
        then show ?thesis using \<open>peer_take_line (lf_term s) off [] w = Some lr\<close> lr False x by simp
      qed
    qed
  qed
qed

lemma split_extend:
  \<open>peer_split s n off w = Some (ls, b) \<Longrightarrow> peer_split s n off (w @ e) = Some (ls, b @ e) \<and> length b \<le> length w\<close>
proof (induction n arbitrary: off w ls b)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases \<open>peer_take_line (lf_term s) off [] w\<close>)
    case None then show ?thesis using Suc.prems by simp
  next
    case (Some lr)
    obtain l r where lr: \<open>lr = (l, r)\<close> by (cases lr)
    from take_line_extend[of \<open>lf_term s\<close> off \<open>[]\<close> w l r e] Some lr
    have tl: \<open>peer_take_line (lf_term s) off [] (w @ e) = Some (l, r @ e)\<close> and lt: \<open>length r < length w\<close> by simp_all
    have off: \<open>length (w @ e) - length (r @ e) = length w - length r\<close> using lt by simp
    show ?thesis
    proof (cases \<open>l = []\<close>)
      case True
      with Suc.prems Some lr have \<open>ls = []\<close> \<open>b = r\<close> by simp_all
      then show ?thesis using True tl lt by simp
    next
      case False
      show ?thesis
      proof (cases \<open>peer_split s n (off + (length w - length r)) r\<close>)
        case None then show ?thesis using Suc.prems Some lr False by simp
      next
        case (Some y)
        obtain ls1 b1 where y: \<open>y = (ls1, b1)\<close> by (cases y)
        from Suc.prems \<open>peer_take_line (lf_term s) off [] w = Some lr\<close> lr False Some y
        have x: \<open>ls = (off, l) # ls1\<close> \<open>b = b1\<close> by simp_all
        from Suc.IH[of \<open>off + (length w - length r)\<close> r ls1 b1] Some y
        have ih: \<open>peer_split s n (off + (length w - length r)) (r @ e) = Some (ls1, b1 @ e)\<close> \<open>length b1 \<le> length r\<close> by simp_all
        show ?thesis using tl False off ih lt x by simp
      qed
    qed
  qed
qed

lemma split_single: \<open>peer_split s F off [c] = Some (ls, b) \<Longrightarrow> ls = []\<close>
proof (cases F)
  case 0 then show \<open>peer_split s F off [c] = Some (ls, b) \<Longrightarrow> ls = []\<close> by simp
next
  case (Suc n)
  assume h: \<open>peer_split s F off [c] = Some (ls, b)\<close>
  show \<open>ls = []\<close>
  proof (cases \<open>c = lf_octet\<close>)
    case True
    show ?thesis
    proof (cases \<open>lf_term s off\<close>)
      case True' : True
      then show ?thesis using h Suc True by simp
    next
      case False' : False
      then show ?thesis using h Suc True by simp
    qed
  next
    case False then show ?thesis using h Suc by simp
  qed
qed

lemma split_Nil: \<open>peer_split s F off [] \<noteq> Some (ls, b)\<close>
  by (cases F) simp_all

lemma split_after_crlf_empty: \<open>peer_split s F off (crlf_octets @ r) = Some (ls, b) \<Longrightarrow> ls = []\<close>
proof (cases F)
  case 0 then show \<open>peer_split s F off (crlf_octets @ r) = Some (ls, b) \<Longrightarrow> ls = []\<close> by simp
next
  case (Suc n)
  assume h: \<open>peer_split s F off (crlf_octets @ r) = Some (ls, b)\<close>
  have \<open>peer_take_line (lf_term s) off [] (crlf_octets @ r) = Some ([], r)\<close>
    using take_line_exact[of \<open>[]\<close> \<open>lf_term s\<close> off \<open>[]\<close> r] by simp
  then show \<open>ls = []\<close> using h Suc by simp
qed

end
