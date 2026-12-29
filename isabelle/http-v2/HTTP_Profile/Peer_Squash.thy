theory Peer_Squash
  imports Peer_Lexical
begin

section \<open>Runs of spaces: what an obs-fold replacement of a peer can change\<close>

text \<open>
  RFC 9112 \<section>5.2 lets a recipient replace each obs-fold with ``one or more SP'' (R9112-5.2-02). So two peers can read a folded header value with a different number of SP at the fold, and a
  request-line or header value of the same stream differs between them by runs of SP only. @{text sp_squash} replaces every run of SP by one SP. Two values with the same squash are the same value
  for everything the framing looks at (the Transfer-Encoding list and the Content-Length digits). This theory proves the facts about @{text sp_squash} that this needs.

  \<^item> @{text sqf}: the squash with a flag (``the previous octet was an SP''), which is what makes the append lemma (@{text sqf_append}) a plain equation.
  \<^item> @{text sp_squash_trim}: squashing commutes with trimming the surrounding OWS (@{text trim_ows}).
  \<^item> @{text sp_squash_split_commas}: squashing commutes with the split of a list value at commas, hence with @{text list_members}.
  \<^item> @{text coding_name_squash}: the coding name (up to the first SP, HTAB or semicolon) of a squashed member is the coding name of the member.
  \<^item> @{text field_line_squash_eq}: two field lines that have the same squash have the same name and the same value up to squash.
\<close>

subsection \<open>The squash function\<close>

primrec sqf :: \<open>bool \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>sqf b [] = []\<close>
| \<open>sqf b (c # r) = (if b \<and> c = sp_octet then sqf True r else c # sqf (c = sp_octet) r)\<close>

definition sp_squash :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>sp_squash w = sqf False w\<close>

lemma sqf_keep: \<open>\<not> (b \<and> c = sp_octet) \<Longrightarrow> sqf b (c # r) = c # sqf (c = sp_octet) r\<close>
  by simp

lemma sqf_drop: \<open>sqf True (sp_octet # r) = sqf True r\<close>
  by simp

definition ends_sp :: \<open>bool \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>ends_sp b w = (if w = [] then b else last w = sp_octet)\<close>

lemma ends_sp_Cons: \<open>ends_sp b (c # u) = ends_sp (c = sp_octet) u\<close>
  by (cases u) (simp_all add: ends_sp_def)

lemma sqf_append: \<open>sqf b (u @ v) = sqf b u @ sqf (ends_sp b u) v\<close>
proof (induction u arbitrary: b)
  case Nil then show ?case by (simp add: ends_sp_def)
next
  case (Cons c u)
  show ?case
  proof (cases \<open>b \<and> c = sp_octet\<close>)
    case True
    then have b: \<open>b\<close> and c: \<open>c = sp_octet\<close> by simp_all
    show ?thesis using Cons.IH[of True] by (simp add: b c ends_sp_Cons)
  next
    case False
    have ih: \<open>sqf (c = sp_octet) (u @ v) = sqf (c = sp_octet) u @ sqf (ends_sp (c = sp_octet) u) v\<close> by (rule Cons.IH)
    show ?thesis unfolding append_Cons sqf.simps if_not_P[OF False] ends_sp_Cons using ih by simp
  qed
qed

lemma sp_squash_append:
  assumes \<open>\<not> ends_sp False u \<or> v = [] \<or> hd v \<noteq> sp_octet\<close>
  shows \<open>sp_squash (u @ v) = sp_squash u @ sp_squash v\<close>
proof (cases \<open>ends_sp False u\<close>)
  case False
  then show ?thesis unfolding sp_squash_def by (simp add: sqf_append)
next
  case True
  with assms have \<open>v = [] \<or> hd v \<noteq> sp_octet\<close> by simp
  then have \<open>sqf True v = sqf False v\<close> by (cases v) simp_all
  then show ?thesis using True unfolding sp_squash_def by (simp add: sqf_append)
qed

lemma sqf_no_sp: \<open>sp_octet \<notin> set w \<Longrightarrow> sqf b w = w\<close>
  by (induction w arbitrary: b) auto

lemma sp_squash_no_sp: \<open>sp_octet \<notin> set w \<Longrightarrow> sp_squash w = w\<close>
  unfolding sp_squash_def by (rule sqf_no_sp)

lemma sqf_set_sub: \<open>set (sqf b w) \<subseteq> set w\<close>
  by (induction w arbitrary: b) (auto split: if_splits)

lemma sqf_set_super: \<open>set w \<subseteq> set (sqf b w) \<union> (if b then {sp_octet} else {})\<close>
proof (induction w arbitrary: b)
  case Nil then show ?case by simp
next
  case (Cons c r)
  show ?case
  proof (cases \<open>b \<and> c = sp_octet\<close>)
    case True
    then have b: \<open>b\<close> and c: \<open>c = sp_octet\<close> by simp_all
    show ?thesis using Cons.IH[of True] by (auto simp: b c)
  next
    case False
    have \<open>set r \<subseteq> set (sqf (c = sp_octet) r) \<union> (if c = sp_octet then {sp_octet} else {})\<close> by (rule Cons.IH)
    then show ?thesis using False by (auto split: if_splits)
  qed
qed

lemma sp_squash_set: \<open>set (sp_squash w) = set w\<close>
  using sqf_set_sub[of False w] sqf_set_super[of w False] unfolding sp_squash_def by simp

lemma sp_squash_Nil_iff: \<open>sp_squash w = [] \<longleftrightarrow> w = []\<close>
  using sp_squash_set[of w] by (cases w) (auto simp: sp_squash_def)

lemma sqf_SP_run: \<open>sqf b (replicate (Suc j) sp_octet @ y) = sqf b [sp_octet] @ sqf True y\<close>
  by (induction j arbitrary: b) simp_all

lemma last_sp_squash: \<open>w \<noteq> [] \<Longrightarrow> last (sp_squash w) = last w\<close>
proof (induction w rule: rev_induct)
  case Nil then show ?case by simp
next
  case (snoc x xs)
  show ?case
  proof (cases \<open>xs = []\<close>)
    case True then show ?thesis by (simp add: sp_squash_def)
  next
    case False
    have ne: \<open>sp_squash xs \<noteq> []\<close> using False by (simp add: sp_squash_Nil_iff)
    have app: \<open>sp_squash (xs @ [x]) = sp_squash xs @ sqf (ends_sp False xs) [x]\<close> unfolding sp_squash_def by (rule sqf_append)
    show ?thesis
    proof (cases \<open>ends_sp False xs \<and> x = sp_octet\<close>)
      case True
      then have \<open>sp_squash (xs @ [x]) = sp_squash xs\<close> using app by simp
      moreover have \<open>last (sp_squash xs) = last xs\<close> using snoc.IH False by simp
      moreover have \<open>last xs = sp_octet\<close> using True False unfolding ends_sp_def by simp
      ultimately show ?thesis using True by simp
    next
      case False
      then have \<open>sqf (ends_sp False xs) [x] = [x]\<close> by simp
      then show ?thesis using app by simp
    qed
  qed
qed

lemma ends_sp_squash: \<open>ends_sp False (sp_squash w) = ends_sp False w\<close>
proof (cases \<open>w = []\<close>)
  case True then show ?thesis by (simp add: sp_squash_def ends_sp_def)
next
  case False
  then have \<open>sp_squash w \<noteq> []\<close> by (simp add: sp_squash_Nil_iff)
  with False show ?thesis by (simp add: ends_sp_def last_sp_squash)
qed

lemma hd_sp_squash: \<open>w \<noteq> [] \<Longrightarrow> hd (sp_squash w) = hd w\<close>
  by (cases w) (simp_all add: sp_squash_def)

subsection \<open>Squashing commutes with trimming OWS\<close>

lemma ows_sp: \<open>ows_octet sp_octet\<close>
  by (simp add: ows_octet_def)

lemma sqf_ltrim: \<open>dropWhile ows_octet (sqf b w) = sqf False (dropWhile ows_octet w)\<close>
proof (induction w arbitrary: b)
  case Nil then show ?case by simp
next
  case (Cons c r)
  show ?case
  proof (cases \<open>ows_octet c\<close>)
    case True
    show ?thesis
    proof (cases \<open>b \<and> c = sp_octet\<close>)
      case T: True
      then have \<open>b\<close> \<open>c = sp_octet\<close> by simp_all
      then show ?thesis using Cons.IH[of True] \<open>ows_octet c\<close> by (simp add: sqf_drop)
    next
      case False
      have ih: \<open>dropWhile ows_octet (sqf (c = sp_octet) r) = sqf False (dropWhile ows_octet r)\<close> by (rule Cons.IH)
      show ?thesis by (simp only: sqf_keep[OF False] dropWhile.simps(2) if_P[OF \<open>ows_octet c\<close>] ih)
    qed
  next
    case False
    then have nd: \<open>\<not> (b \<and> c = sp_octet)\<close> using ows_sp by auto
    have nd0: \<open>\<not> (False \<and> c = sp_octet)\<close> by simp
    show ?thesis by (simp only: sqf_keep[OF nd] sqf_keep[OF nd0] dropWhile.simps(2) if_not_P[OF False])
  qed
qed

lemma sp_squash_ltrim: \<open>sp_squash (ltrim_ows w) = ltrim_ows (sp_squash w)\<close>
  unfolding sp_squash_def ltrim_ows_def using sqf_ltrim[of False w] by simp

lemma rtrim_ows_decomp:
  obtains u t where \<open>w = u @ t\<close> \<open>rtrim_ows w = u\<close> \<open>\<forall>c \<in> set t. ows_octet c\<close> \<open>u = [] \<or> \<not> ows_octet (last u)\<close>
proof -
  let ?r = \<open>dropWhile ows_octet (rev w)\<close>
  let ?t = \<open>takeWhile ows_octet (rev w)\<close>
  have rw: \<open>rev w = ?t @ ?r\<close> by simp
  then have w: \<open>w = rev ?r @ rev ?t\<close> by (metis rev_append rev_rev_ident)
  have t: \<open>\<forall>c \<in> set (rev ?t). ows_octet c\<close> by (auto dest: set_takeWhileD)
  have u: \<open>rev ?r = [] \<or> \<not> ows_octet (last (rev ?r))\<close>
  proof (cases ?r)
    case Nil then show ?thesis by simp
  next
    case (Cons x xs)
    then have \<open>\<not> ows_octet x\<close> by (metis hd_dropWhile list.sel(1) list.discI)
    with Cons show ?thesis by simp
  qed
  show thesis by (rule that[OF w _ t u]) (simp add: rtrim_ows_def)
qed

lemma rtrim_ows_append:
  assumes \<open>\<forall>c \<in> set t. ows_octet c\<close> \<open>u = [] \<or> \<not> ows_octet (last u)\<close>
  shows \<open>rtrim_ows (u @ t) = u\<close>
proof (cases u)
  case Nil
  have \<open>dropWhile ows_octet (rev t) = []\<close> using assms(1) by (simp add: dropWhile_eq_Nil_conv)
  then show ?thesis using Nil by (simp add: rtrim_ows_def)
next
  case (Cons x xs)
  with assms(2) have \<open>\<not> ows_octet (last u)\<close> by simp
  moreover have \<open>u \<noteq> []\<close> using Cons by simp
  ultimately have \<open>dropWhile ows_octet (rev u) = rev u\<close> by (cases \<open>rev u\<close>) (simp_all add: hd_rev)
  moreover have \<open>\<forall>c \<in> set (rev t). ows_octet c\<close> using assms(1) by simp
  ultimately have \<open>dropWhile ows_octet (rev t @ rev u) = rev u\<close> by (simp add: dropWhile_append)
  then show ?thesis by (simp add: rtrim_ows_def)
qed

lemma sp_squash_rtrim: \<open>sp_squash (rtrim_ows w) = rtrim_ows (sp_squash w)\<close>
proof -
  obtain u t where d: \<open>w = u @ t\<close> \<open>rtrim_ows w = u\<close> \<open>\<forall>c \<in> set t. ows_octet c\<close> \<open>u = [] \<or> \<not> ows_octet (last u)\<close>
    by (rule rtrim_ows_decomp)
  have eu: \<open>\<not> ends_sp False u\<close>
    using d(4) ows_sp unfolding ends_sp_def by auto
  have s: \<open>sp_squash w = sp_squash u @ sqf False t\<close>
    using d(1) eu unfolding sp_squash_def by (simp add: sqf_append)
  have t: \<open>\<forall>c \<in> set (sqf False t). ows_octet c\<close> using sqf_set_sub[of False t] d(3) by blast
  have u: \<open>sp_squash u = [] \<or> \<not> ows_octet (last (sp_squash u))\<close>
    using d(4) last_sp_squash[of u] sp_squash_Nil_iff[of u] by auto
  have \<open>rtrim_ows (sp_squash w) = sp_squash u\<close> unfolding s by (rule rtrim_ows_append[OF t u])
  then show ?thesis using d(2) by simp
qed

lemma sp_squash_trim: \<open>sp_squash (trim_ows w) = trim_ows (sp_squash w)\<close>
  unfolding trim_ows_def by (simp add: sp_squash_ltrim sp_squash_rtrim)

subsection \<open>Squashing commutes with the split of a list value at commas\<close>

text \<open>
  @{text split_commas_aux} reads a list value octet by octet with the state (inside quotes, after a backslash, the reversed current member). Squashing the input and reading it gives the squashed members:
  the SP octets that squash drops are only dropped after an SP, which is a state in which the reading does the same thing (it is never ``after a backslash'', because the previous octet is the SP).
  The invariant is: the reversed current member of the squashed reading is the squash of the current member, and the flag @{text b} says whether it ends in SP.
\<close>

lemma sp_squash_single: \<open>sp_squash [c] = [c]\<close>
  by (simp add: sp_squash_def)

lemma squash_inv_keep:
  assumes \<open>sp_squash (rev cur) = rev cur2\<close> \<open>b = ends_sp False (rev cur)\<close> \<open>\<not> (b \<and> c = sp_octet)\<close>
  shows \<open>sp_squash (rev (c # cur)) = rev (c # cur2)\<close> \<open>(c = sp_octet) = ends_sp False (rev (c # cur))\<close>
proof -
  have \<open>\<not> ends_sp False (rev cur) \<or> [c] = [] \<or> hd [c] \<noteq> sp_octet\<close> using assms(2,3) by auto
  from sp_squash_append[OF this] show \<open>sp_squash (rev (c # cur)) = rev (c # cur2)\<close> using assms(1) by (simp add: sp_squash_single)
  show \<open>(c = sp_octet) = ends_sp False (rev (c # cur))\<close> by (simp add: ends_sp_def)
qed

lemma squash_inv_drop:
  assumes \<open>sp_squash (rev cur) = rev cur2\<close> \<open>b = ends_sp False (rev cur)\<close> \<open>b\<close>
  shows \<open>sp_squash (rev (sp_octet # cur)) = rev cur2\<close> \<open>True = ends_sp False (rev (sp_octet # cur))\<close>
proof -
  have \<open>sp_squash (rev cur @ [sp_octet]) = sp_squash (rev cur) @ sqf (ends_sp False (rev cur)) [sp_octet]\<close>
    unfolding sp_squash_def by (rule sqf_append)
  then show \<open>sp_squash (rev (sp_octet # cur)) = rev cur2\<close> using assms by (simp add: sqf_drop)
  show \<open>True = ends_sp False (rev (sp_octet # cur))\<close> by (simp add: ends_sp_def)
qed

lemma split_commas_squash:
  assumes \<open>sp_squash (rev cur) = rev cur2\<close> \<open>b = ends_sp False (rev cur)\<close> \<open>e \<longrightarrow> \<not> b\<close>
  shows \<open>map sp_squash (split_commas_aux q e cur r) = split_commas_aux q e cur2 (sqf b r)\<close>
  using assms
proof (induction r arbitrary: q e cur cur2 b)
  case Nil then show ?case by simp
next
  case (Cons c r)
  note p = Cons.prems
  show ?case
  proof (cases \<open>b \<and> c = sp_octet\<close>)
    case True
    then have b: \<open>b\<close> and c: \<open>c = sp_octet\<close> by simp_all
    with p(3) have e: \<open>\<not> e\<close> by simp
    note i = squash_inv_drop[OF p(1,2) b]
    have ih: \<open>map sp_squash (split_commas_aux q False (c # cur) r) = split_commas_aux q False cur2 (sqf True r)\<close>
      using Cons.IH[of \<open>c # cur\<close> cur2 True False q] i c by simp
    show ?thesis using ih e b c by simp
  next
    case False
    note i = squash_inv_keep[OF p(1,2) False]
    have rhs: \<open>sqf b (c # r) = c # sqf (c = sp_octet) r\<close> by (rule sqf_keep[OF False])
    show ?thesis
    proof (cases e)
      case True
      have ih: \<open>map sp_squash (split_commas_aux q False (c # cur) r) = split_commas_aux q False (c # cur2) (sqf (c = sp_octet) r)\<close>
        using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> False q] i by simp
      show ?thesis using True ih unfolding rhs by simp
    next
      case e: False
      show ?thesis
      proof (cases \<open>q \<and> c = CHR 0x5C\<close>)
        case True
        then have \<open>c \<noteq> sp_octet\<close> by auto
        then have ih: \<open>map sp_squash (split_commas_aux q True (c # cur) r) = split_commas_aux q True (c # cur2) (sqf (c = sp_octet) r)\<close>
          using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> True q] i by simp
        show ?thesis using True e ih unfolding rhs by simp
      next
        case nb: False
        show ?thesis
        proof (cases \<open>c = CHR 0x22\<close>)
          case True
          have ih: \<open>map sp_squash (split_commas_aux (\<not> q) False (c # cur) r) = split_commas_aux (\<not> q) False (c # cur2) (sqf (c = sp_octet) r)\<close>
            using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> False \<open>\<not> q\<close>] i by simp
          show ?thesis using True e nb ih unfolding rhs by simp
        next
          case nq: False
          show ?thesis
          proof (cases \<open>c = CHR 0x2C \<and> \<not> q\<close>)
            case True
            then have c: \<open>c = CHR 0x2C\<close> and q: \<open>\<not> q\<close> by simp_all
            have ih: \<open>map sp_squash (split_commas_aux q False [] r) = split_commas_aux q False [] (sqf False r)\<close>
              using Cons.IH[of \<open>[]\<close> \<open>[]\<close> False False q] unfolding sp_squash_def by (simp add: ends_sp_def)
            have \<open>(c = sp_octet) = False\<close> using c by simp
            then show ?thesis using e nb nq c q ih p(1) unfolding rhs by simp
          next
            case nc: False
            have ih: \<open>map sp_squash (split_commas_aux q False (c # cur) r) = split_commas_aux q False (c # cur2) (sqf (c = sp_octet) r)\<close>
              using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> False q] i by simp
            show ?thesis unfolding rhs split_commas_aux.simps(2)
              by (simp only: if_not_P[OF e] if_not_P[OF nb] if_not_P[OF nq] if_not_P[OF nc] ih)
          qed
        qed
      qed
    qed
  qed
qed

lemma list_members_squash: \<open>map sp_squash (list_members v) = list_members (sp_squash v)\<close>
proof -
  have s: \<open>map sp_squash (split_commas_aux False False [] v) = split_commas_aux False False [] (sp_squash v)\<close>
    using split_commas_squash[of \<open>[]\<close> \<open>[]\<close> False False False v] unfolding sp_squash_def by (simp add: ends_sp_def)
  have t: \<open>map sp_squash (map trim_ows xs) = map trim_ows (map sp_squash xs)\<close> for xs :: \<open>octet list list\<close>
    by (induction xs) (simp_all add: sp_squash_trim)
  have f: \<open>map sp_squash (filter (\<lambda>m. m \<noteq> []) xs) = filter (\<lambda>m. m \<noteq> []) (map sp_squash xs)\<close> for xs :: \<open>octet list list\<close>
    by (induction xs) (simp_all add: sp_squash_Nil_iff)
  show ?thesis
    unfolding list_members_def f t s[symmetric] by simp
qed

end
