theory Peer_Squash
  imports Peer_Lexical
begin

section \<open>Runs of spaces: what an obs-fold replacement of a peer can change\<close>

text \<open>
  RFC 9112 \<section>5.2 lets a recipient replace each obs-fold with ``one or more SP'' (R9112-5.2-02). So two peers can read a folded header value with a different number of SP at the fold, and a
  request-line or header value of the same stream differs between them by runs of SP only. @{text squash_sp_runs} replaces every run of SP by one SP. Two values with the same squash are the same value
  for everything the framing looks at (the Transfer-Encoding list and the Content-Length digits). This theory proves the facts about @{text squash_sp_runs} that this needs.

  \<^item> @{text squash_sp_runs_from}: the squash with a flag (``the previous octet was an SP''), which is what makes the append lemma (@{text squash_sp_runs_from_append}) a plain equation.
  \<^item> @{text squash_sp_runs_trim}: squashing commutes with trimming the surrounding OWS (@{text trim_ows}).
  \<^item> @{text squash_sp_runs_split_commas}: squashing commutes with the split of a list value at commas, hence with @{text list_members}.
  \<^item> @{text coding_name_squash}: the coding name (up to the first SP, HTAB or semicolon) of a squashed member is the coding name of the member.
  \<^item> @{text field_line_squash_eq}: two field lines that have the same squash have the same name and the same value up to squash.
\<close>

subsection \<open>The squash function\<close>

primrec squash_sp_runs_from :: \<open>bool \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>squash_sp_runs_from b [] = []\<close>
| \<open>squash_sp_runs_from b (c # r) = (if b \<and> c = sp_octet then squash_sp_runs_from True r else c # squash_sp_runs_from (c = sp_octet) r)\<close>

definition squash_sp_runs :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>squash_sp_runs w = squash_sp_runs_from False w\<close>

lemma squash_sp_runs_from_keep: \<open>\<not> (b \<and> c = sp_octet) \<Longrightarrow> squash_sp_runs_from b (c # r) = c # squash_sp_runs_from (c = sp_octet) r\<close>
  by simp

lemma squash_sp_runs_from_drop: \<open>squash_sp_runs_from True (sp_octet # r) = squash_sp_runs_from True r\<close>
  by simp

definition ends_with_sp :: \<open>bool \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>ends_with_sp b w = (if w = [] then b else last w = sp_octet)\<close>

lemma ends_with_sp_Cons: \<open>ends_with_sp b (c # u) = ends_with_sp (c = sp_octet) u\<close>
  by (cases u) (simp_all add: ends_with_sp_def)

lemma squash_sp_runs_from_append: \<open>squash_sp_runs_from b (u @ v) = squash_sp_runs_from b u @ squash_sp_runs_from (ends_with_sp b u) v\<close>
proof (induction u arbitrary: b)
  case Nil then show ?case by (simp add: ends_with_sp_def)
next
  case (Cons c u)
  show ?case
  proof (cases \<open>b \<and> c = sp_octet\<close>)
    case True
    then have b: \<open>b\<close> and c: \<open>c = sp_octet\<close> by simp_all
    show ?thesis using Cons.IH[of True] by (simp add: b c ends_with_sp_Cons)
  next
    case False
    have ih: \<open>squash_sp_runs_from (c = sp_octet) (u @ v) = squash_sp_runs_from (c = sp_octet) u @ squash_sp_runs_from (ends_with_sp (c = sp_octet) u) v\<close> by (rule Cons.IH)
    show ?thesis unfolding append_Cons squash_sp_runs_from.simps if_not_P[OF False] ends_with_sp_Cons using ih by simp
  qed
qed

lemma squash_sp_runs_append:
  assumes \<open>\<not> ends_with_sp False u \<or> v = [] \<or> hd v \<noteq> sp_octet\<close>
  shows \<open>squash_sp_runs (u @ v) = squash_sp_runs u @ squash_sp_runs v\<close>
proof (cases \<open>ends_with_sp False u\<close>)
  case False
  then show ?thesis unfolding squash_sp_runs_def by (simp add: squash_sp_runs_from_append)
next
  case True
  with assms have \<open>v = [] \<or> hd v \<noteq> sp_octet\<close> by simp
  then have \<open>squash_sp_runs_from True v = squash_sp_runs_from False v\<close> by (cases v) simp_all
  then show ?thesis using True unfolding squash_sp_runs_def by (simp add: squash_sp_runs_from_append)
qed

lemma squash_sp_runs_from_no_sp: \<open>sp_octet \<notin> set w \<Longrightarrow> squash_sp_runs_from b w = w\<close>
  by (induction w arbitrary: b) auto

lemma squash_sp_runs_no_sp: \<open>sp_octet \<notin> set w \<Longrightarrow> squash_sp_runs w = w\<close>
  unfolding squash_sp_runs_def by (rule squash_sp_runs_from_no_sp)

lemma squash_sp_runs_from_set_sub: \<open>set (squash_sp_runs_from b w) \<subseteq> set w\<close>
  by (induction w arbitrary: b) (auto split: if_splits)

lemma squash_sp_runs_from_set_super: \<open>set w \<subseteq> set (squash_sp_runs_from b w) \<union> (if b then {sp_octet} else {})\<close>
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
    have \<open>set r \<subseteq> set (squash_sp_runs_from (c = sp_octet) r) \<union> (if c = sp_octet then {sp_octet} else {})\<close> by (rule Cons.IH)
    then show ?thesis using False by (auto split: if_splits)
  qed
qed

lemma squash_sp_runs_set: \<open>set (squash_sp_runs w) = set w\<close>
  using squash_sp_runs_from_set_sub[of False w] squash_sp_runs_from_set_super[of w False] unfolding squash_sp_runs_def by simp

lemma squash_sp_runs_Nil_iff: \<open>squash_sp_runs w = [] \<longleftrightarrow> w = []\<close>
  using squash_sp_runs_set[of w] by (cases w) (auto simp: squash_sp_runs_def)

lemma squash_sp_runs_from_SP_run: \<open>squash_sp_runs_from b (replicate (Suc j) sp_octet @ y) = squash_sp_runs_from b [sp_octet] @ squash_sp_runs_from True y\<close>
  by (induction j arbitrary: b) simp_all

lemma last_sp_squash: \<open>w \<noteq> [] \<Longrightarrow> last (squash_sp_runs w) = last w\<close>
proof (induction w rule: rev_induct)
  case Nil then show ?case by simp
next
  case (snoc x xs)
  show ?case
  proof (cases \<open>xs = []\<close>)
    case True then show ?thesis by (simp add: squash_sp_runs_def)
  next
    case False
    have ne: \<open>squash_sp_runs xs \<noteq> []\<close> using False by (simp add: squash_sp_runs_Nil_iff)
    have app: \<open>squash_sp_runs (xs @ [x]) = squash_sp_runs xs @ squash_sp_runs_from (ends_with_sp False xs) [x]\<close> unfolding squash_sp_runs_def by (rule squash_sp_runs_from_append)
    show ?thesis
    proof (cases \<open>ends_with_sp False xs \<and> x = sp_octet\<close>)
      case True
      then have \<open>squash_sp_runs (xs @ [x]) = squash_sp_runs xs\<close> using app by simp
      moreover have \<open>last (squash_sp_runs xs) = last xs\<close> using snoc.IH False by simp
      moreover have \<open>last xs = sp_octet\<close> using True False unfolding ends_with_sp_def by simp
      ultimately show ?thesis using True by simp
    next
      case False
      then have \<open>squash_sp_runs_from (ends_with_sp False xs) [x] = [x]\<close> by simp
      then show ?thesis using app by simp
    qed
  qed
qed

lemma ends_with_sp_squash: \<open>ends_with_sp False (squash_sp_runs w) = ends_with_sp False w\<close>
proof (cases \<open>w = []\<close>)
  case True then show ?thesis by (simp add: squash_sp_runs_def ends_with_sp_def)
next
  case False
  then have \<open>squash_sp_runs w \<noteq> []\<close> by (simp add: squash_sp_runs_Nil_iff)
  with False show ?thesis by (simp add: ends_with_sp_def last_sp_squash)
qed

lemma hd_sp_squash: \<open>w \<noteq> [] \<Longrightarrow> hd (squash_sp_runs w) = hd w\<close>
  by (cases w) (simp_all add: squash_sp_runs_def)

subsection \<open>Squashing commutes with trimming OWS\<close>

lemma ows_sp: \<open>ows_octet sp_octet\<close>
  by (simp add: ows_octet_def)

lemma squash_sp_runs_from_ltrim: \<open>dropWhile ows_octet (squash_sp_runs_from b w) = squash_sp_runs_from False (dropWhile ows_octet w)\<close>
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
      then show ?thesis using Cons.IH[of True] \<open>ows_octet c\<close> by (simp add: squash_sp_runs_from_drop)
    next
      case False
      have ih: \<open>dropWhile ows_octet (squash_sp_runs_from (c = sp_octet) r) = squash_sp_runs_from False (dropWhile ows_octet r)\<close> by (rule Cons.IH)
      show ?thesis by (simp only: squash_sp_runs_from_keep[OF False] dropWhile.simps(2) if_P[OF \<open>ows_octet c\<close>] ih)
    qed
  next
    case False
    then have nd: \<open>\<not> (b \<and> c = sp_octet)\<close> using ows_sp by auto
    have nd0: \<open>\<not> (False \<and> c = sp_octet)\<close> by simp
    show ?thesis by (simp only: squash_sp_runs_from_keep[OF nd] squash_sp_runs_from_keep[OF nd0] dropWhile.simps(2) if_not_P[OF False])
  qed
qed

lemma squash_sp_runs_ltrim: \<open>squash_sp_runs (ltrim_ows w) = ltrim_ows (squash_sp_runs w)\<close>
  unfolding squash_sp_runs_def ltrim_ows_def using squash_sp_runs_from_ltrim[of False w] by simp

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

lemma squash_sp_runs_rtrim: \<open>squash_sp_runs (rtrim_ows w) = rtrim_ows (squash_sp_runs w)\<close>
proof -
  obtain u t where d: \<open>w = u @ t\<close> \<open>rtrim_ows w = u\<close> \<open>\<forall>c \<in> set t. ows_octet c\<close> \<open>u = [] \<or> \<not> ows_octet (last u)\<close>
    by (rule rtrim_ows_decomp)
  have eu: \<open>\<not> ends_with_sp False u\<close>
    using d(4) ows_sp unfolding ends_with_sp_def by auto
  have s: \<open>squash_sp_runs w = squash_sp_runs u @ squash_sp_runs_from False t\<close>
    using d(1) eu unfolding squash_sp_runs_def by (simp add: squash_sp_runs_from_append)
  have t: \<open>\<forall>c \<in> set (squash_sp_runs_from False t). ows_octet c\<close> using squash_sp_runs_from_set_sub[of False t] d(3) by blast
  have u: \<open>squash_sp_runs u = [] \<or> \<not> ows_octet (last (squash_sp_runs u))\<close>
    using d(4) last_sp_squash[of u] squash_sp_runs_Nil_iff[of u] by auto
  have \<open>rtrim_ows (squash_sp_runs w) = squash_sp_runs u\<close> unfolding s by (rule rtrim_ows_append[OF t u])
  then show ?thesis using d(2) by simp
qed

lemma squash_sp_runs_trim: \<open>squash_sp_runs (trim_ows w) = trim_ows (squash_sp_runs w)\<close>
  unfolding trim_ows_def by (simp add: squash_sp_runs_ltrim squash_sp_runs_rtrim)

subsection \<open>Squashing commutes with the split of a list value at commas\<close>

text \<open>
  @{text split_commas_state} reads a list value octet by octet with the state (inside quotes, after a backslash, the reversed current member). Squashing the input and reading it gives the squashed members:
  the SP octets that squash drops are only dropped after an SP, which is a state in which the reading does the same thing (it is never ``after a backslash'', because the previous octet is the SP).
  The invariant is: the reversed current member of the squashed reading is the squash of the current member, and the flag @{text b} says whether it ends in SP.
\<close>

lemma squash_sp_runs_single: \<open>squash_sp_runs [c] = [c]\<close>
  by (simp add: squash_sp_runs_def)

lemma squash_inv_keep:
  assumes \<open>squash_sp_runs (rev cur) = rev cur2\<close> \<open>b = ends_with_sp False (rev cur)\<close> \<open>\<not> (b \<and> c = sp_octet)\<close>
  shows \<open>squash_sp_runs (rev (c # cur)) = rev (c # cur2)\<close> \<open>(c = sp_octet) = ends_with_sp False (rev (c # cur))\<close>
proof -
  have \<open>\<not> ends_with_sp False (rev cur) \<or> [c] = [] \<or> hd [c] \<noteq> sp_octet\<close> using assms(2,3) by auto
  from squash_sp_runs_append[OF this] show \<open>squash_sp_runs (rev (c # cur)) = rev (c # cur2)\<close> using assms(1) by (simp add: squash_sp_runs_single)
  show \<open>(c = sp_octet) = ends_with_sp False (rev (c # cur))\<close> by (simp add: ends_with_sp_def)
qed

lemma squash_inv_drop:
  assumes \<open>squash_sp_runs (rev cur) = rev cur2\<close> \<open>b = ends_with_sp False (rev cur)\<close> \<open>b\<close>
  shows \<open>squash_sp_runs (rev (sp_octet # cur)) = rev cur2\<close> \<open>True = ends_with_sp False (rev (sp_octet # cur))\<close>
proof -
  have \<open>squash_sp_runs (rev cur @ [sp_octet]) = squash_sp_runs (rev cur) @ squash_sp_runs_from (ends_with_sp False (rev cur)) [sp_octet]\<close>
    unfolding squash_sp_runs_def by (rule squash_sp_runs_from_append)
  then show \<open>squash_sp_runs (rev (sp_octet # cur)) = rev cur2\<close> using assms by (simp add: squash_sp_runs_from_drop)
  show \<open>True = ends_with_sp False (rev (sp_octet # cur))\<close> by (simp add: ends_with_sp_def)
qed

lemma split_commas_squash:
  assumes \<open>squash_sp_runs (rev cur) = rev cur2\<close> \<open>b = ends_with_sp False (rev cur)\<close> \<open>e \<longrightarrow> \<not> b\<close>
  shows \<open>map squash_sp_runs (split_commas_state q e cur r) = split_commas_state q e cur2 (squash_sp_runs_from b r)\<close>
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
    have ih: \<open>map squash_sp_runs (split_commas_state q False (c # cur) r) = split_commas_state q False cur2 (squash_sp_runs_from True r)\<close>
      using Cons.IH[of \<open>c # cur\<close> cur2 True False q] i c by simp
    show ?thesis using ih e b c by simp
  next
    case False
    note i = squash_inv_keep[OF p(1,2) False]
    have rhs: \<open>squash_sp_runs_from b (c # r) = c # squash_sp_runs_from (c = sp_octet) r\<close> by (rule squash_sp_runs_from_keep[OF False])
    show ?thesis
    proof (cases e)
      case True
      have ih: \<open>map squash_sp_runs (split_commas_state q False (c # cur) r) = split_commas_state q False (c # cur2) (squash_sp_runs_from (c = sp_octet) r)\<close>
        using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> False q] i by simp
      show ?thesis using True ih unfolding rhs by simp
    next
      case e: False
      show ?thesis
      proof (cases \<open>q \<and> c = CHR 0x5C\<close>)
        case True
        then have \<open>c \<noteq> sp_octet\<close> by auto
        then have ih: \<open>map squash_sp_runs (split_commas_state q True (c # cur) r) = split_commas_state q True (c # cur2) (squash_sp_runs_from (c = sp_octet) r)\<close>
          using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> True q] i by simp
        show ?thesis using True e ih unfolding rhs by simp
      next
        case nb: False
        show ?thesis
        proof (cases \<open>c = CHR 0x22\<close>)
          case True
          have ih: \<open>map squash_sp_runs (split_commas_state (\<not> q) False (c # cur) r) = split_commas_state (\<not> q) False (c # cur2) (squash_sp_runs_from (c = sp_octet) r)\<close>
            using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> False \<open>\<not> q\<close>] i by simp
          show ?thesis using True e nb ih unfolding rhs by simp
        next
          case nq: False
          show ?thesis
          proof (cases \<open>c = CHR 0x2C \<and> \<not> q\<close>)
            case True
            then have c: \<open>c = CHR 0x2C\<close> and q: \<open>\<not> q\<close> by simp_all
            have ih: \<open>map squash_sp_runs (split_commas_state q False [] r) = split_commas_state q False [] (squash_sp_runs_from False r)\<close>
              using Cons.IH[of \<open>[]\<close> \<open>[]\<close> False False q] unfolding squash_sp_runs_def by (simp add: ends_with_sp_def)
            have \<open>(c = sp_octet) = False\<close> using c by simp
            then show ?thesis using e nb nq c q ih p(1) unfolding rhs by simp
          next
            case nc: False
            have ih: \<open>map squash_sp_runs (split_commas_state q False (c # cur) r) = split_commas_state q False (c # cur2) (squash_sp_runs_from (c = sp_octet) r)\<close>
              using Cons.IH[of \<open>c # cur\<close> \<open>c # cur2\<close> \<open>c = sp_octet\<close> False q] i by simp
            show ?thesis unfolding rhs split_commas_state.simps(2)
              by (simp only: if_not_P[OF e] if_not_P[OF nb] if_not_P[OF nq] if_not_P[OF nc] ih)
          qed
        qed
      qed
    qed
  qed
qed

lemma list_members_squash: \<open>map squash_sp_runs (list_members v) = list_members (squash_sp_runs v)\<close>
proof -
  have s: \<open>map squash_sp_runs (split_commas_state False False [] v) = split_commas_state False False [] (squash_sp_runs v)\<close>
    using split_commas_squash[of \<open>[]\<close> \<open>[]\<close> False False False v] unfolding squash_sp_runs_def by (simp add: ends_with_sp_def)
  have t: \<open>map squash_sp_runs (map trim_ows xs) = map trim_ows (map squash_sp_runs xs)\<close> for xs :: \<open>octet list list\<close>
    by (induction xs) (simp_all add: squash_sp_runs_trim)
  have f: \<open>map squash_sp_runs (filter (\<lambda>m. m \<noteq> []) xs) = filter (\<lambda>m. m \<noteq> []) (map squash_sp_runs xs)\<close> for xs :: \<open>octet list list\<close>
    by (induction xs) (simp_all add: squash_sp_runs_Nil_iff)
  show ?thesis
    unfolding list_members_def f t s[symmetric] by simp
qed

end
