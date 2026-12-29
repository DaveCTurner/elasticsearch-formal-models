theory Peer_Fields
  imports Peer_Start
begin

section \<open>The field lines: no repair of a peer changes a field name or the value up to runs of SP\<close>

text \<open>
  The profile folds an obs-fold line into the line before it with one SP (@{const fold_obs}). A peer may fold with any number of SP (R9112-5.2-02 says: ``replace each received obs-fold
  with one or more SP octets''). Both are equal up to runs of SP, which is the relation @{text \<open>squash_sp_runs a = squash_sp_runs b\<close>}. This theory shows:

  \<^enum> (@{text peer_fold_agrees}) the peer's fold of the field lines, if it does not reject, has the same lines as the profile's, up to runs of SP;
  \<^enum> (@{text field_line_squash}) two parsed field lines that are equal up to runs of SP have the same name and values that are equal up to runs of SP.
\<close>

abbreviation squash_equal :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>squash_equal a b \<equiv> squash_sp_runs a = squash_sp_runs b\<close>

lemma squash_join:
  assumes \<open>squash_equal A A'\<close>
  shows \<open>squash_sp_runs (A @ replicate (Suc m) sp_octet @ B) = squash_sp_runs (A' @ [sp_octet] @ B)\<close>
proof -
  have e: \<open>ends_with_sp False A = ends_with_sp False A'\<close> using assms ends_with_sp_squash[of A] ends_with_sp_squash[of A'] by simp
  have s: \<open>squash_sp_runs_from False A = squash_sp_runs_from False A'\<close> using assms unfolding squash_sp_runs_def .
  have rr: \<open>[sp_octet] @ B = replicate (Suc 0) sp_octet @ B\<close> by simp
  have l1: \<open>squash_sp_runs_from False (A @ replicate (Suc m) sp_octet @ B) = squash_sp_runs_from False A @ (squash_sp_runs_from (ends_with_sp False A) [sp_octet] @ squash_sp_runs_from True B)\<close>
    by (subst squash_sp_runs_from_append, subst squash_sp_runs_from_SP_run, rule refl)
  have l2: \<open>squash_sp_runs_from False (A' @ [sp_octet] @ B) = squash_sp_runs_from False A' @ (squash_sp_runs_from (ends_with_sp False A') [sp_octet] @ squash_sp_runs_from True B)\<close>
    by (subst squash_sp_runs_from_append, subst rr, subst squash_sp_runs_from_SP_run, rule refl)
  show ?thesis unfolding squash_sp_runs_def l1 l2 using s e by simp
qed

subsection \<open>The fold\<close>

lemma peer_fold_agrees:
  assumes \<open>peer_fold s acc xs = Some L\<close> \<open>list_all2 squash_equal (map snd (rev acc)) accE\<close>
  shows \<open>list_all2 squash_equal (map snd L) (foldl obs_fold_step accE (map snd xs))\<close>
  using assms
proof (induction xs arbitrary: acc accE)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain ofs l where x: \<open>x = (ofs, l)\<close> by (cases x)
  show ?case
  proof (cases \<open>starts_ws l \<and> acc \<noteq> []\<close>)
    case True
    then obtain a acc' where acc: \<open>acc = a # acc'\<close> by (cases acc) auto
    from Cons.prems(1) x True obtain m where m: \<open>fold_sp s ofs = Some m\<close>
      and rec: \<open>peer_fold s ((fst a, rtrim_ows (snd a) @ replicate (Suc m) sp_octet @ ltrim_ows l) # acc') xs = Some L\<close>
      using acc by (cases \<open>fold_sp s ofs\<close>) auto
    have ae: \<open>accE \<noteq> []\<close> using Cons.prems(2) acc by (cases accE) auto
    have rl: \<open>map snd (rev acc) = map snd (rev acc') @ [snd a]\<close> using acc by simp
    have rl2: \<open>list_all2 squash_equal (map snd (rev acc') @ [snd a]) accE\<close> using Cons.prems(2) rl by simp
    from rl2 obtain accE' es where ee0: \<open>accE = accE' @ es\<close> and r1: \<open>list_all2 squash_equal (map snd (rev acc')) accE'\<close> and r2': \<open>list_all2 squash_equal [snd a] es\<close>
      by (auto simp: list_all2_append1)
    from r2' obtain e where ee1: \<open>es = [e]\<close> and r2: \<open>squash_equal (snd a) e\<close> by (cases es) auto
    have ee: \<open>accE = accE' @ [e]\<close> using ee0 ee1 by simp
    have se: \<open>squash_equal (rtrim_ows (snd a)) (rtrim_ows e)\<close> using r2 squash_sp_runs_rtrim by simp
    have sj: \<open>squash_equal (rtrim_ows (snd a) @ replicate (Suc m) sp_octet @ ltrim_ows l) (rtrim_ows e @ [sp_octet] @ ltrim_ows l)\<close> by (rule squash_join[OF se])
    have step: \<open>obs_fold_step accE l = accE' @ [rtrim_ows e @ [sp_octet] @ ltrim_ows l]\<close> using ee True unfolding obs_fold_step_def by simp
    have rel: \<open>list_all2 squash_equal (map snd (rev ((fst a, rtrim_ows (snd a) @ replicate (Suc m) sp_octet @ ltrim_ows l) # acc'))) (accE' @ [rtrim_ows e @ [sp_octet] @ ltrim_ows l])\<close>
      using r1 sj by (simp add: list_all2_appendI)
    from Cons.IH[OF rec rel] step x show ?thesis by simp
  next
    case False
    have step: \<open>obs_fold_step accE l = accE @ [l]\<close>
    proof -
      have nn: \<open>\<not> (accE \<noteq> [] \<and> starts_ws l)\<close> using False Cons.prems(2) by (cases acc; cases accE) auto
      show ?thesis unfolding obs_fold_step_def by (rule if_not_P[OF nn])
    qed
    from Cons.prems(1) x False have rec: \<open>peer_fold s ((ofs, l) # acc) xs = Some L\<close> by simp
    have rel: \<open>list_all2 squash_equal (map snd (rev ((ofs, l) # acc))) (accE @ [l])\<close> using Cons.prems(2) by (simp add: list_all2_appendI)
    from Cons.IH[OF rec rel] step x show ?thesis by simp
  qed
qed

subsection \<open>Field lines that are equal up to runs of SP\<close>

lemma split_at_colon_unique:
  \<open>colon_octet \<notin> set x \<Longrightarrow> colon_octet \<notin> set x' \<Longrightarrow> x @ colon_octet # y = x' @ colon_octet # y' \<Longrightarrow> x = x' \<and> y = y'\<close>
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
    moreover have \<open>x @ colon_octet # y = x'' @ colon_octet # y'\<close> using Cons.prems(3) Cons by simp
    ultimately show ?thesis using Cons.IH[of x''] Cons.prems(1,2) Cons by simp
  qed
qed

lemma squash_field_line:
  assumes \<open>n \<in> lang field_name\<close> \<open>n \<noteq> []\<close>
  shows \<open>squash_sp_runs (n @ colon_octet # R) = n @ colon_octet # squash_sp_runs R\<close>
proof -
  have ns: \<open>sp_octet \<notin> set n\<close> using octets_satisfy_lang[OF token_no_sep_ctl] assms(1) unfolding field_name_def separator_or_control_def by blast
  have c: \<open>colon_octet \<noteq> sp_octet\<close> by eval
  have \<open>squash_sp_runs (n @ [colon_octet] @ R) = squash_sp_runs n @ squash_sp_runs ([colon_octet] @ R)\<close>
    by (rule squash_sp_runs_append) (use ns assms(2) in \<open>simp add: ends_with_sp_def\<close>)
  moreover have \<open>squash_sp_runs ([colon_octet] @ R) = colon_octet # squash_sp_runs R\<close>
    using c unfolding squash_sp_runs_def by simp
  ultimately show ?thesis using squash_sp_runs_no_sp[OF ns] by simp
qed

lemma field_line_squash:
  assumes \<open>parses_field_line l1 (n1, v1)\<close> \<open>parses_field_line l2 (n2, v2)\<close> \<open>squash_equal l1 l2\<close>
  shows \<open>n1 = n2 \<and> squash_equal v1 v2\<close>
proof -
  from assms(1) obtain a1 b1 where p1: \<open>n1 \<in> lang field_name\<close> \<open>v1 \<in> lang field_value\<close> \<open>a1 \<in> lang OWS\<close> \<open>b1 \<in> lang OWS\<close> \<open>l1 = n1 @ colon_octet # a1 @ v1 @ b1\<close>
    by (rule parses_field_line_E)
  from assms(2) obtain a2 b2 where p2: \<open>n2 \<in> lang field_name\<close> \<open>v2 \<in> lang field_value\<close> \<open>a2 \<in> lang OWS\<close> \<open>b2 \<in> lang OWS\<close> \<open>l2 = n2 @ colon_octet # a2 @ v2 @ b2\<close>
    by (rule parses_field_line_E)
  have ne1: \<open>n1 \<noteq> []\<close> using abnf_nonempty_lang[OF token_nonnull] p1(1) unfolding field_name_def .
  have ne2: \<open>n2 \<noteq> []\<close> using abnf_nonempty_lang[OF token_nonnull] p2(1) unfolding field_name_def .
  have nc1: \<open>colon_octet \<notin> set n1\<close> using octets_satisfy_lang[OF token_no_colon] p1(1) unfolding field_name_def by blast
  have nc2: \<open>colon_octet \<notin> set n2\<close> using octets_satisfy_lang[OF token_no_colon] p2(1) unfolding field_name_def by blast
  have e: \<open>n1 @ colon_octet # squash_sp_runs (a1 @ v1 @ b1) = n2 @ colon_octet # squash_sp_runs (a2 @ v2 @ b2)\<close>
    using assms(3) p1(5) p2(5) squash_field_line[OF p1(1) ne1] squash_field_line[OF p2(1) ne2] by simp
  from split_at_colon_unique[OF nc1 nc2 e] have n: \<open>n1 = n2\<close> and r: \<open>squash_sp_runs (a1 @ v1 @ b1) = squash_sp_runs (a2 @ v2 @ b2)\<close> by simp_all
  have o1: \<open>\<forall>c \<in> set a1. ows_octet c\<close> \<open>\<forall>c \<in> set b1. ows_octet c\<close> using octets_satisfy_lang[OF OWS_no_ctl p1(3)] octets_satisfy_lang[OF OWS_no_ctl p1(4)] by blast+
  have o2: \<open>\<forall>c \<in> set a2. ows_octet c\<close> \<open>\<forall>c \<in> set b2. ows_octet c\<close> using octets_satisfy_lang[OF OWS_no_ctl p2(3)] octets_satisfy_lang[OF OWS_no_ctl p2(4)] by blast+
  have t1: \<open>trim_ows (a1 @ v1 @ b1) = v1\<close> by (rule trim_ows_surround[OF o1(1) o1(2) field_value_outer[OF p1(2)]])
  have t2: \<open>trim_ows (a2 @ v2 @ b2) = v2\<close> by (rule trim_ows_surround[OF o2(1) o2(2) field_value_outer[OF p2(2)]])
  have \<open>squash_sp_runs v1 = trim_ows (squash_sp_runs (a1 @ v1 @ b1))\<close> using t1 squash_sp_runs_trim by metis
  moreover have \<open>squash_sp_runs v2 = trim_ows (squash_sp_runs (a2 @ v2 @ b2))\<close> using t2 squash_sp_runs_trim by metis
  ultimately show ?thesis using n r by simp
qed

end
