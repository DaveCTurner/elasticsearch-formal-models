theory Peer_Fields
  imports Peer_Start
begin

section \<open>The field lines: no repair of a peer changes a field name or the value up to runs of SP\<close>

text \<open>
  The profile folds an obs-fold line into the line before it with one SP (@{const fold_obs}). A peer may fold with any number of SP (R9112-5.2-02 says: ``replace each received obs-fold
  with one or more SP octets''). Both are equal up to runs of SP, which is the relation @{text \<open>sp_squash a = sp_squash b\<close>}. This theory shows:

  \<^enum> (@{text peer_fold_agrees}) the peer's fold of the field lines, if it does not reject, has the same lines as the profile's, up to runs of SP;
  \<^enum> (@{text field_line_squash}) two parsed field lines that are equal up to runs of SP have the same name and values that are equal up to runs of SP.
\<close>

abbreviation sqr :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>sqr a b \<equiv> sp_squash a = sp_squash b\<close>

lemma squash_join:
  assumes \<open>sqr A A'\<close>
  shows \<open>sp_squash (A @ replicate (Suc m) sp_octet @ B) = sp_squash (A' @ [sp_octet] @ B)\<close>
proof -
  have e: \<open>ends_sp False A = ends_sp False A'\<close> using assms ends_sp_squash[of A] ends_sp_squash[of A'] by simp
  have s: \<open>sqf False A = sqf False A'\<close> using assms unfolding sp_squash_def .
  have rr: \<open>[sp_octet] @ B = replicate (Suc 0) sp_octet @ B\<close> by simp
  have l1: \<open>sqf False (A @ replicate (Suc m) sp_octet @ B) = sqf False A @ (sqf (ends_sp False A) [sp_octet] @ sqf True B)\<close>
    by (subst sqf_append, subst sqf_SP_run, rule refl)
  have l2: \<open>sqf False (A' @ [sp_octet] @ B) = sqf False A' @ (sqf (ends_sp False A') [sp_octet] @ sqf True B)\<close>
    by (subst sqf_append, subst rr, subst sqf_SP_run, rule refl)
  show ?thesis unfolding sp_squash_def l1 l2 using s e by simp
qed

subsection \<open>The fold\<close>

lemma peer_fold_agrees:
  assumes \<open>peer_fold s acc xs = Some L\<close> \<open>list_all2 sqr (map snd (rev acc)) accE\<close>
  shows \<open>list_all2 sqr (map snd L) (foldl fold_step accE (map snd xs))\<close>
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
    have rl2: \<open>list_all2 sqr (map snd (rev acc') @ [snd a]) accE\<close> using Cons.prems(2) rl by simp
    from rl2 obtain accE' es where ee0: \<open>accE = accE' @ es\<close> and r1: \<open>list_all2 sqr (map snd (rev acc')) accE'\<close> and r2': \<open>list_all2 sqr [snd a] es\<close>
      by (auto simp: list_all2_append1)
    from r2' obtain e where ee1: \<open>es = [e]\<close> and r2: \<open>sqr (snd a) e\<close> by (cases es) auto
    have ee: \<open>accE = accE' @ [e]\<close> using ee0 ee1 by simp
    have se: \<open>sqr (rtrim_ows (snd a)) (rtrim_ows e)\<close> using r2 sp_squash_rtrim by simp
    have sj: \<open>sqr (rtrim_ows (snd a) @ replicate (Suc m) sp_octet @ ltrim_ows l) (rtrim_ows e @ [sp_octet] @ ltrim_ows l)\<close> by (rule squash_join[OF se])
    have step: \<open>fold_step accE l = accE' @ [rtrim_ows e @ [sp_octet] @ ltrim_ows l]\<close> using ee True unfolding fold_step_def by simp
    have rel: \<open>list_all2 sqr (map snd (rev ((fst a, rtrim_ows (snd a) @ replicate (Suc m) sp_octet @ ltrim_ows l) # acc'))) (accE' @ [rtrim_ows e @ [sp_octet] @ ltrim_ows l])\<close>
      using r1 sj by (simp add: list_all2_appendI)
    from Cons.IH[OF rec rel] step x show ?thesis by simp
  next
    case False
    have step: \<open>fold_step accE l = accE @ [l]\<close>
    proof -
      have nn: \<open>\<not> (accE \<noteq> [] \<and> starts_ws l)\<close> using False Cons.prems(2) by (cases acc; cases accE) auto
      show ?thesis unfolding fold_step_def by (rule if_not_P[OF nn])
    qed
    from Cons.prems(1) x False have rec: \<open>peer_fold s ((ofs, l) # acc) xs = Some L\<close> by simp
    have rel: \<open>list_all2 sqr (map snd (rev ((ofs, l) # acc))) (accE @ [l])\<close> using Cons.prems(2) by (simp add: list_all2_appendI)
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
  shows \<open>sp_squash (n @ colon_octet # R) = n @ colon_octet # sp_squash R\<close>
proof -
  have ns: \<open>sp_octet \<notin> set n\<close> using octets_satisfy_lang[OF token_no_sep_ctl] assms(1) unfolding field_name_def sep_or_ctl_def by blast
  have c: \<open>colon_octet \<noteq> sp_octet\<close> by eval
  have \<open>sp_squash (n @ [colon_octet] @ R) = sp_squash n @ sp_squash ([colon_octet] @ R)\<close>
    by (rule sp_squash_append) (use ns assms(2) in \<open>simp add: ends_sp_def\<close>)
  moreover have \<open>sp_squash ([colon_octet] @ R) = colon_octet # sp_squash R\<close>
    using c unfolding sp_squash_def by simp
  ultimately show ?thesis using sp_squash_no_sp[OF ns] by simp
qed

lemma field_line_squash:
  assumes \<open>parses_field_line l1 (n1, v1)\<close> \<open>parses_field_line l2 (n2, v2)\<close> \<open>sqr l1 l2\<close>
  shows \<open>n1 = n2 \<and> sqr v1 v2\<close>
proof -
  from assms(1) obtain a1 b1 where p1: \<open>n1 \<in> lang field_name\<close> \<open>v1 \<in> lang field_value\<close> \<open>a1 \<in> lang OWS\<close> \<open>b1 \<in> lang OWS\<close> \<open>l1 = n1 @ colon_octet # a1 @ v1 @ b1\<close>
    by (rule parses_field_line_E)
  from assms(2) obtain a2 b2 where p2: \<open>n2 \<in> lang field_name\<close> \<open>v2 \<in> lang field_value\<close> \<open>a2 \<in> lang OWS\<close> \<open>b2 \<in> lang OWS\<close> \<open>l2 = n2 @ colon_octet # a2 @ v2 @ b2\<close>
    by (rule parses_field_line_E)
  have ne1: \<open>n1 \<noteq> []\<close> using nonnull_lang[OF token_nonnull] p1(1) unfolding field_name_def .
  have ne2: \<open>n2 \<noteq> []\<close> using nonnull_lang[OF token_nonnull] p2(1) unfolding field_name_def .
  have nc1: \<open>colon_octet \<notin> set n1\<close> using octets_satisfy_lang[OF token_no_colon] p1(1) unfolding field_name_def by blast
  have nc2: \<open>colon_octet \<notin> set n2\<close> using octets_satisfy_lang[OF token_no_colon] p2(1) unfolding field_name_def by blast
  have e: \<open>n1 @ colon_octet # sp_squash (a1 @ v1 @ b1) = n2 @ colon_octet # sp_squash (a2 @ v2 @ b2)\<close>
    using assms(3) p1(5) p2(5) squash_field_line[OF p1(1) ne1] squash_field_line[OF p2(1) ne2] by simp
  from split_at_colon_unique[OF nc1 nc2 e] have n: \<open>n1 = n2\<close> and r: \<open>sp_squash (a1 @ v1 @ b1) = sp_squash (a2 @ v2 @ b2)\<close> by simp_all
  have o1: \<open>\<forall>c \<in> set a1. ows_octet c\<close> \<open>\<forall>c \<in> set b1. ows_octet c\<close> using octets_satisfy_lang[OF OWS_no_ctl p1(3)] octets_satisfy_lang[OF OWS_no_ctl p1(4)] by blast+
  have o2: \<open>\<forall>c \<in> set a2. ows_octet c\<close> \<open>\<forall>c \<in> set b2. ows_octet c\<close> using octets_satisfy_lang[OF OWS_no_ctl p2(3)] octets_satisfy_lang[OF OWS_no_ctl p2(4)] by blast+
  have t1: \<open>trim_ows (a1 @ v1 @ b1) = v1\<close> by (rule trim_ows_surround[OF o1(1) o1(2) field_value_outer[OF p1(2)]])
  have t2: \<open>trim_ows (a2 @ v2 @ b2) = v2\<close> by (rule trim_ows_surround[OF o2(1) o2(2) field_value_outer[OF p2(2)]])
  have \<open>sp_squash v1 = trim_ows (sp_squash (a1 @ v1 @ b1))\<close> using t1 sp_squash_trim by metis
  moreover have \<open>sp_squash v2 = trim_ows (sp_squash (a2 @ v2 @ b2))\<close> using t2 sp_squash_trim by metis
  ultimately show ?thesis using n r by simp
qed

end
