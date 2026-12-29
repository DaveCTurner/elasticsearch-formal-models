theory Peer_Body
  imports Peer_Chunked
begin

text \<open>
  The peer and the profile agree on the head and on the framing; then on the body.

  \<^enum> (@{text request_heads_agree}) two requests have the same method, target and version, and field lines with the same names and values equal up to runs of SP. This is what is left of the head of a
    profile-accepted stream after any repair of a peer (the theorem @{text peer_head_exact}).
  \<^enum> (@{text framing_invariant}) such two requests have the same body framing, provided the framing of the profile is not @{text Unframed}: the framing looks at the values of
    Transfer-Encoding and Content-Length only through the coding names (which stop at the first SP) and through digits-only Content-Length values.
  \<^enum> (@{text peer_complete_agrees}) the core claim. The peer reads a message @{text p} of the stream as complete, and @{text p} and the message @{text q} of the profile are comparable
    (one is a prefix of the other); then @{text \<open>p = q\<close>} and the bodies are the same.
\<close>

subsection \<open>A run of SP does not change a coding name\<close>

lemma coding_name_sqf: \<open>coding_name (squash_sp_runs_from False m) = coding_name m\<close>
proof (induction m)
  case Nil
  show ?case by simp
next
  case (Cons c r)
  show ?case
  proof (cases \<open>c = sp_octet\<close>)
    case True
    then show ?thesis using ows_sp by (simp add: coding_name_def)
  next
    case False
    then have \<open>squash_sp_runs_from False (c # r) = c # squash_sp_runs_from False r\<close> by simp
    then show ?thesis using Cons.IH[unfolded coding_name_def] by (simp add: coding_name_def)
  qed
qed

lemma coding_name_squash: \<open>coding_name (squash_sp_runs m) = coding_name m\<close>
  unfolding squash_sp_runs_def by (rule coding_name_sqf)

subsection \<open>Agreement of heads\<close>

definition request_heads_agree :: \<open>http_request \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>request_heads_agree r1 r2 \<longleftrightarrow>
    req_method r1 = req_method r2 \<and> req_target r1 = req_target r2 \<and> req_version r1 = req_version r2 \<and>
    list_all2 (\<lambda>a b. fst a = fst b \<and> squash_equal (snd a) (snd b)) (req_fields r1) (req_fields r2)\<close>

lemma fields_agree:
  assumes \<open>list_all2 parses_field_line L1 F1\<close>
  shows \<open>list_all2 squash_equal L1 P \<Longrightarrow> list_all2 parses_field_line P F2 \<Longrightarrow> list_all2 (\<lambda>a b. fst a = fst b \<and> squash_equal (snd a) (snd b)) F1 F2\<close>
  using assms
proof (induction arbitrary: P F2 rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons l1 L1' f1 F1')
  from Cons.prems(1) obtain p P' where P: \<open>P = p # P'\<close> \<open>squash_equal l1 p\<close> \<open>list_all2 squash_equal L1' P'\<close> by (auto simp: list_all2_Cons1)
  from Cons.prems(2) P(1) obtain f2 F2' where F2: \<open>F2 = f2 # F2'\<close> \<open>parses_field_line p f2\<close> \<open>list_all2 parses_field_line P' F2'\<close>
    by (auto simp: list_all2_Cons1)
  obtain n1 v1 where f1: \<open>f1 = (n1, v1)\<close> by (cases f1)
  obtain n2 v2 where f2: \<open>f2 = (n2, v2)\<close> by (cases f2)
  have \<open>n1 = n2 \<and> squash_equal v1 v2\<close> by (rule field_line_squash[of l1 n1 v1 p n2 v2]) (use Cons.hyps(1) F2(2) P(2) f1 f2 in simp_all)
  moreover have \<open>list_all2 (\<lambda>a b. fst a = fst b \<and> squash_equal (snd a) (snd b)) F1' F2'\<close> by (rule Cons.IH[OF P(3) F2(3)])
  ultimately show ?case using f1 f2 F2(1) by simp
qed

lemma field_values_agree:
  assumes \<open>list_all2 (\<lambda>a b. fst a = fst b \<and> squash_equal (snd a) (snd b)) F1 F2\<close>
  shows \<open>list_all2 squash_equal (map snd (filter (\<lambda>nv. ci_equal (fst nv) name) F1)) (map snd (filter (\<lambda>nv. ci_equal (fst nv) name) F2))\<close>
  using assms
proof (induction rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons x xs y ys)
  then show ?case by (cases \<open>ci_equal (fst x) name\<close>) simp_all
qed

lemma squash_of_agree: \<open>list_all2 squash_equal xs ys \<Longrightarrow> map squash_sp_runs xs = map squash_sp_runs ys\<close>
  by (induction rule: list_all2_induct) simp_all

lemma squash_of_members: \<open>map squash_sp_runs (concat (map list_members vs)) = concat (map list_members (map squash_sp_runs vs))\<close>
  by (induction vs) (simp_all add: list_members_squash)

lemma coding_squash_agree:
  assumes \<open>list_all2 squash_equal vs1 vs2\<close>
  shows \<open>map squash_sp_runs (concat (map list_members vs1)) = map squash_sp_runs (concat (map list_members vs2))\<close>
proof -
  have h: \<open>map squash_sp_runs vs1 = map squash_sp_runs vs2\<close> by (rule squash_of_agree[OF assms])
  show ?thesis by (simp only: squash_of_members h)
qed

lemma content_length_no_sp: \<open>v \<in> lang Content_Length \<Longrightarrow> sp_octet \<notin> set v\<close>
proof -
  have \<open>octets_satisfy (\<lambda>c. c \<noteq> sp_octet) Content_Length\<close> unfolding Content_Length_def Plus1_def by eval
  from octets_satisfy_lang[OF this] show \<open>v \<in> lang Content_Length \<Longrightarrow> sp_octet \<notin> set v\<close> by blast
qed

subsection \<open>The framing depends on the head only up to runs of SP\<close>

lemma es_profile_cl_no_list: \<open>CL_list_of_equal_values es_profile_config = False\<close>
  by (simp add: es_profile_config_def)

lemma framing_invariant:
  assumes ha: \<open>request_heads_agree r1 r2\<close> and ok: \<open>body_framing es_profile_config r2 \<noteq> Unframed\<close>
  shows \<open>body_framing cfg r1 = body_framing es_profile_config r2\<close>
proof -
  from ha have fa: \<open>list_all2 (\<lambda>a b. fst a = fst b \<and> squash_equal (snd a) (snd b)) (req_fields r1) (req_fields r2)\<close> and ver: \<open>req_version r1 = req_version r2\<close>
    unfolding request_heads_agree_def by simp_all
  have te: \<open>list_all2 squash_equal (field_values r1 ''Transfer-Encoding'') (field_values r2 ''Transfer-Encoding'')\<close>
    unfolding field_values_def by (rule field_values_agree[OF fa])
  have cl: \<open>list_all2 squash_equal (field_values r1 ''Content-Length'') (field_values r2 ''Content-Length'')\<close>
    unfolding field_values_def by (rule field_values_agree[OF fa])
  have lte: \<open>field_values r1 ''Transfer-Encoding'' = [] \<longleftrightarrow> field_values r2 ''Transfer-Encoding'' = []\<close>
    using list_all2_lengthD[OF te] by (metis length_0_conv)
  have lcl: \<open>field_values r1 ''Content-Length'' = [] \<longleftrightarrow> field_values r2 ''Content-Length'' = []\<close>
    using list_all2_lengthD[OF cl] by (metis length_0_conv)
  have codings: \<open>map squash_sp_runs (te_codings r1) = map squash_sp_runs (te_codings r2)\<close>
    unfolding te_codings_def by (rule coding_squash_agree[OF te])
  have fin: \<open>chunked_is_final r1 \<longleftrightarrow> chunked_is_final r2\<close>
  proof -
    have ne: \<open>te_codings r1 = [] \<longleftrightarrow> te_codings r2 = []\<close> using codings by (metis map_is_Nil_conv)
    show ?thesis
    proof (cases \<open>te_codings r2 = []\<close>)
      case True
      then show ?thesis using ne unfolding chunked_is_final_def by simp
    next
      case False
      with ne have f1: \<open>te_codings r1 \<noteq> []\<close> by simp
      have \<open>squash_sp_runs (last (te_codings r1)) = squash_sp_runs (last (te_codings r2))\<close>
        using codings f1 False by (metis last_map map_is_Nil_conv)
      then have \<open>coding_name (last (te_codings r1)) = coding_name (last (te_codings r2))\<close>
        by (metis coding_name_squash)
      then show ?thesis using f1 False unfolding chunked_is_final_def by simp
    qed
  qed
  have h11: \<open>http11_semantics r1 \<longleftrightarrow> http11_semantics r2\<close> unfolding http11_semantics_def using ver by simp
  show ?thesis
  proof (cases \<open>field_values r2 ''Transfer-Encoding'' = []\<close>)
    case False
    with lte have \<open>field_values r1 ''Transfer-Encoding'' \<noteq> []\<close> by simp
    then show ?thesis using False fin h11 unfolding body_framing_def by simp
  next
    case te0: True
    with lte have te1: \<open>field_values r1 ''Transfer-Encoding'' = []\<close> by simp
    show ?thesis
    proof (cases \<open>field_values r2 ''Content-Length'' = []\<close>)
      case True
      with lcl show ?thesis using te0 te1 unfolding body_framing_def by simp
    next
      case cl0: False
      from ok te0 cl0 have valid: \<open>content_length_valid es_profile_config r2\<close> unfolding body_framing_def by (auto split: if_splits)
      have cv: \<open>case field_values r2 ''Content-Length'' of [v] \<Rightarrow> v \<in> lang Content_Length | _ \<Rightarrow> False\<close>
        using valid by (simp add: content_length_valid_def es_profile_cl_no_list Let_def)
      obtain v where fv2: \<open>field_values r2 ''Content-Length'' = [v]\<close> and vin: \<open>v \<in> lang Content_Length\<close>
      proof (cases \<open>field_values r2 ''Content-Length''\<close>)
        case Nil
        then show thesis using cv cl0 by simp
      next
        case (Cons a as)
        show thesis
        proof (cases as)
          case Nil
          then show thesis using Cons cv that by simp
        next
          case (Cons b bs)
          then show thesis using \<open>field_values r2 ''Content-Length'' = a # as\<close> cv by simp
        qed
      qed
      from cl[unfolded fv2] obtain m where fv1: \<open>field_values r1 ''Content-Length'' = [m]\<close> and sq: \<open>squash_equal m v\<close>
        by (auto simp: list_all2_Cons2)
      have nsp: \<open>sp_octet \<notin> set v\<close> by (rule content_length_no_sp[OF vin])
      have \<open>squash_sp_runs m = v\<close> using sq squash_sp_runs_no_sp[OF nsp] by simp
      then have \<open>sp_octet \<notin> set m\<close> using squash_sp_runs_set[of m] nsp by auto
      then have mv: \<open>m = v\<close> using squash_sp_runs_no_sp[of m] \<open>squash_sp_runs m = v\<close> by simp
      have same: \<open>field_values r1 ''Content-Length'' = field_values r2 ''Content-Length''\<close> using fv1 fv2 mv by simp
      have v1: \<open>content_length_valid cfg r1\<close> using fv1 mv vin by (simp add: content_length_valid_def)
      have v2: \<open>content_length_value r1 = content_length_value r2\<close> unfolding content_length_value_def using same by simp
      show ?thesis using te0 te1 cl0 lcl valid v1 v2 unfolding body_framing_def by simp
    qed
  qed
qed

subsection \<open>The body: the repaired body of a peer is the body of the profile\<close>

lemma body_core:
  assumes bc: \<open>body_complete F B\<close> and pb: \<open>if F = Chunked_framing then peer_chunked s off body rbody else rbody = body\<close>
    and pbc: \<open>body_complete F rbody\<close> and cmp: \<open>B @ f = body @ g\<close> \<open>f = [] \<or> g = []\<close>
  shows \<open>f = [] \<and> g = [] \<and> rbody = B \<and> body = B\<close>
proof (cases F)
  case No_body
  have B: \<open>B = []\<close> using bc No_body unfolding body_complete_def by simp
  have rb: \<open>rbody = []\<close> using pbc No_body unfolding body_complete_def by simp
  have bd: \<open>body = []\<close> using pb rb No_body by simp
  show ?thesis using B rb bd cmp by simp
next
  case (Content_length n)
  have lB: \<open>length B = n\<close> using bc Content_length unfolding body_complete_def by simp
  have lr: \<open>length rbody = n\<close> using pbc Content_length unfolding body_complete_def by simp
  have rb: \<open>rbody = body\<close> using pb Content_length by simp
  have \<open>B = body \<and> f = g\<close> using cmp(1) lB lr rb by (simp add: append_eq_append_conv)
  then show ?thesis using cmp(2) rb by auto
next
  case Chunked_framing
  from bc Chunked_framing obtain c t where d: \<open>chunked_body_decodes B c t\<close> unfolding body_complete_def by auto
  have pc: \<open>peer_chunked s off body rbody\<close> using pb Chunked_framing by simp
  from peer_chunked_agrees[OF d pc cmp(1) cmp(2)] have r: \<open>f = []\<close> \<open>g = []\<close> \<open>rbody = B\<close> by simp_all
  show ?thesis using r cmp(1) by simp
next
  case Unframed
  then show ?thesis using bc unfolding body_complete_def by simp
qed

subsection \<open>The repaired head of a peer agrees with the head of the profile\<close>

abbreviation start_line_agrees_with :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>start_line_agrees_with sl1 M T V \<equiv>
    (\<forall>M' T' V'. sl1 = M' @ [sp_octet] @ T' @ [sp_octet] @ V' \<longrightarrow> M' \<in> lang method \<longrightarrow> T' \<in> lang request_target \<longrightarrow> V' \<in> lang HTTP_version \<longrightarrow>
      M' = M \<and> T' = T \<and> V' = V)\<close>

lemma request_heads_agree_of_peer_head:
  assumes pr: \<open>parses_request (render_lines (sl1 # fs) @ crlf_octets @ B) r\<close>
    and raw: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs)\<close>
    and sq: \<open>list_all2 squash_equal fs plines\<close> and pl: \<open>list_all2 parses_field_line plines (req_fields req)\<close>
    and m: \<open>req_method req \<in> lang method\<close> \<open>req_target req \<in> lang request_target\<close> \<open>req_version req \<in> lang HTTP_version\<close>
    and sa: \<open>start_line_agrees_with sl1 (req_method req) (req_target req) (req_version req)\<close>
  shows \<open>request_heads_agree r req \<and> req_body r = B\<close>
proof -
  from parses_request_parts[OF pr] obtain lines where
    pm: \<open>req_method r \<in> lang method\<close> \<open>req_target r \<in> lang request_target\<close> \<open>req_version r \<in> lang HTTP_version\<close>
    and ll: \<open>list_all2 parses_field_line lines (req_fields r)\<close>
    and eq: \<open>render_lines (sl1 # fs) @ crlf_octets @ B =
      render_lines ((req_method r @ [sp_octet] @ req_target r @ [sp_octet] @ req_version r) # lines) @ crlf_octets @ req_body r\<close> .
  have lf: \<open>\<forall>l \<in> set lines. l \<noteq> [] \<and> lf_free l\<close>
    using parsed_field_lines_facts[OF ll] unfolding lf_free_def ctl_octet_def by auto
  note rl = request_line_free[OF pm]
  have raw2: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) ((req_method r @ [sp_octet] @ req_target r @ [sp_octet] @ req_version r) # lines)\<close>
    using rl lf unfolding lf_free_def by (auto simp: list_all_iff)
  from render_lines_unique[OF raw raw2 eq] have u: \<open>sl1 # fs = (req_method r @ [sp_octet] @ req_target r @ [sp_octet] @ req_version r) # lines\<close> \<open>B = req_body r\<close> by simp_all
  then have u1: \<open>sl1 = req_method r @ [sp_octet] @ req_target r @ [sp_octet] @ req_version r\<close> and u2: \<open>fs = lines\<close> by simp_all
  from sa u1 pm have v: \<open>req_method r = req_method req \<and> req_target r = req_target req \<and> req_version r = req_version req\<close> by blast
  have \<open>list_all2 (\<lambda>a b. fst a = fst b \<and> squash_equal (snd a) (snd b)) (req_fields r) (req_fields req)\<close>
    by (rule fields_agree[OF ll sq[unfolded u2] pl])
  then show ?thesis using v u(2) unfolding request_heads_agree_def by simp
qed

lemma peer_head_exact_plain:
  assumes raw: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl # hs)\<close>
    and words: \<open>split_words_acc [] sl = [M, T, V]\<close> \<open>M \<in> lang method\<close> \<open>T \<in> lang request_target\<close> \<open>V \<in> lang HTTP_version\<close>
    and fo: \<open>fold_obs hs = plines\<close> \<open>list_all2 parses_field_line plines flds\<close>
    and hdws: \<open>\<forall>h hs'. hs = h # hs' \<longrightarrow> \<not> starts_ws h\<close>
    and ph: \<open>peer_head s (leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ b') = Some (head, off, body)\<close>
  shows \<open>\<exists>sl1 fs. head = render_lines (sl1 # fs) @ crlf_octets \<and> body = b' \<and> off = 2 * k + length (render_lines (sl # hs)) + 2 \<and>
      list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs) \<and> list_all2 squash_equal fs plines \<and> start_line_agrees_with sl1 M T V\<close>
proof (rule peer_head_exact[OF raw words fo _ ph])
  fix h hs' assume \<open>hs = h # hs'\<close>
  then show \<open>\<not> starts_ws h\<close> using hdws by blast
qed

lemma peer_head_vs_profile:
  assumes raw: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl # hs)\<close>
    and words: \<open>split_words_acc [] sl = [M, T, V]\<close> \<open>M \<in> lang method\<close> \<open>T \<in> lang request_target\<close> \<open>V \<in> lang HTTP_version\<close>
    and fo: \<open>fold_obs hs = plines\<close> \<open>list_all2 parses_field_line plines flds\<close>
    and hdws: \<open>\<forall>h hs'. hs = h # hs' \<longrightarrow> \<not> starts_ws h\<close>
    and q: \<open>q = leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ B\<close>
    and ph: \<open>peer_head s p = Some (head, off, body)\<close>
    and cmp: \<open>(\<exists>e. p = q @ e) \<or> (\<exists>e. q = p @ e)\<close>
  shows \<open>\<exists>sl1 fs f g. head = render_lines (sl1 # fs) @ crlf_octets \<and> B @ f = body @ g \<and> (f = [] \<or> g = []) \<and> (f = [] \<and> g = [] \<longrightarrow> p = q) \<and>
      list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs) \<and> list_all2 squash_equal fs plines \<and>
      start_line_agrees_with sl1 M T V\<close>
  using cmp
proof (elim disjE exE)
  fix e assume pe: \<open>p = q @ e\<close>
  have ph': \<open>peer_head s (leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ (B @ e)) = Some (head, off, body)\<close> using ph pe q by simp
  from peer_head_exact_plain[OF raw words fo hdws ph']
  obtain sl1 fs where r0: \<open>head = render_lines (sl1 # fs) @ crlf_octets \<and> body = B @ e \<and> off = 2 * k + length (render_lines (sl # hs)) + 2 \<and>
      list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs) \<and> list_all2 squash_equal fs plines \<and> start_line_agrees_with sl1 M T V\<close>
    by (elim exE) iprover
  then have r: \<open>head = render_lines (sl1 # fs) @ crlf_octets\<close> \<open>body = B @ e\<close>
    \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs)\<close> \<open>list_all2 squash_equal fs plines\<close> \<open>start_line_agrees_with sl1 M T V\<close> by simp_all
  show ?thesis by (rule exI[of _ sl1], rule exI[of _ fs], rule exI[of _ e], rule exI[of _ \<open>[]\<close>]) (use r pe in simp)
next
  fix e assume qe: \<open>q = p @ e\<close>
  have \<open>peer_head s (p @ e) = Some (head, off, body @ e)\<close> by (rule peer_head_extend[OF ph])
  then have ph': \<open>peer_head s (leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ B) = Some (head, off, body @ e)\<close> using qe q by simp
  from peer_head_exact_plain[OF raw words fo hdws ph']
  obtain sl1 fs where r0: \<open>head = render_lines (sl1 # fs) @ crlf_octets \<and> body @ e = B \<and> off = 2 * k + length (render_lines (sl # hs)) + 2 \<and>
      list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs) \<and> list_all2 squash_equal fs plines \<and> start_line_agrees_with sl1 M T V\<close>
    by (elim exE) iprover
  then have r: \<open>head = render_lines (sl1 # fs) @ crlf_octets\<close> \<open>body @ e = B\<close>
    \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs)\<close> \<open>list_all2 squash_equal fs plines\<close> \<open>start_line_agrees_with sl1 M T V\<close> by simp_all
  show ?thesis by (rule exI[of _ sl1], rule exI[of _ fs], rule exI[of _ \<open>[]\<close>], rule exI[of _ e]) (use r qe in simp)
qed

subsection \<open>The core claim\<close>

theorem peer_complete_agrees:
  assumes pc: \<open>profile_complete q\<close> and pq: \<open>parses_request (normalise (lenient es_profile_config) q) req\<close>
    and peer: \<open>peer_complete s p r\<close> and cmp: \<open>(\<exists>e. p = q @ e) \<or> (\<exists>e. q = p @ e)\<close>
  shows \<open>p = q \<and> request_heads_agree r req \<and> req_body r = req_body req\<close>
proof (rule es_shape[OF pc])
  fix k sl hs plines req0
  assume
    q: \<open>q = leading_crlfs k @ render_lines (sl # hs) @ crlf_octets @ req_body req0\<close>
    and raw: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl # hs)\<close>
    and words: \<open>split_words_acc [] sl = [req_method req0, req_target req0, req_version req0]\<close>
    and fo: \<open>fold_obs hs = plines\<close> \<open>list_all2 parses_field_line plines (req_fields req0)\<close>
    and hdws: \<open>\<And>h hs'. hs = h # hs' \<Longrightarrow> \<not> starts_ws h\<close>
    and p0: \<open>parses_request (normalise (lenient es_profile_config) q) req0\<close>
    and okr: \<open>es_profile_request_ok req0\<close>
    and bc: \<open>body_complete (body_framing es_profile_config req0) (req_body req0)\<close>
  have r0: \<open>req0 = req\<close> by (rule parses_request_unique[OF p0 pq])
  have hdws_all: \<open>\<forall>h hs'. hs = h # hs' \<longrightarrow> \<not> starts_ws h\<close> by (intro allI impI, rule hdws)
  from peer obtain head off body rbody where ph: \<open>peer_head s p = Some (head, off, body)\<close> and pb: \<open>peer_body s head off body rbody\<close>
    and cr: \<open>complete_request (peer_config s) peer_forced (head @ rbody)\<close> and par: \<open>parses_request (head @ rbody) r\<close>
    unfolding peer_complete_def by blast
  from parses_request_parts[OF pq[unfolded r0[symmetric]]]
  obtain lines0 where
    m: \<open>req_method req0 \<in> lang method\<close> \<open>req_target req0 \<in> lang request_target\<close> \<open>req_version req0 \<in> lang HTTP_version\<close> .
  from peer_head_vs_profile[OF raw words m fo hdws_all q ph cmp]
  obtain sl1 fs f g where
    hd: \<open>head = render_lines (sl1 # fs) @ crlf_octets\<close> and fg: \<open>req_body req0 @ f = body @ g\<close> \<open>f = [] \<or> g = []\<close> \<open>f = [] \<and> g = [] \<longrightarrow> p = q\<close>
    and h1: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_free l) (sl1 # fs)\<close> \<open>list_all2 squash_equal fs plines\<close>
    and h2: \<open>start_line_agrees_with sl1 (req_method req0) (req_target req0) (req_version req0)\<close> by blast
  have par': \<open>parses_request (render_lines (sl1 # fs) @ crlf_octets @ rbody) r\<close> using par hd by simp
  from request_heads_agree_of_peer_head[OF par' h1 fo(2) m h2]
  have ha: \<open>request_heads_agree r req0\<close> and rb: \<open>req_body r = rbody\<close> by simp_all
  from pb obtain rq0 where pr0: \<open>parses_request (head @ body) rq0\<close>
    and pbd: \<open>if body_framing (peer_config s) rq0 = Chunked_framing then peer_chunked s off body rbody else rbody = body\<close>
    unfolding peer_body_def by blast
  have pr0': \<open>parses_request (render_lines (sl1 # fs) @ crlf_octets @ body) rq0\<close> using pr0 hd by simp
  from request_heads_agree_of_peer_head[OF pr0' h1 fo(2) m h2]
  have ha0: \<open>request_heads_agree rq0 req0\<close> by simp
  have ok: \<open>body_framing es_profile_config req0 \<noteq> Unframed\<close> using bc unfolding body_complete_def by auto
  have f0: \<open>body_framing (peer_config s) rq0 = body_framing es_profile_config req0\<close> by (rule framing_invariant[OF ha0 ok])
  have fr: \<open>body_framing (peer_config s) r = body_framing es_profile_config req0\<close> by (rule framing_invariant[OF ha ok])
  from cr obtain ls after rr where hl: \<open>head_lines (lenient (peer_config s)) (head @ rbody) = Some (ls, after)\<close>
    and prr: \<open>parses_request (normalise (lenient (peer_config s)) (head @ rbody)) rr\<close>
    and bcr: \<open>body_complete (body_framing (peer_config s) rr) (req_body rr)\<close> unfolding complete_request_def by blast
  have nrm: \<open>normalise (lenient (peer_config s)) (head @ rbody) = head @ rbody\<close> by (simp add: lenient_peer_config normalise_no_leniency)
  have rr: \<open>rr = r\<close> by (rule parses_request_unique[OF prr[unfolded nrm] par])
  have pbc: \<open>body_complete (body_framing es_profile_config req0) rbody\<close> using bcr rr rb fr by simp
  have pbd': \<open>if body_framing es_profile_config req0 = Chunked_framing then peer_chunked s off body rbody else rbody = body\<close> using pbd f0 by simp
  from body_core[OF bc pbd' pbc fg(1,2)] have c: \<open>f = []\<close> \<open>g = []\<close> \<open>rbody = req_body req0\<close> by simp_all
  show ?thesis using fg(3) c rb ha r0 by simp
qed

end
