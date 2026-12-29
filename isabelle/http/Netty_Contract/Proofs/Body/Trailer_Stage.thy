theory Trailer_Stage
  imports Body_Lines Head_Cases2 Framing_Bridge
begin

section \<open>Overview\<close>

text \<open>
  The trailer section of a chunked body (RFC 9112 section 7.1.2), as read by @{const netty_read_trailing_headers} in the state @{text CHUNK_FOOTER}.
  Top-down:
  \<^enum> Section 1: the three names that Netty drops (@{const netty_is_permitted_trailing_header}) are the three the contract's @{const trailer_agrees} filters out.
  \<^enum> Section 2: the invariant @{text soundness_trailer_invariant}: the lines read so far; the last one is pending (name and value are split but not yet validated), the earlier ones are
    field lines of the profile and the permitted ones are in the decoder's trailer.
  \<^enum> Section 3: one line (@{const netty_read_trailing_headers_handle_line}). With AF-22 there are no continuation lines, so each line starts a field.
  \<^enum> Section 4: the loop and the entry point: they either stop incomplete, with the invariant for the lines read, or end at the empty line, and then the trailer
    that Netty returns is the permitted fields of the profile's field lines.
\<close>

section \<open>1. The names that are dropped\<close>

definition soundness_trailer_permutation :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_trailer_permutation n = (\<not> (ci_equal n ''Content-Length'' \<or> ci_equal n ''Transfer-Encoding'' \<or> ci_equal n ''Trailer''))\<close>

lemma soundness_trailer_stage_ase_comm: \<open>netty_ascii_string_equals_ignore_case a b = netty_ascii_string_equals_ignore_case b a\<close>
  unfolding netty_ascii_string_equals_ignore_case_def by (simp add: eq_commute)

lemma soundness_trailer_stage_const_match:
  assumes \<open>map lower_octet t = map lower_octet t'\<close>
  shows \<open>netty_ascii_string_equals_ignore_case (netty_bytes_of_string t) (map netty_byte_of_octet n) = ci_equal n t'\<close>
proof -
  have \<open>netty_ascii_string_equals_ignore_case (map netty_byte_of_octet n) (map netty_byte_of_octet t) = ci_equal n t\<close> by (rule soundness_framing_bridge_name_match)
  then show ?thesis
    by (simp only: netty_bytes_of_string_def, subst soundness_trailer_stage_ase_comm, subst soundness_framing_bridge_ci_equal_lower[OF assms[symmetric], of n], assumption)
qed

lemma soundness_trailer_stage_permitted_iff: \<open>netty_is_permitted_trailing_header (map netty_byte_of_octet n) \<longleftrightarrow> soundness_trailer_permutation n\<close>
proof -
  have a: \<open>map lower_octet ''content-length'' = map lower_octet ''Content-Length''\<close> by eval
  have b: \<open>map lower_octet ''transfer-encoding'' = map lower_octet ''Transfer-Encoding''\<close> by eval
  have c: \<open>map lower_octet ''trailer'' = map lower_octet ''Trailer''\<close> by eval
  show ?thesis
    unfolding netty_is_permitted_trailing_header_def soundness_trailer_permutation_def netty_header_name_content_length_def netty_header_name_transfer_encoding_def
      netty_header_name_trailer_def
    by (simp only: soundness_trailer_stage_const_match[OF a] soundness_trailer_stage_const_match[OF b] soundness_trailer_stage_const_match[OF c]) simp
qed

lemma soundness_trailer_stage_filter_decoded:
  \<open>decoded_fields (filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs)) = filter (\<lambda>f. soundness_trailer_permutation (fst f)) fs\<close>
  by (induction fs) (auto simp: decoded_fields_def soundness_header_stage_headers_def soundness_trailer_stage_permitted_iff soundness_header_field_octet_of_byte_of_octet comp_def)

section \<open>2. The invariant\<close>

text \<open>
  @{text \<open>soundness_trailer_invariant st Ls\<close>}: @{text Ls} are the trailer lines read so far. If there are none, the decoder has no pending trailer field and its trailer is not yet
  started or empty. Otherwise the last line @{text cur} is pending: it is split into the decoder's name and value (but not yet validated); the earlier lines are field lines
  of the profile and the decoder's trailer holds those with a permitted name.
\<close>

definition soundness_trailer_invariant :: \<open>netty_decoder_state \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>soundness_trailer_invariant st Ls =
    ((Ls = [] \<and> netty_ds_name st = None \<and> (netty_ds_trailer st = None \<or> netty_ds_trailer st = Some [])) \<or>
     (\<exists>Ls0 cur fs0 n v. Ls = Ls0 @ [cur] \<and> list_all2 parses_field_line Ls0 fs0 \<and>
        netty_ds_trailer st = Some (filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs0)) \<and>
        cur \<noteq> [] \<and> netty_split_header True (map netty_byte_of_octet cur) = Netty_returns (n, v) \<and>
        netty_ds_name st = Some n \<and> netty_ds_value st = v))\<close>

lemma soundness_trailer_invariant_cong:
  assumes \<open>netty_ds_name st2 = netty_ds_name st\<close> \<open>netty_ds_value st2 = netty_ds_value st\<close> \<open>netty_ds_trailer st2 = netty_ds_trailer st\<close>
  shows \<open>soundness_trailer_invariant st2 Ls = soundness_trailer_invariant st Ls\<close>
  unfolding soundness_trailer_invariant_def using assms by simp

lemma soundness_trailer_stage_parser_step_fields:
  assumes \<open>netty_header_parser_step config st = (st2, po)\<close>
  shows \<open>netty_ds_name st2 = netty_ds_name st \<and> netty_ds_value st2 = netty_ds_value st \<and> netty_ds_trailer st2 = netty_ds_trailer st\<close>
  using assms by (auto simp: netty_header_parser_step_def Let_def)

lemma soundness_trailer_stage_ti_inv_parser_step: \<open>soundness_trailer_invariant st Ls \<Longrightarrow> netty_header_parser_step config st = (st2, po) \<Longrightarrow> soundness_trailer_invariant st2 Ls\<close>
  using soundness_trailer_stage_parser_step_fields soundness_trailer_invariant_cong by blast

section \<open>3. The pending field, and one line\<close>

lemma soundness_trailer_stage_add_pending_ok:
  assumes af09: \<open>netty_fix_trailer_validation fixes\<close> and inv: \<open>soundness_trailer_invariant st Ls\<close>
    and ok: \<open>netty_add_pending_trailer fixes st (netty_trailer_so_far st) = Netty_returns T\<close>
  shows \<open>\<exists>fs. list_all2 parses_field_line Ls fs \<and> T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs)\<close>
proof -
  from inv have \<open>(Ls = [] \<and> netty_ds_name st = None \<and> (netty_ds_trailer st = None \<or> netty_ds_trailer st = Some [])) \<or>
     (\<exists>Ls0 cur fs0 n v. Ls = Ls0 @ [cur] \<and> list_all2 parses_field_line Ls0 fs0 \<and>
        netty_ds_trailer st = Some (filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs0)) \<and>
        cur \<noteq> [] \<and> netty_split_header True (map netty_byte_of_octet cur) = Netty_returns (n, v) \<and>
        netty_ds_name st = Some n \<and> netty_ds_value st = v)\<close> unfolding soundness_trailer_invariant_def .
  then show ?thesis
  proof
    assume h: \<open>Ls = [] \<and> netty_ds_name st = None \<and> (netty_ds_trailer st = None \<or> netty_ds_trailer st = Some [])\<close>
    then have sf: \<open>netty_trailer_so_far st = []\<close> by (auto simp: netty_trailer_so_far_def)
    from ok h sf have \<open>T = []\<close> by (simp add: netty_add_pending_trailer_def)
    then show ?thesis using h by (intro exI[of _ \<open>[]\<close>]) (simp add: soundness_header_stage_headers_def)
  next
    assume \<open>\<exists>Ls0 cur fs0 n v. Ls = Ls0 @ [cur] \<and> list_all2 parses_field_line Ls0 fs0 \<and>
        netty_ds_trailer st = Some (filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs0)) \<and>
        cur \<noteq> [] \<and> netty_split_header True (map netty_byte_of_octet cur) = Netty_returns (n, v) \<and>
        netty_ds_name st = Some n \<and> netty_ds_value st = v\<close>
    then obtain Ls0 cur fs0 n v where h: \<open>Ls = Ls0 @ [cur]\<close> \<open>list_all2 parses_field_line Ls0 fs0\<close>
      \<open>netty_ds_trailer st = Some (filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs0))\<close>
      \<open>netty_split_header True (map netty_byte_of_octet cur) = Netty_returns (n, v)\<close> \<open>netty_ds_name st = Some n\<close> \<open>netty_ds_value st = v\<close> by blast
    have sf: \<open>netty_trailer_so_far st = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs0)\<close> using h(3) by (simp add: netty_trailer_so_far_def)
    have key: \<open>netty_default_name_validator n = None \<and> netty_default_value_validator v = None \<and>
        ((netty_is_permitted_trailing_header n \<and> T = netty_trailer_so_far st @ [(n, v)]) \<or> (\<not> netty_is_permitted_trailing_header n \<and> T = netty_trailer_so_far st))\<close>
      using ok h(5,6) af09
      by (cases \<open>netty_is_permitted_trailing_header n\<close>)
         (auto simp: netty_add_pending_trailer_def netty_trailers_add_def netty_headers_add_with_def netty_default_trailer_name_validator_def
            netty_validate_dropped_trailer_assumed_fix_af_09_def netty_bind_def split: option.splits)
    have hf: \<open>soundness_header_field_decoder_line cur = Netty_returns (n, v)\<close>
      using h(4) key
      by (simp add: soundness_header_field_decoder_line_def netty_bytes_of_string_def netty_bind_def netty_headers_add_def netty_headers_add_with_def)
    from soundness_header_field_field_line_parses_of_accepted[OF hf]
    obtain pre where pre: \<open>parses_field_line cur (pre, v)\<close> \<open>n = map netty_byte_of_octet pre\<close> by blast
    have la: \<open>list_all2 parses_field_line Ls (fs0 @ [(pre, v)])\<close> unfolding h(1) using h(2) pre(1) by (intro list_all2_appendI) simp_all
    have \<open>T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers (fs0 @ [(pre, v)]))\<close>
      using key sf pre(2) by (auto simp: soundness_header_stage_headers_def)
    with la show ?thesis by blast
  qed
qed

lemma soundness_trailer_stage_handle_line_keeps:
  assumes \<open>netty_read_trailing_headers_handle_line fixes st line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_state st1 = netty_ds_state st \<and> netty_ds_buffer st1 = netty_ds_buffer st\<close>
  using assms
  by (auto simp: netty_read_trailing_headers_handle_line_def Let_def split: if_splits netty_result.splits prod.splits)

theorem soundness_trailer_stage_handle_line_sound:
  assumes \<open>netty_fix_trailer_obs_fold fixes\<close> \<open>netty_fix_trailer_validation fixes\<close> \<open>soundness_trailer_invariant st Ls\<close> \<open>l \<noteq> []\<close>
    \<open>netty_read_trailing_headers_handle_line fixes st (map netty_byte_of_octet l) = Netty_st_ok st1\<close>
  shows \<open>soundness_trailer_invariant st1 (Ls @ [l])\<close>
proof -
  from assms(5,1) obtain T where add: \<open>netty_add_pending_trailer fixes st (netty_trailer_so_far st) = Netty_returns T\<close>
    by (cases \<open>netty_add_pending_trailer fixes st (netty_trailer_so_far st)\<close>)
       (auto simp: netty_read_trailing_headers_handle_line_def Let_def split: if_splits)
  from assms(5,1) add obtain n v where
    split: \<open>netty_split_header True (map netty_byte_of_octet l) = Netty_returns (n, v)\<close> and
    st1: \<open>st1 = st\<lparr> netty_ds_trailer := Some T \<rparr>\<lparr> netty_ds_name := Some n, netty_ds_value := v \<rparr>\<close>
    by (cases \<open>netty_split_header True (map netty_byte_of_octet l)\<close>)
       (auto simp: netty_read_trailing_headers_handle_line_def netty_is_decoding_request_def Let_def split: if_splits)
  from soundness_trailer_stage_add_pending_ok[OF assms(2,3) add]
  obtain fs where fs: \<open>list_all2 parses_field_line Ls fs\<close>
    \<open>T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs)\<close> by blast
  show ?thesis unfolding soundness_trailer_invariant_def st1
    by (rule disjI2, rule exI[of _ Ls], rule exI[of _ l], rule exI[of _ fs], rule exI[of _ n], rule exI[of _ v])
       (use fs assms(4) split in simp)
qed

section \<open>4. The loop and the entry point\<close>

definition soundness_trailer_lines_ok :: \<open>octet list list \<Rightarrow> bool\<close> where
  \<open>soundness_trailer_lines_ok Ls = (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x)\<close>

lemma soundness_trailer_stage_loop:
  assumes fx: \<open>netty_fix_trailer_obs_fold fixes\<close> \<open>netty_fix_trailer_validation fixes\<close>
    and cfg: \<open>netty_default_strict_crlf_check config = Some e\<close>
    and \<open>soundness_trailer_invariant st Ls\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close> \<open>line = map netty_byte_of_octet l\<close> \<open>length inp < fuel\<close>
    and \<open>netty_read_trailing_headers_loop fixes config fuel st line = (st', out)\<close>
  shows \<open>(out = Netty_trailer_incomplete \<longrightarrow> l \<noteq> [] \<and> (\<exists>Ls' inp''. inp = join_lines_crlf Ls' @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and>
            netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and> soundness_trailer_invariant st' (Ls @ l # Ls') \<and> netty_ds_state st' = netty_ds_state st)) \<and>
         (\<forall>T. out = Netty_trailer_last T \<longrightarrow> (\<exists>Ls' inp'' fs Lall.
            (l = [] \<and> Ls' = [] \<and> inp'' = inp \<and> Lall = Ls \<or> l \<noteq> [] \<and> inp = join_lines_crlf Ls' @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and> Lall = Ls @ l # Ls') \<and>
            list_all2 parses_field_line Lall fs \<and> T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs) \<and>
            netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and> netty_ds_name st' = None \<and> netty_ds_trailer st' = None \<and>
            netty_ds_state st' = netty_ds_state st))\<close>
  using assms(4-)
proof (induction fuel arbitrary: st Ls inp l line st' out)
  case 0 then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>l = []\<close>)
    case True
    with Suc.prems(3) have line: \<open>line = []\<close> by simp
    show ?thesis
    proof (cases \<open>netty_add_pending_trailer fixes st (netty_trailer_so_far st)\<close>)
      case (Netty_throws ex)
      with Suc.prems(5) line show ?thesis by auto
    next
      case (Netty_returns T)
      with Suc.prems(5) line have res: \<open>st' = st\<lparr> netty_ds_name := None, netty_ds_value := [], netty_ds_trailer := None \<rparr>\<close> \<open>out = Netty_trailer_last T\<close> by auto
      from soundness_trailer_stage_add_pending_ok[OF fx(2) Suc.prems(1) Netty_returns]
      obtain fs where fs: \<open>list_all2 parses_field_line Ls fs\<close>
        \<open>T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs)\<close> by blast
      show ?thesis using res True fs Suc.prems(2)
        by (auto intro!: exI[of _ \<open>[]\<close>] exI[of _ inp] exI[of _ fs] exI[of _ Ls])
    qed
  next
    case False
    with Suc.prems(3) have ne: \<open>line \<noteq> []\<close> by simp
    show ?thesis
    proof (cases \<open>netty_read_trailing_headers_handle_line fixes st line\<close>)
      case (Netty_st_fails st1 ex)
      with Suc.prems(5) ne show ?thesis by auto
    next
      case (Netty_st_ok st1)
      then have h: \<open>netty_read_trailing_headers_handle_line fixes st line = Netty_st_ok st1\<close> by simp
    from soundness_trailer_stage_handle_line_sound[OF fx Suc.prems(1) False h[unfolded Suc.prems(3)]]
    have inv1: \<open>soundness_trailer_invariant st1 (Ls @ [l])\<close> .
    from soundness_trailer_stage_handle_line_keeps[OF h]
    have k1: \<open>netty_ds_state st1 = netty_ds_state st\<close> \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close> by simp_all
    obtain st2 po where ps: \<open>netty_header_parser_step config st1 = (st2, po)\<close> by fastforce
    from parser_step_keeps_state[OF ps] have k2: \<open>netty_ds_state st2 = netty_ds_state st1\<close> by simp
    have inv2: \<open>soundness_trailer_invariant st2 (Ls @ [l])\<close> by (rule soundness_trailer_stage_ti_inv_parser_step[OF inv1 ps])
    show ?thesis
    proof (cases po)
      case Netty_parse_incomplete
      from Suc.prems(5) ne h ps Netty_parse_incomplete
      have st': \<open>st' = st2\<close> \<open>out = Netty_trailer_incomplete\<close> by simp_all
      from parser_step_incomplete[OF ps[unfolded Netty_parse_incomplete]] k1 Suc.prems(2)
      have b: \<open>netty_ds_buffer st2 = map netty_byte_of_octet inp\<close> by simp
      show ?thesis using False st' b inv2 k1 k2 by (auto intro!: exI[of _ \<open>[]\<close>] exI[of _ inp] simp: soundness_trailer_lines_ok_def)
    next
      case (Netty_parse_throws x)
      with Suc.prems(5) ne h ps show ?thesis by auto
    next
      case (Netty_parse_line nl)
      from Suc.prems(5) ne h ps Netty_parse_line
      have loop: \<open>netty_read_trailing_headers_loop fixes config fuel st2 nl = (st', out)\<close> by simp
      from parser_step_line[OF cfg _ ps[unfolded Netty_parse_line]] Suc.prems(2) k1(2)
      obtain l2 inp2 where p2: \<open>inp = l2 @ crlf_s @ inp2\<close> \<open>nl = map netty_byte_of_octet l2\<close> \<open>lf_octet \<notin> set l2\<close>
        \<open>netty_ds_buffer st2 = map netty_byte_of_octet inp2\<close> by metis
      have fl: \<open>length inp2 < fuel\<close> using p2(1) Suc.prems(4) by simp
      note IH = Suc.IH[OF inv2 p2(4) p2(2) fl loop]
      show ?thesis
      proof (intro conjI impI allI)
        assume out: \<open>out = Netty_trailer_incomplete\<close>
        from conjunct1[OF IH, rule_format, OF out]
        obtain Ls'' inp'' where r: \<open>l2 \<noteq> []\<close> \<open>inp2 = join_lines_crlf Ls'' @ inp''\<close> \<open>soundness_trailer_lines_ok Ls''\<close>
          \<open>netty_ds_buffer st' = map netty_byte_of_octet inp''\<close> \<open>soundness_trailer_invariant st' ((Ls @ [l]) @ l2 # Ls'')\<close> \<open>netty_ds_state st' = netty_ds_state st2\<close> by blast
        show \<open>l \<noteq> []\<close> by (rule False)
        show \<open>\<exists>Ls' inp''. inp = join_lines_crlf Ls' @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and> netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and>
            soundness_trailer_invariant st' (Ls @ l # Ls') \<and> netty_ds_state st' = netty_ds_state st\<close>
          using r p2 k1 k2 by (auto intro!: exI[of _ \<open>l2 # Ls''\<close>] exI[of _ inp''] simp: soundness_trailer_lines_ok_def)
      next
        fix T assume out: \<open>out = Netty_trailer_last T\<close>
        from conjunct2[OF IH, rule_format, OF out]
        obtain Ls'' inp'' fs Lall where r:
          \<open>l2 = [] \<and> Ls'' = [] \<and> inp'' = inp2 \<and> Lall = Ls @ [l] \<or> l2 \<noteq> [] \<and> inp2 = join_lines_crlf Ls'' @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls'' \<and> Lall = (Ls @ [l]) @ l2 # Ls''\<close>
          \<open>list_all2 parses_field_line Lall fs\<close> \<open>T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs)\<close>
          \<open>netty_ds_buffer st' = map netty_byte_of_octet inp''\<close> \<open>netty_ds_name st' = None\<close> \<open>netty_ds_trailer st' = None\<close> \<open>netty_ds_state st' = netty_ds_state st2\<close> by blast
        show \<open>\<exists>Ls' inp'' fs Lall. (l = [] \<and> Ls' = [] \<and> inp'' = inp \<and> Lall = Ls \<or> l \<noteq> [] \<and> inp = join_lines_crlf Ls' @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and> Lall = Ls @ l # Ls') \<and>
            list_all2 parses_field_line Lall fs \<and> T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs) \<and>
            netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and> netty_ds_name st' = None \<and> netty_ds_trailer st' = None \<and> netty_ds_state st' = netty_ds_state st\<close>
          using r(1)
        proof
          assume a: \<open>l2 = [] \<and> Ls'' = [] \<and> inp'' = inp2 \<and> Lall = Ls @ [l]\<close>
          then have e: \<open>inp'' = inp2\<close> \<open>Lall = Ls @ [l]\<close> by simp_all
          show ?thesis
            by (rule exI[of _ \<open>[]\<close>], rule exI[of _ inp2], rule exI[of _ fs], rule exI[of _ Lall], rule conjI, rule disjI2,
                use False p2(1) e a in \<open>simp add: soundness_trailer_lines_ok_def\<close>, use r(2-) k1 k2 e a in \<open>auto\<close>)
        next
          assume a: \<open>l2 \<noteq> [] \<and> inp2 = join_lines_crlf Ls'' @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls'' \<and> Lall = (Ls @ [l]) @ l2 # Ls''\<close>
          then have e: \<open>l2 \<noteq> []\<close> \<open>inp2 = join_lines_crlf Ls'' @ crlf_s @ inp''\<close> \<open>soundness_trailer_lines_ok Ls''\<close> \<open>Lall = Ls @ l # l2 # Ls''\<close> by simp_all
          have ok2: \<open>soundness_trailer_lines_ok (l2 # Ls'')\<close> using e(1,3) p2(3) by (simp add: soundness_trailer_lines_ok_def)
          show ?thesis
            by (rule exI[of _ \<open>l2 # Ls''\<close>], rule exI[of _ inp''], rule exI[of _ fs], rule exI[of _ Lall], rule conjI, rule disjI2,
                use False p2(1) e ok2 in \<open>simp\<close>, use r(2-) k1 k2 in \<open>simp\<close>)
        qed
      qed
    qed
    qed
  qed
qed

section \<open>5. The whole trailer section\<close>

text \<open>
  Entry point: @{text netty_read_trailing_headers} reads the first line, handles the shortcut for an immediately empty line
  (@{verbatim \<open>EMPTY_LAST_CONTENT\<close>}) and otherwise runs the loop.  When it reports an incomplete section, the lines consumed so far are valid
  trailer lines; when it reports the last chunk, the consumed lines parse as field lines and the trailers are the permitted ones among them.
\<close>

lemma soundness_trailer_stage_read_trailing_headers:
  assumes fx: \<open>netty_fix_trailer_obs_fold fixes\<close> \<open>netty_fix_trailer_validation fixes\<close>
    and cfg: \<open>netty_default_strict_crlf_check config = Some e\<close>
    and inv: \<open>soundness_trailer_invariant st Ls\<close> and buf: \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    and run: \<open>netty_read_trailing_headers fixes config st = (st', out)\<close>
  shows \<open>(out = Netty_trailer_incomplete \<longrightarrow> (\<exists>Ls' inp''. inp = join_lines_crlf Ls' @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and>
            netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and> soundness_trailer_invariant st' (Ls @ Ls') \<and> netty_ds_state st' = netty_ds_state st)) \<and>
         (\<forall>T. out = Netty_trailer_last T \<longrightarrow> (\<exists>Ls' inp'' fs. inp = join_lines_crlf Ls' @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and>
            list_all2 parses_field_line (Ls @ Ls') fs \<and> T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs) \<and>
            netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and> netty_ds_name st' = None \<and> netty_ds_trailer st' = None \<and>
            netty_ds_state st' = netty_ds_state st))\<close>
proof (cases \<open>netty_header_parser_step config st\<close>)
  case (Pair st1 po)
  note ps = Pair
  show ?thesis
  proof (cases po)
    case Netty_parse_incomplete
    from parser_step_incomplete[of config st st1] ps Netty_parse_incomplete
    have k: \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close> \<open>netty_ds_state st1 = netty_ds_state st\<close> by simp_all
    from run ps Netty_parse_incomplete have r: \<open>st' = st1\<close> \<open>out = Netty_trailer_incomplete\<close> by (simp_all add: netty_read_trailing_headers_def)
    have \<open>soundness_trailer_invariant st1 Ls\<close> using soundness_trailer_stage_ti_inv_parser_step[OF inv ps] .
    then show ?thesis using r k buf by (auto intro: exI[of _ \<open>[]\<close>] simp: soundness_trailer_lines_ok_def)
  next
    case (Netty_parse_throws ex)
    with run ps show ?thesis by (auto simp: netty_read_trailing_headers_def)
  next
    case (Netty_parse_line line)
    from parser_step_line[OF cfg buf] ps Netty_parse_line
    obtain l inp1 where
      p: \<open>inp = l @ crlf_s @ inp1\<close> \<open>line = map netty_byte_of_octet l\<close> \<open>lf_octet \<notin> set l\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp1\<close> by blast
    from parser_step_keeps_state[OF ps] have ks: \<open>netty_ds_state st1 = netty_ds_state st\<close> by simp
    have f: \<open>netty_ds_name st1 = netty_ds_name st\<close> \<open>netty_ds_value st1 = netty_ds_value st\<close> \<open>netty_ds_trailer st1 = netty_ds_trailer st\<close>
      using soundness_trailer_stage_parser_step_fields[OF ps] by simp_all
    have inv1: \<open>soundness_trailer_invariant st1 Ls\<close> using soundness_trailer_stage_ti_inv_parser_step[OF inv ps] .
    show ?thesis
    proof (cases \<open>line = [] \<and> netty_ds_trailer st1 = None\<close>)
      case True
      with run ps Netty_parse_line have r: \<open>st' = st1\<close> \<open>out = Netty_trailer_last []\<close> by (simp_all add: netty_read_trailing_headers_def)
      from True have l0: \<open>l = []\<close> using p(2) by simp
      have Ls0: \<open>Ls = []\<close> and nm: \<open>netty_ds_name st1 = None\<close> using inv1 True
        unfolding soundness_trailer_invariant_def by (auto simp: f)
      show ?thesis using r p l0 Ls0 nm True ks by (auto intro!: exI[of _ \<open>[]\<close>] exI[of _ inp1] exI[of _ \<open>[]\<close>] simp: soundness_trailer_lines_ok_def soundness_header_stage_headers_def)
    next
      case False
      let ?st2 = \<open>st1\<lparr> netty_ds_trailer := Some (netty_trailer_so_far st1) \<rparr>\<close>
      from run ps Netty_parse_line False have run2: \<open>netty_read_trailing_headers_loop fixes config (length (netty_ds_buffer st1) + 1) ?st2 line = (st', out)\<close>
        by (simp add: netty_read_trailing_headers_def)
      have inv2: \<open>soundness_trailer_invariant ?st2 Ls\<close> using inv1
        unfolding soundness_trailer_invariant_def netty_trailer_so_far_def by (auto split: option.splits)
      have len: \<open>length inp1 < length (netty_ds_buffer st1) + 1\<close> using p(4) by simp
      have b2: \<open>netty_ds_buffer ?st2 = map netty_byte_of_octet inp1\<close> using p(4) by simp
      note L = soundness_trailer_stage_loop[OF fx cfg inv2 b2 p(2) len run2]
      have ks2: \<open>netty_ds_state ?st2 = netty_ds_state st\<close> using ks by simp
      show ?thesis
      proof (intro conjI allI impI)
        assume o: \<open>out = Netty_trailer_incomplete\<close>
        from L[THEN conjunct1] o obtain Ls1 inp'' where
          q: \<open>l \<noteq> []\<close> \<open>inp1 = join_lines_crlf Ls1 @ inp''\<close> \<open>soundness_trailer_lines_ok Ls1\<close> \<open>netty_ds_buffer st' = map netty_byte_of_octet inp''\<close>
          \<open>soundness_trailer_invariant st' (Ls @ l # Ls1)\<close> \<open>netty_ds_state st' = netty_ds_state ?st2\<close> by blast
        show \<open>\<exists>Ls' inp''. inp = join_lines_crlf Ls' @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and> netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and>
            soundness_trailer_invariant st' (Ls @ Ls') \<and> netty_ds_state st' = netty_ds_state st\<close>
          by (rule exI[of _ \<open>l # Ls1\<close>], rule exI[of _ inp''], use q p(1,3) ks2 in \<open>simp add: soundness_trailer_lines_ok_def\<close>)
      next
        fix T assume o: \<open>out = Netty_trailer_last T\<close>
        from L[THEN conjunct2] o obtain Ls1 inp'' fs Lall where
          q: \<open>l = [] \<and> Ls1 = [] \<and> inp'' = inp1 \<and> Lall = Ls \<or> l \<noteq> [] \<and> inp1 = join_lines_crlf Ls1 @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls1 \<and> Lall = Ls @ l # Ls1\<close>
          \<open>list_all2 parses_field_line Lall fs\<close> \<open>T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs)\<close>
          \<open>netty_ds_buffer st' = map netty_byte_of_octet inp''\<close> \<open>netty_ds_name st' = None\<close> \<open>netty_ds_trailer st' = None\<close>
          \<open>netty_ds_state st' = netty_ds_state ?st2\<close> by blast
        from q(1) show \<open>\<exists>Ls' inp'' fs. inp = join_lines_crlf Ls' @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls' \<and> list_all2 parses_field_line (Ls @ Ls') fs \<and>
            T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs) \<and> netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and>
            netty_ds_name st' = None \<and> netty_ds_trailer st' = None \<and> netty_ds_state st' = netty_ds_state st\<close>
        proof
          assume a: \<open>l = [] \<and> Ls1 = [] \<and> inp'' = inp1 \<and> Lall = Ls\<close>
          show ?thesis
            by (rule exI[of _ \<open>[]\<close>], rule exI[of _ inp1], rule exI[of _ fs], use a p(1) q(2-) ks2 in \<open>simp add: soundness_trailer_lines_ok_def\<close>)
        next
          assume a: \<open>l \<noteq> [] \<and> inp1 = join_lines_crlf Ls1 @ crlf_s @ inp'' \<and> soundness_trailer_lines_ok Ls1 \<and> Lall = Ls @ l # Ls1\<close>
          show ?thesis
            by (rule exI[of _ \<open>l # Ls1\<close>], rule exI[of _ inp''], rule exI[of _ fs], use a p(1,3) q(2-) ks2 in \<open>simp add: soundness_trailer_lines_ok_def\<close>)
        qed
      qed
    qed
  qed
qed

end
