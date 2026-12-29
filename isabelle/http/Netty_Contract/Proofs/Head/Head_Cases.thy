theory Head_Cases
  imports Read_Header_Stage
begin

section \<open>Overview\<close>

text \<open>
  The head phase for \<^emph>\<open>every\<close> segmentation. @{text decode_read_header_sound} (Read_Header_Stage) is stated for a call that starts with no header line read;
  but a read may end in the middle of the head: the lines read so far stay in the decoder (the pending header, the headers), and the next read
  re-enters @{const netty_decode_read_header} with those lines folded in. This theory generalises the stage theorem accordingly. Top-down:
  \<^enum> Section 1: a parser step that is incomplete leaves the buffer as it was (@{verbatim \<open>HeaderParser.parse\<close>} returns null without reading).
  \<^enum> Section 2: the header loop that stops incomplete: the lines it consumed are field lines of the profile, folded onto the lines read before
    (@{text header_loop_incomplete}), and the state is again a state of the invariant @{const soundness_header_stage_invariant}.
  \<^enum> Section 3: @{text read_headers_cases}: the three results of @{const netty_read_headers} (incomplete, next, throws) for a state with
    @{text \<open>soundness_header_stage_invariant st acc\<close>} for any @{text acc}.
\<close>

section \<open>1. An incomplete parse does not consume\<close>

lemma header_parser_parse_incomplete_remaining:
  assumes \<open>netty_pr_outcome (netty_header_parser_parse exc parser B chk) = Netty_parse_incomplete\<close>
  shows \<open>netty_pr_remaining (netty_header_parser_parse exc parser B chk) = B\<close>
  using assms
  by (auto simp: netty_header_parser_parse_def Let_def split: option.splits netty_result.splits if_splits)

lemma parser_step_incomplete:
  assumes \<open>netty_header_parser_step config st = (st2, Netty_parse_incomplete)\<close>
  shows \<open>netty_ds_buffer st2 = netty_ds_buffer st \<and> netty_ds_state st2 = netty_ds_state st \<and> netty_ds_message st2 = netty_ds_message st
      \<and> netty_ds_name st2 = netty_ds_name st \<and> netty_ds_value st2 = netty_ds_value st\<close>
proof -
  from assms have o: \<open>netty_pr_outcome (netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (netty_ds_buffer st)
      (netty_default_strict_crlf_check config)) = Netty_parse_incomplete\<close>
    by (simp add: netty_header_parser_step_def Let_def)
  from header_parser_parse_incomplete_remaining[OF o] assms
  show ?thesis
    by (auto simp: netty_header_parser_step_def Let_def)
qed

lemma parser_step_keeps_state:
  assumes \<open>netty_header_parser_step config st = (st2, po)\<close>
  shows \<open>netty_ds_state st2 = netty_ds_state st \<and> netty_ds_message st2 = netty_ds_message st
      \<and> netty_ds_name st2 = netty_ds_name st \<and> netty_ds_value st2 = netty_ds_value st \<and> netty_ds_chunk_size st2 = netty_ds_chunk_size st\<close>
  using assms by (auto simp: netty_header_parser_step_def Let_def)

lemma handle_line_keeps_state:
  assumes \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_state st1 = netty_ds_state st \<and> netty_ds_buffer st1 = netty_ds_buffer st \<and> netty_ds_chunk_size st1 = netty_ds_chunk_size st\<close>
  using assms
  by (auto simp: netty_read_headers_handle_line_checked_def netty_read_headers_handle_line_def netty_st_bind_def netty_add_pending_header_def
      netty_ds_set_headers_def split: if_splits option.splits netty_result.splits prod.splits)

section \<open>2. The loop that stops incomplete\<close>

text \<open>
  @{text \<open>header_loop_incomplete\<close>}: the loop was entered with the line @{text l} already taken out of the buffer, and stops because the next line is not complete.
  The lines @{text Ls} it consumed on the way (each with its CR LF) and @{text l} are folded onto @{text acc}.
\<close>

lemma header_loop_incomplete:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close> \<open>line = map netty_byte_of_octet l\<close>
    \<open>length inp < fuel\<close>
    \<open>netty_read_headers_loop fixes config fuel st line = (st', Netty_headers_incomplete)\<close>
  shows \<open>l \<noteq> [] \<and> (\<exists>Ls inp''. inp = join_lines_crlf Ls @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
      netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and> soundness_header_stage_invariant st' (foldl obs_fold_step acc (l # Ls)) \<and>
      netty_ds_state st' = netty_ds_state st \<and> soundness_only_headers_changed st st' \<and> netty_ds_chunk_size st' = netty_ds_chunk_size st)\<close>
  using assms
proof (induction fuel arbitrary: st acc inp l line)
  case 0 then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>l = []\<close>)
    case True
    with Suc.prems(5,7) show ?thesis
      by (auto split: netty_st_result.splits)
  next
    case False
    with Suc.prems(5) have ne: \<open>line \<noteq> []\<close> by simp
    from Suc.prems(7) ne obtain st1 where h: \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close>
      by (cases \<open>netty_read_headers_handle_line_checked fixes st line\<close>) auto
    from soundness_header_stage_handle_line_sound[OF Suc.prems(1,3) False h[unfolded Suc.prems(5)]]
    have inv1: \<open>soundness_header_stage_invariant st1 (obs_fold_step acc l)\<close> .
    from handle_line_keeps_state[OF h] have k1: \<open>netty_ds_state st1 = netty_ds_state st\<close> \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close>
      \<open>netty_ds_chunk_size st1 = netty_ds_chunk_size st\<close> by simp_all
    have oh1: \<open>soundness_only_headers_changed st st1\<close> by (rule handle_line_only_headers[OF h])
    obtain st2 po where ps: \<open>netty_header_parser_step config st1 = (st2, po)\<close> by fastforce
    from parser_step_keeps_state[OF ps] have k2: \<open>netty_ds_state st2 = netty_ds_state st1\<close> \<open>netty_ds_chunk_size st2 = netty_ds_chunk_size st1\<close> by simp_all
    have oh2: \<open>soundness_only_headers_changed st1 st2\<close> by (rule parser_step_only_headers[OF ps])
    have oh12: \<open>soundness_only_headers_changed st st2\<close> by (rule soundness_only_headers_changed_trans[OF oh1 oh2])
    show ?thesis
    proof (cases po)
      case Netty_parse_incomplete
      from Suc.prems(7) ne h ps Netty_parse_incomplete
      have st': \<open>st' = st2\<close> by simp
      from parser_step_incomplete[OF ps[unfolded Netty_parse_incomplete]] k1
      have b: \<open>netty_ds_buffer st2 = map netty_byte_of_octet inp\<close>
        using Suc.prems(4) by simp
      have \<open>soundness_header_stage_invariant st2 (obs_fold_step acc l)\<close> by (rule soundness_header_stage_invariant_parser_step[OF inv1 ps])
      then show ?thesis using False st' b k1 k2 oh12 by (intro conjI exI[of _ \<open>[]\<close>] exI[of _ inp]) (simp_all add: join_lines_crlf_def)
    next
      case (Netty_parse_throws x)
      with Suc.prems(7) ne h ps show ?thesis by simp
    next
      case (Netty_parse_line nl)
      from Suc.prems(7) ne h ps Netty_parse_line have loop: \<open>netty_read_headers_loop fixes config fuel st2 nl = (st', Netty_headers_incomplete)\<close> by simp
      from parser_step_line[OF Suc.prems(2) _ ps[unfolded Netty_parse_line]] Suc.prems(4) k1(2)
      obtain l2 inp2 where p2: \<open>inp = l2 @ crlf_s @ inp2\<close> \<open>nl = map netty_byte_of_octet l2\<close> \<open>lf_octet \<notin> set l2\<close>
        \<open>netty_ds_buffer st2 = map netty_byte_of_octet inp2\<close> by metis
      have fl: \<open>length inp2 < fuel\<close> using p2(1) Suc.prems(6) by simp
      from Suc.IH[OF Suc.prems(1,2) soundness_header_stage_invariant_parser_step[OF inv1 ps] p2(4) p2(2) fl loop]
      obtain Ls inp'' where r: \<open>l2 \<noteq> []\<close> \<open>inp2 = join_lines_crlf Ls @ inp''\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
        \<open>netty_ds_buffer st' = map netty_byte_of_octet inp''\<close> \<open>soundness_header_stage_invariant st' (foldl obs_fold_step (obs_fold_step acc l) (l2 # Ls))\<close>
        \<open>netty_ds_state st' = netty_ds_state st2\<close> \<open>soundness_only_headers_changed st2 st'\<close> \<open>netty_ds_chunk_size st' = netty_ds_chunk_size st2\<close> by blast
      show ?thesis
        using False r p2 k1 k2 soundness_only_headers_changed_trans[OF oh12 r(7)]
        by (intro conjI exI[of _ \<open>l2 # Ls\<close>] exI[of _ inp'']) (simp_all add: join_lines_crlf_def)
    qed
  qed
qed

section \<open>3. The results of readHeaders, for any lines read before\<close>

theorem read_headers_incomplete:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    \<open>netty_read_headers fixes config st = (st', Netty_headers_incomplete)\<close>
  shows \<open>\<exists>Ls inp''. inp = join_lines_crlf Ls @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
      netty_ds_buffer st' = map netty_byte_of_octet inp'' \<and> soundness_header_stage_invariant st' (foldl obs_fold_step acc Ls) \<and>
      netty_ds_state st' = netty_ds_state st \<and> soundness_only_headers_changed st st' \<and> netty_ds_chunk_size st' = netty_ds_chunk_size st\<close>
proof -
  obtain st1 po where ps: \<open>netty_header_parser_step config st = (st1, po)\<close> by fastforce
  from parser_step_keeps_state[OF ps] have k: \<open>netty_ds_state st1 = netty_ds_state st\<close> \<open>netty_ds_chunk_size st1 = netty_ds_chunk_size st\<close> by simp_all
  have oh: \<open>soundness_only_headers_changed st st1\<close> by (rule parser_step_only_headers[OF ps])
  show ?thesis
  proof (cases po)
    case Netty_parse_incomplete
    from assms(5) ps Netty_parse_incomplete have st': \<open>st' = st1\<close> by (simp add: netty_read_headers_def)
    from parser_step_incomplete[OF ps[unfolded Netty_parse_incomplete]] assms(4)
    have b: \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp\<close> by simp
    have \<open>soundness_header_stage_invariant st1 acc\<close> by (rule soundness_header_stage_invariant_parser_step[OF assms(3) ps])
    then show ?thesis using st' b k oh by (intro exI[of _ \<open>[]\<close>] exI[of _ inp]) (simp add: join_lines_crlf_def)
  next
    case (Netty_parse_throws x)
    with assms(5) ps show ?thesis by (simp add: netty_read_headers_def)
  next
    case (Netty_parse_line l1)
    from assms(5) ps Netty_parse_line have loop: \<open>netty_read_headers_loop fixes config (length (netty_ds_buffer st1) + 1) st1 l1 = (st', Netty_headers_incomplete)\<close>
      by (simp add: netty_read_headers_def)
    from parser_step_line[OF assms(2,4) ps[unfolded Netty_parse_line]]
    obtain l inp1 where l: \<open>inp = l @ crlf_s @ inp1\<close> \<open>l1 = map netty_byte_of_octet l\<close> \<open>lf_octet \<notin> set l\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp1\<close> by blast
    from header_loop_incomplete[OF assms(1,2) soundness_header_stage_invariant_parser_step[OF assms(3) ps] l(4) l(2) _ loop]
    obtain Ls inp'' where r: \<open>l \<noteq> []\<close> \<open>inp1 = join_lines_crlf Ls @ inp''\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
      \<open>netty_ds_buffer st' = map netty_byte_of_octet inp''\<close> \<open>soundness_header_stage_invariant st' (foldl obs_fold_step acc (l # Ls))\<close> \<open>netty_ds_state st' = netty_ds_state st1\<close>
      \<open>soundness_only_headers_changed st1 st'\<close> \<open>netty_ds_chunk_size st' = netty_ds_chunk_size st1\<close>
      using l(4) by auto
    show ?thesis
      using r l k soundness_only_headers_changed_trans[OF oh r(7)]
      by (intro exI[of _ \<open>l # Ls\<close>] exI[of _ inp'']) (simp add: join_lines_crlf_def)
  qed
qed

theorem read_headers_next_acc:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_fix_websocket_content_length fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>netty_fix_connect_with_body fixes\<close>
    \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    \<open>netty_read_headers fixes config st = (st', Netty_headers_next ns)\<close>
  shows \<open>\<exists>Ls inp' fs. inp = join_lines_crlf Ls @ crlf_s @ inp' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
      netty_ds_buffer st' = map netty_byte_of_octet inp' \<and> list_all2 parses_field_line (foldl obs_fold_step acc Ls) fs \<and>
      netty_ds_headers st' = soundness_header_stage_headers fs \<and> netty_ds_message st' \<noteq> None \<and> ns = netty_ds_state st' \<and>
      soundness_framing_decision fixes st' \<and> soundness_only_headers_changed st st'\<close>
proof -
  obtain st1 po where ps: \<open>netty_header_parser_step config st = (st1, po)\<close> by fastforce
  from assms(10) ps obtain l1 where po: \<open>po = Netty_parse_line l1\<close>
    and loop: \<open>netty_read_headers_loop fixes config (length (netty_ds_buffer st1) + 1) st1 l1 = (st', Netty_headers_next ns)\<close>
    by (cases po) (auto simp: netty_read_headers_def split: netty_parse_outcome.splits)
  from parser_step_line[OF assms(7,9) ps[unfolded po]]
  obtain l inp1 where
    l: \<open>inp = l @ crlf_s @ inp1\<close> \<open>l1 = map netty_byte_of_octet l\<close> \<open>lf_octet \<notin> set l\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp1\<close> by blast
  have inv1: \<open>soundness_header_stage_invariant st1 acc\<close> by (rule soundness_header_stage_invariant_parser_step[OF assms(8) ps])
  from header_loop_sound[OF assms(1,7) inv1 l(4) l(2) loop]
  obtain Ls stE inp'' accE where
    hl: \<open>netty_read_headers_finish fixes config stE = Netty_st_ok st'\<close> \<open>ns = netty_ds_state st'\<close> \<open>soundness_header_stage_invariant stE accE\<close>
    \<open>netty_ds_buffer stE = map netty_byte_of_octet inp''\<close>
    \<open>l = [] \<and> Ls = [] \<and> inp'' = inp1 \<and> accE = acc \<or>
     l \<noteq> [] \<and> inp1 = join_lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl obs_fold_step acc (l # Ls)\<close>
    by blast
  from framing_sound[OF assms(5,6,2,3,4) hl(3,1)] obtain fs where fr:
    \<open>list_all2 parses_field_line accE fs\<close> \<open>netty_ds_headers st' = soundness_header_stage_headers fs\<close> \<open>netty_ds_message st' \<noteq> None\<close>
    \<open>netty_ds_buffer st' = netty_ds_buffer stE\<close> \<open>soundness_framing_decision fixes st'\<close> by blast
  have oh: \<open>soundness_only_headers_changed st st'\<close>
    using soundness_only_headers_changed_trans[OF parser_step_only_headers[OF ps] read_headers_loop_only_headers[OF assms(5,6) loop]] .
  from hl(5) show ?thesis
  proof
    assume a: \<open>l = [] \<and> Ls = [] \<and> inp'' = inp1 \<and> accE = acc\<close>
    then show ?thesis using l fr hl(2,4) oh by (intro exI[of _ \<open>[]\<close>] exI[of _ inp''] exI[of _ fs]) (simp add: join_lines_crlf_def)
  next
    assume a: \<open>l \<noteq> [] \<and> inp1 = join_lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl obs_fold_step acc (l # Ls)\<close>
    then show ?thesis using a l fr hl(2,4) oh
      by (intro exI[of _ \<open>l # Ls\<close>] exI[of _ inp''] exI[of _ fs]) (auto simp: join_lines_crlf_def)
  qed
qed

end
