theory Step_Header
  imports Step_Simple
begin

section \<open>Overview\<close>

text \<open>
  Reading the head: the step @{const netty_decode_read_header} (HttpObjectDecoder.java L394-443, @{text READ_HEADER}) is described by @{const soundness_step_result} (Decoder_Pend).
  \<^enum> Section 1 bundles the facts about the fixes and the configuration that the steps need (@{text soundness_step_ok}).
  \<^enum> Section 2 is the step lemma: reading more field lines keeps the invariant @{const soundness_pending_header}; a failure ends in @{text BAD_MESSAGE}; the empty line ends the head, and then
    the decoder goes on to read a chunked body (Transfer-Encoding), a Content-Length body, or the message is complete (no body). The last case is the first place where a message is finished:
    the profile reads one request from the head (@{text soundness_head_context_of_head}, Body_Glue) and the decoder's request object and its empty last-content object group into the matching message.
\<close>

section \<open>1. What the steps assume\<close>

definition soundness_step_ok :: \<open>netty_assumed_fixes \<Rightarrow> netty_decoder_config \<Rightarrow> bool\<close> where
  \<open>soundness_step_ok fixes config \<longleftrightarrow>
    netty_fix_leading_empty_lines fixes \<and> netty_fix_request_target fixes \<and> netty_fix_http_version fixes \<and> netty_fix_obs_fold_control_octets fixes \<and>
    netty_fix_websocket_content_length fixes \<and> netty_fix_transfer_encoding_chunked_parameters fixes \<and> netty_fix_connect_with_body fixes \<and>
    netty_fix_quoted_transfer_coding fixes \<and> netty_fix_chunk_extension fixes \<and> netty_fix_trailer_obs_fold fixes \<and> netty_fix_trailer_validation fixes \<and>
    netty_config_strict_line_parsing config \<and> \<not> netty_config_allow_duplicate_content_lengths config \<and> netty_config_use_rfc9112_transfer_encoding config \<and>
    netty_config_chunked_supported config\<close>

lemma soundness_step_ok_strict_crlf: \<open>soundness_step_ok fixes config \<Longrightarrow> netty_default_strict_crlf_check config = Some Invalid_line_separator_exception\<close>
  by (simp add: soundness_step_ok_def netty_default_strict_crlf_check_def)

section \<open>2. Reading the head\<close>

lemma step_read_header:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_header\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_decode_read_header fixes config st = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from assms(2,3) obtain m0 k l w0 w1 w2 Ls0 where h: \<open>netty_ds_trailer st = None\<close> \<open>pending_objs = []\<close> \<open>netty_ds_message st = Some m0\<close>
    \<open>netty_req_result m0 = Netty_decoder_success\<close> \<open>soundness_request_line_ok l w0 w1 w2\<close> \<open>soundness_rl_ok (netty_req_line m0) w0 w1 w2\<close> \<open>soundness_trailer_lines_ok Ls0\<close>
    \<open>pending = repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls0\<close> \<open>soundness_header_stage_invariant st (foldl obs_fold_step [] Ls0)\<close>
    by (auto simp: soundness_pending_invariant_def soundness_pending_header_def)
  from assms(1) have fx: \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_fix_websocket_content_length fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>netty_fix_connect_with_body fixes\<close> \<open>netty_fix_quoted_transfer_coding fixes\<close> \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close>
    \<open>netty_config_use_rfc9112_transfer_encoding config\<close> \<open>netty_config_chunked_supported config\<close> by (simp_all add: soundness_step_ok_def)
  note cases = decode_read_header_cases[OF fx(1,2,3,4,6,7,8) soundness_step_ok_strict_crlf[OF assms(1)] h(9) h(3) assms(4) assms(5)]
  have frame: \<open>netty_ds_trailer st' = None\<close> \<open>netty_ds_message st' = None \<and> netty_ds_state st' \<noteq> Netty_bad_message \<longrightarrow> netty_ds_name st' = None\<close>
    using decode_read_header_frame[OF assms(5) h(1)] h(3) by auto
  from cases consider
    (inc) Ls inp' where \<open>out = []\<close> \<open>unconsumed = join_lines_crlf Ls @ inp'\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close> \<open>netty_ds_buffer st' = map netty_byte_of_octet inp'\<close>
      \<open>soundness_header_stage_invariant st' (foldl obs_fold_step (foldl obs_fold_step [] Ls0) Ls)\<close> \<open>netty_ds_state st' = netty_ds_state st\<close> \<open>soundness_only_headers_changed st st'\<close>
  | (fail) m ex where \<open>out = [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure ex \<rparr>)]\<close> \<open>netty_ds_state st' = Netty_bad_message\<close> \<open>netty_ds_buffer st' = []\<close>
  | (fin) Ls inp' fs c where
      \<open>unconsumed = join_lines_crlf Ls @ crlf_s @ inp'\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
      \<open>list_all2 parses_field_line (foldl obs_fold_step (foldl obs_fold_step [] Ls0) Ls) fs\<close>
      \<open>soundness_decoded_head_framing fixes (m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>) (soundness_header_stage_headers fs) c\<close>
      \<open>netty_ds_buffer st' = map netty_byte_of_octet inp'\<close> \<open>netty_ds_message st' = None\<close>
      \<open>(netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding \<noteq> [] \<and> netty_ds_state st' = Netty_read_chunk_size \<and>
          out = [Netty_http_request_object (m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>)]) \<or>
       (netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding = [] \<and> 0 < c \<and> netty_ds_state st' = Netty_read_fixed_length_content \<and>
          netty_ds_chunk_size st' = c \<and> out = [Netty_http_request_object (m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>)]) \<or>
       (netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding = [] \<and> (c = 0 \<or> c = - 1) \<and>
          netty_ds_state st' = Netty_skip_initial_line_chars \<and>
          out = [Netty_http_request_object (m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>), netty_empty_last_content])\<close>
    unfolding Let_def by blast
  then show ?thesis
  proof cases
    case inc
    from inc(7) h(3) obtain hh where m1: \<open>netty_ds_message st' = Some (m0\<lparr> netty_req_headers := hh \<rparr>)\<close> unfolding soundness_only_headers_changed_def by auto
    have st: \<open>netty_ds_state st' = Netty_read_header\<close> using inc(6) assms(3) by simp
    have ph: \<open>soundness_pending_header st' (pending @ join_lines_crlf Ls) (pending_objs @ out)\<close> unfolding soundness_pending_header_def
      apply (rule conjI, rule frame(1), rule conjI, simp add: inc(1) h(2))
      apply (rule exI[of _ \<open>m0\<lparr> netty_req_headers := hh \<rparr>\<close>], rule exI[of _ k], rule exI[of _ l], rule exI[of _ w0], rule exI[of _ w1], rule exI[of _ w2], rule exI[of _ \<open>Ls0 @ Ls\<close>])
      apply (use m1 inc h in \<open>simp add: soundness_trailer_lines_ok_def join_lines_crlf_append ball_Un\<close>)
      done
    have pi: \<open>soundness_pending_invariant st' (pending @ join_lines_crlf Ls) (pending_objs @ out)\<close> unfolding soundness_pending_invariant_def using st ph by simp
    show ?thesis unfolding soundness_step_result_def soundness_step_continues_def by (rule disjI1, rule exI[of _ \<open>join_lines_crlf Ls\<close>], rule exI[of _ inp'], use inc(2,4) pi in simp)
  next
    case fail
    then have \<open>soundness_pending_invariant st' (pending @ unconsumed) (pending_objs @ out)\<close> using h(2) by (auto simp: soundness_pending_invariant_def soundness_failed_shape_def intro!: exI[of _ m] exI[of _ ex])
    with fail(3) show ?thesis unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ unconsumed] exI[of _ \<open>[]\<close>]) simp
  next
    case fin
    let ?mf = \<open>m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>\<close>
    have lf: \<open>foldl obs_fold_step [] (Ls0 @ Ls) = foldl obs_fold_step (foldl obs_fold_step [] Ls0) Ls\<close> by simp
    have vv: \<open>\<forall>x \<in> set (Ls0 @ Ls). x \<noteq> [] \<and> lf_octet \<notin> set x\<close> using h(7) fin(2) by (auto simp: soundness_trailer_lines_ok_def)
    have hc: \<open>soundness_head_context (repeated_crlf k @ l @ crlf_s @ join_lines_crlf (Ls0 @ Ls) @ crlf_s) ?mf c\<close>
      by (rule soundness_head_context_of_head[OF fx(5) fx(3) h(5) vv _ fin(4)], use fin(3) lf h(4,6) in simp_all)
    define hr where \<open>hr = repeated_crlf k @ l @ crlf_s @ join_lines_crlf (Ls0 @ Ls) @ crlf_s\<close>
    have hc': \<open>soundness_head_context hr ?mf c\<close> using hc by (simp add: hr_def)
    have pc: \<open>pending @ (join_lines_crlf Ls @ crlf_s) = hr\<close> by (simp add: h(8) hr_def join_lines_crlf_append)
    note hd = fin(7)
    have tr: \<open>netty_ds_trailer st' = None\<close> by (rule frame(1))
    from hd consider
      (a) \<open>netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding \<noteq> []\<close> \<open>netty_ds_state st' = Netty_read_chunk_size\<close> \<open>out = [Netty_http_request_object ?mf]\<close>
    | (b) \<open>netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding = []\<close> \<open>0 < c\<close> \<open>netty_ds_state st' = Netty_read_fixed_length_content\<close>
        \<open>netty_ds_chunk_size st' = c\<close> \<open>out = [Netty_http_request_object ?mf]\<close>
    | (c3) \<open>netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding = []\<close> \<open>c = 0 \<or> c = - 1\<close> \<open>netty_ds_state st' = Netty_skip_initial_line_chars\<close>
        \<open>out = [Netty_http_request_object ?mf, netty_empty_last_content]\<close> by blast
    then show ?thesis
    proof cases
      case a
      note t = a
      have nm: \<open>netty_ds_name st' = None\<close> using frame(2) fin(6) t(2) by simp
      have p1: \<open>soundness_pending_chunk_size st' hr (pending_objs @ out)\<close> unfolding soundness_pending_chunk_size_def soundness_head_context_te_def soundness_no_name_or_trailer_def
        by (intro conjI exI[of _ hr] exI[of _ ?mf] exI[of _ c] exI[of _ \<open>[]\<close>])
           (use hc' t h(2) nm tr in \<open>simp_all add: soundness_chunks_encoding_def soundness_chunks_data_def soundness_body_outputs_def\<close>)
      have \<open>soundness_pending_invariant st' (pending @ (join_lines_crlf Ls @ crlf_s)) (pending_objs @ out)\<close> unfolding soundness_pending_invariant_def using t(2) p1 pc by simp
      then show ?thesis using fin(1,5) unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ \<open>join_lines_crlf Ls @ crlf_s\<close>] exI[of _ inp']) simp
    next
      case b
      note t = b
      have nm: \<open>netty_ds_name st' = None\<close> using frame(2) fin(6) t(3) by simp
      have p1: \<open>soundness_pending_fixed st' hr (pending_objs @ out)\<close> unfolding soundness_pending_fixed_def soundness_head_context_te_def soundness_no_name_or_trailer_def
        by (intro conjI exI[of _ hr] exI[of _ ?mf] exI[of _ c] exI[of _ \<open>[]\<close>])
           (use hc' t h(2) nm tr in \<open>simp_all add: soundness_body_outputs_def\<close>)
      have \<open>soundness_pending_invariant st' (pending @ (join_lines_crlf Ls @ crlf_s)) (pending_objs @ out)\<close> unfolding soundness_pending_invariant_def using t(3) p1 pc by simp
      then show ?thesis using fin(1,5) unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ \<open>join_lines_crlf Ls @ crlf_s\<close>] exI[of _ inp']) simp
    next
      case c3
      note t = c3
      have cond: \<open>if c = - 1 then ([]::octet list) = [] else length ([]::octet list) = nat c\<close> using t(2) by auto
      have te: \<open>netty_headers_get_all (netty_req_headers ?mf) netty_header_name_transfer_encoding = []\<close> using t(1) by simp
      from soundness_head_context_matches_length[OF hc' te cond]
      obtain req where
        cm: \<open>soundness_closed_message (hr @ []) req\<close>
        and mm: \<open>message_matches \<lparr> dm_head = ?mf, dm_data = [], dm_trailers = [], dm_last = Some Netty_decoder_success \<rparr> req\<close> by blast
      have ob: \<open>pending_objs @ out = soundness_body_outputs ?mf [] @ [Netty_last_http_content_object [] [] Netty_decoder_success]\<close> using t(4) h(2) by (simp add: soundness_body_outputs_def netty_empty_last_content_def)
      have nm: \<open>netty_ds_name st' = None\<close> using frame(2) fin(6) t(3) by simp
      have pi0: \<open>soundness_pending_invariant st' [] []\<close>
        unfolding soundness_pending_invariant_def soundness_pending_initial_def soundness_no_name_or_trailer_def using t(3) nm tr fin(6) by (auto intro: exI[of _ 0])
      have gm: \<open>list_all2 message_matches (group_objects (pending_objs @ out)) [req]\<close>
        by (simp only: ob group_body_outs_last) (simp add: mm)
      have co: \<open>soundness_closed_outputs (pending_objs @ out)\<close> using ob by (simp add: soundness_closed_outputs_def soundness_is_last_object_def)
      have ho: \<open>soundness_head_ok (pending_objs @ out)\<close> using ob by (simp add: soundness_head_ok_def soundness_body_outputs_def)
      show ?thesis unfolding soundness_step_result_def soundness_step_finishes_def
        apply (rule disjI2, rule exI[of _ \<open>join_lines_crlf Ls @ crlf_s\<close>], rule exI[of _ inp'], rule exI[of _ req])
        using fin(1,5) cm pi0 pc gm co ho by simp
    qed
  qed
qed

end
