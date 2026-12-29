theory Head_Cases2
  imports Head_Cases
begin

section \<open>Overview\<close>

text \<open>
  Stage READ_HEADER for any lines read before: @{text decode_read_header_cases} generalises @{text decode_read_header_sound} (Read_Header_Stage) to a state that already holds the lines @{text acc}
  of a head whose reading was cut by the end of a read. Three outcomes: the head is still incomplete (nothing is emitted, the lines read so far are folded in), the head fails
  (one failure object, BAD_MESSAGE), or the head is complete (the same shape as in @{text decode_read_header_sound}, with the profile's folding of all the lines).
\<close>

theorem decode_read_header_cases:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_fix_websocket_content_length fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>netty_fix_connect_with_body fixes\<close>
    \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_config_chunked_supported config\<close>
    \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_ds_message st = Some m0\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    \<open>netty_decode_read_header fixes config st = (st', out)\<close>
  shows \<open>(out = [] \<and> (\<exists>Ls inp'. inp = join_lines_crlf Ls @ inp' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
        netty_ds_buffer st' = map netty_byte_of_octet inp' \<and> soundness_header_stage_invariant st' (foldl obs_fold_step acc Ls) \<and> netty_ds_state st' = netty_ds_state st \<and> soundness_only_headers_changed st st')) \<or>
    (\<exists>m ex. out = [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure ex \<rparr>)] \<and> netty_ds_state st' = Netty_bad_message \<and>
        netty_ds_buffer st' = []) \<or>
    (\<exists>Ls inp' fs c. let mf = m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>; H = soundness_header_stage_headers fs in
      inp = join_lines_crlf Ls @ crlf_s @ inp' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
      list_all2 parses_field_line (foldl obs_fold_step acc Ls) fs \<and> soundness_decoded_head_framing fixes mf H c \<and>
      netty_ds_buffer st' = map netty_byte_of_octet inp' \<and> netty_ds_message st' = None \<and>
      ((netty_headers_get_all H netty_header_name_transfer_encoding \<noteq> [] \<and> netty_ds_state st' = Netty_read_chunk_size \<and>
          out = [Netty_http_request_object mf]) \<or>
       (netty_headers_get_all H netty_header_name_transfer_encoding = [] \<and> 0 < c \<and> netty_ds_state st' = Netty_read_fixed_length_content \<and>
          netty_ds_chunk_size st' = c \<and> out = [Netty_http_request_object mf]) \<or>
       (netty_headers_get_all H netty_header_name_transfer_encoding = [] \<and> (c = 0 \<or> c = - 1) \<and>
          netty_ds_state st' = Netty_skip_initial_line_chars \<and> out = [Netty_http_request_object mf, netty_empty_last_content])))\<close>
proof (cases \<open>netty_read_headers fixes config st\<close>)
  case (Pair st1 r)
  show ?thesis
  proof (cases r)
    case Netty_headers_incomplete
    from read_headers_incomplete[OF assms(1) assms(8) assms(9) assms(11)] Pair Netty_headers_incomplete
    obtain Ls inp'' where
      \<open>inp = join_lines_crlf Ls @ inp''\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp''\<close>
      \<open>soundness_header_stage_invariant st1 (foldl obs_fold_step acc Ls)\<close> \<open>netty_ds_state st1 = netty_ds_state st\<close> \<open>soundness_only_headers_changed st st1\<close> by blast
    moreover from assms(12) Pair Netty_headers_incomplete have \<open>st' = st1\<close> \<open>out = []\<close> by (simp_all add: netty_decode_read_header_def)
    ultimately show ?thesis by blast
  next
    case (Netty_headers_throws ex)
    with assms(12) Pair show ?thesis
      by (auto simp: netty_decode_read_header_def netty_invalid_message_def Let_def split: option.splits)
  next
    case (Netty_headers_next ns)
    from read_headers_next_acc[OF assms(1,2,3,4,5,6,8,9,11)] Pair Netty_headers_next
    obtain Ls inp' fs where
      rs: \<open>inp = join_lines_crlf Ls @ crlf_s @ inp'\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
        \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp'\<close> \<open>list_all2 parses_field_line (foldl obs_fold_step acc Ls) fs\<close>
        \<open>netty_ds_headers st1 = soundness_header_stage_headers fs\<close> \<open>netty_ds_message st1 \<noteq> None\<close> \<open>ns = netty_ds_state st1\<close>
        \<open>soundness_framing_decision fixes st1\<close> \<open>soundness_only_headers_changed st st1\<close> by blast
    from rs(9) assms(10) obtain h where m1: \<open>netty_ds_message st1 = Some (m0\<lparr> netty_req_headers := h \<rparr>)\<close>
      unfolding soundness_only_headers_changed_def by auto
    with rs(5) have hh: \<open>h = soundness_header_stage_headers fs\<close> by (simp add: netty_ds_headers_def)
    from soundness_framing_decision_decoded_head_framing[OF rs(8) m1] m1 hh rs(5)
    have hf: \<open>soundness_decoded_head_framing fixes (m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>) (soundness_header_stage_headers fs) (netty_ds_content_length st1)\<close>
      by (simp add: netty_ds_headers_def)
    let ?c = \<open>netty_ds_content_length st1\<close>
    let ?H = \<open>soundness_header_stage_headers fs\<close>
    have st2: \<open>st1\<lparr> netty_ds_state := ns \<rparr> = st1\<close> using rs(7) by simp
    have dec: \<open>netty_decode_read_header fixes config st =
        (let st2 = st1\<lparr> netty_ds_state := ns \<rparr> in if ns = Netty_read_chunk_size then netty_add_current_message st2
          else if ?c = 0 \<or> ?c = - 1 then (case netty_add_current_message st2 of (st3, out) \<Rightarrow> (netty_reset_now st3, out @ [netty_empty_last_content]))
          else (case netty_add_current_message st2 of (st3, out) \<Rightarrow> (if ns = Netty_read_fixed_length_content then (st3\<lparr> netty_ds_chunk_size := netty_ds_content_length st3 \<rparr>, out) else (st3, out))))\<close>
    proof -
      from rs(8) have \<open>ns \<noteq> Netty_skip_control_chars\<close> using rs(7) by (auto simp: soundness_framing_decision_def Let_def split: if_splits)
      with Pair Netty_headers_next assms(7) show ?thesis
        by (simp add: netty_decode_read_header_def netty_is_decoding_request_def Let_def)
    qed
    have dec': \<open>netty_decode_read_header fixes config st =
        (if ns = Netty_read_chunk_size then netty_add_current_message st1
          else if ?c = 0 \<or> ?c = - 1 then (case netty_add_current_message st1 of (st3, out) \<Rightarrow> (netty_reset_now st3, out @ [netty_empty_last_content]))
          else (case netty_add_current_message st1 of (st3, out) \<Rightarrow> (if ns = Netty_read_fixed_length_content then (st3\<lparr> netty_ds_chunk_size := netty_ds_content_length st3 \<rparr>, out) else (st3, out))))\<close>
      by (simp only: dec Let_def st2)
    have fdu: \<open>(TEs = [] \<and> (if 0 \<le> ?c then ns = Netty_read_fixed_length_content else ns = Netty_read_variable_length_content)) \<or> (TEs \<noteq> [] \<and> ns = Netty_read_chunk_size)\<close>
      if \<open>TEs = netty_headers_get_all (netty_ds_headers st1) netty_header_name_transfer_encoding\<close> for TEs
      using rs(8) rs(7) that by (auto simp: soundness_framing_decision_def Let_def split: if_splits)
    have hfs: \<open>netty_headers_get_all (netty_ds_headers st1) netty_header_name_transfer_encoding = netty_headers_get_all ?H netty_header_name_transfer_encoding\<close>
      using rs(5) by simp
    have cl: \<open>netty_headers_get_all ?H netty_header_name_transfer_encoding = [] \<Longrightarrow> 0 \<le> ?c \<or> ?c = - 1\<close>
      using rs(8) hf hfs unfolding soundness_framing_decision_def soundness_decoded_head_framing_def Let_def by (auto split: if_splits)
    have add: \<open>netty_add_current_message st1 = (st1\<lparr> netty_ds_message := None \<rparr>, [Netty_http_request_object (m0\<lparr> netty_req_headers := ?H \<rparr>)])\<close>
      using m1 hh by (simp add: netty_add_current_message_def)
    note common = rs(1,2,4) hf
    have bufst: \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp'\<close> by (rule rs(3))
    consider (ch) \<open>netty_headers_get_all ?H netty_header_name_transfer_encoding \<noteq> []\<close> \<open>ns = Netty_read_chunk_size\<close>
      | (fx) \<open>netty_headers_get_all ?H netty_header_name_transfer_encoding = []\<close> \<open>0 \<le> ?c\<close> \<open>ns = Netty_read_fixed_length_content\<close>
      | (va) \<open>netty_headers_get_all ?H netty_header_name_transfer_encoding = []\<close> \<open>\<not> 0 \<le> ?c\<close> \<open>ns = Netty_read_variable_length_content\<close>
      using fdu[OF refl] hfs by (cases \<open>0 \<le> ?c\<close>; auto)
    then show ?thesis
    proof cases
      case ch
      with dec' assms(12) add Pair show ?thesis
        by (intro disjI2 disjI2 exI[of _ Ls] exI[of _ inp'] exI[of _ fs] exI[of _ ?c]) (simp add: common bufst Let_def rs(7) ch)
    next
      case fx
      show ?thesis
      proof (cases \<open>?c = 0\<close>)
        case True
        from hf True have hf': \<open>soundness_decoded_head_framing fixes (m0\<lparr> netty_req_headers := ?H \<rparr>) ?H 0\<close> by simp
        with dec' assms(12) add fx show ?thesis
          by (intro disjI2 disjI2 exI[of _ Ls] exI[of _ inp'] exI[of _ fs] exI[of _ ?c])
             (simp add: common bufst Let_def rs(7) fx True hf' netty_reset_now_def netty_clear_content_length_def)
      next
        case False
        with fx have pos: \<open>0 < ?c\<close> by simp
        from False have ne: \<open>\<not> (?c = 0 \<or> ?c = - 1)\<close> using pos by simp
        with dec' assms(12) add fx show ?thesis
          by (intro disjI2 disjI2 exI[of _ Ls] exI[of _ inp'] exI[of _ fs] exI[of _ ?c])
             (simp add: common bufst Let_def rs(7) fx pos ne)
      qed
    next
      case va
      with cl have c: \<open>?c = - 1\<close> by auto
      from hf c have hf': \<open>soundness_decoded_head_framing fixes (m0\<lparr> netty_req_headers := ?H \<rparr>) ?H (- 1)\<close> by simp
      with dec' assms(12) add va show ?thesis
        by (intro disjI2 disjI2 exI[of _ Ls] exI[of _ inp'] exI[of _ fs] exI[of _ ?c])
           (simp add: common bufst Let_def rs(7) va c hf' netty_reset_now_def netty_clear_content_length_def)
    qed
  qed
qed

end
