theory Read_Header_Stage
  imports Framing_Stage
begin

section \<open>Stage READ_HEADER: soundness of the message head (HttpObjectDecoder.decode, case READ_HEADER)\<close>

text \<open>
  Overview, top-down. @{text read_headers_sound}: when @{const netty_read_headers} hands the head on, entered with the state that follows the request line
  (message with no headers, nothing pending) and the buffer @{text inp}, then
  \<^enum> the input is @{text \<open>L1 CRLF ... Ln CRLF CRLF inp'\<close>} where every @{text Li} is non-empty and has no LF (the lines are cut at the first CRLF, as the
    profile's @{const head_lines} does), the remaining buffer is @{text inp'};
  \<^enum> the message is the one that was there, with the headers of the folded lines, each a profile field line (Section 2 of @{text Header_Stage});
  \<^enum> the framing decision (Content-Length, Transfer-Encoding, next state) is the one described in @{const soundness_framing_decision} (Section 3 of @{text Framing_Stage}).
  Section 1 shows that nothing but the headers of the message is ever edited by this stage.
\<close>

section \<open>1. Only the headers of the message change\<close>

definition soundness_only_headers_changed :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>soundness_only_headers_changed st st' \<longleftrightarrow>
    (\<exists>h. netty_ds_message st' = (case netty_ds_message st of Some m \<Rightarrow> Some (m\<lparr> netty_req_headers := h \<rparr>) | None \<Rightarrow> None))\<close>

lemma soundness_only_headers_changed_refl: \<open>soundness_only_headers_changed st st\<close>
proof (cases \<open>netty_ds_message st\<close>)
  case None then show ?thesis unfolding soundness_only_headers_changed_def by (intro exI[of _ \<open>[]\<close>]) simp
next
  case (Some m) then show ?thesis unfolding soundness_only_headers_changed_def by (intro exI[of _ \<open>netty_req_headers m\<close>]) simp
qed

lemma soundness_only_headers_changed_trans: \<open>soundness_only_headers_changed a b \<Longrightarrow> soundness_only_headers_changed b c \<Longrightarrow> soundness_only_headers_changed a c\<close>
proof -
  assume ab: \<open>soundness_only_headers_changed a b\<close> and bc: \<open>soundness_only_headers_changed b c\<close>
  from ab obtain h1 where h1: \<open>netty_ds_message b = (case netty_ds_message a of Some m \<Rightarrow> Some (m\<lparr> netty_req_headers := h1 \<rparr>) | None \<Rightarrow> None)\<close>
    unfolding soundness_only_headers_changed_def by blast
  from bc obtain h2 where h2: \<open>netty_ds_message c = (case netty_ds_message b of Some m \<Rightarrow> Some (m\<lparr> netty_req_headers := h2 \<rparr>) | None \<Rightarrow> None)\<close>
    unfolding soundness_only_headers_changed_def by blast
  show ?thesis unfolding soundness_only_headers_changed_def
    by (intro exI[of _ h2]) (cases \<open>netty_ds_message a\<close>; simp add: h1 h2)
qed

lemma soundness_only_headers_changed_message_same:
  assumes m: \<open>netty_ds_message st' = netty_ds_message st\<close>
  shows \<open>soundness_only_headers_changed st st'\<close>
proof (cases \<open>netty_ds_message st\<close>)
  case None then show ?thesis unfolding soundness_only_headers_changed_def by (intro exI[of _ \<open>[]\<close>]) (simp add: m)
next
  case (Some x) then show ?thesis unfolding soundness_only_headers_changed_def by (intro exI[of _ \<open>netty_req_headers x\<close>]) (simp add: m)
qed

lemma add_pending_only_headers:
  assumes \<open>netty_add_pending_header st = Netty_st_ok st1\<close>
  shows \<open>soundness_only_headers_changed st st1\<close>
proof (cases \<open>netty_ds_name st\<close>)
  case None with assms show ?thesis by (simp add: netty_add_pending_header_def soundness_only_headers_changed_refl)
next
  case (Some n)
  with assms obtain h where \<open>st1 = netty_ds_set_headers st h\<close>
    by (auto simp: netty_add_pending_header_def split: netty_result.splits)
  then show ?thesis
    unfolding soundness_only_headers_changed_def netty_ds_set_headers_def by (intro exI[of _ h]) simp
qed

lemma handle_line_only_headers:
  assumes \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close>
  shows \<open>soundness_only_headers_changed st st1\<close>
proof -
  from assms have h: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_handle_line_checked_def split: if_splits)
  show ?thesis
  proof (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
    case True
    with h have \<open>netty_ds_message st1 = netty_ds_message st\<close> by (auto simp: netty_read_headers_handle_line_def)
    then show ?thesis by (rule soundness_only_headers_changed_message_same)
  next
    case False
    with h obtain s0 where p: \<open>netty_add_pending_header st = Netty_st_ok s0\<close>
      by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_handle_line_def netty_st_bind_def)
    from h False p have \<open>netty_ds_message st1 = netty_ds_message s0\<close>
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def split: netty_result.splits prod.splits)
    then show ?thesis using soundness_only_headers_changed_trans[OF add_pending_only_headers[OF p]] soundness_only_headers_changed_message_same by blast
  qed
qed

lemma parser_step_only_headers:
  assumes \<open>netty_header_parser_step config st = (st2, po)\<close>
  shows \<open>soundness_only_headers_changed st st2\<close>
  using assms by (intro soundness_only_headers_changed_message_same) (auto simp: netty_header_parser_step_def Let_def)

lemma finish_only_headers:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_read_headers_finish fixes config st = Netty_st_ok st1\<close>
  shows \<open>soundness_only_headers_changed st st1\<close>
proof -
  from assms(3) obtain s0 where p: \<open>netty_add_pending_header st = Netty_st_ok s0\<close>
    by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  define s0' where \<open>s0' = s0\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  from assms(3) p obtain s2 where c: \<open>netty_read_headers_content_length fixes config s0' = Netty_st_ok s2\<close>
    by (cases \<open>netty_read_headers_content_length fixes config s0'\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms(3) p c obtain s3 where t: \<open>netty_read_headers_transfer_encoding fixes config s2 = Netty_st_ok s3\<close>
    by (cases \<open>netty_read_headers_transfer_encoding fixes config s2\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms(3) p c t have k: \<open>netty_check_connect_without_body_assumed_fix_af_26 fixes s3 = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  have \<open>netty_ds_message st1 = netty_ds_message s0\<close>
    using content_length_step_same[OF assms(1) c] transfer_encoding_step_same[OF assms(2) t] connect_step_same[OF k]
    by (simp add: soundness_finish_same_def s0'_def)
  then show ?thesis using add_pending_only_headers[OF p] soundness_only_headers_changed_trans soundness_only_headers_changed_message_same by blast
qed

lemma read_headers_loop_only_headers:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_read_headers_loop fixes config fuel st line = (st', Netty_headers_next ns)\<close>
  shows \<open>soundness_only_headers_changed st st'\<close>
  using assms(3)
proof (induction fuel arbitrary: st line)
  case 0 then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>line = []\<close>)
    case True
    with Suc.prems obtain st1 where \<open>netty_read_headers_finish fixes config st = Netty_st_ok st1\<close> \<open>st' = st1\<close>
      by (auto split: netty_st_result.splits)
    then show ?thesis using finish_only_headers[OF assms(1,2)] by blast
  next
    case False
    with Suc.prems obtain st1 where h: \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close>
      by (cases \<open>netty_read_headers_handle_line_checked fixes st line\<close>) auto
    obtain st2 po where ps: \<open>netty_header_parser_step config st1 = (st2, po)\<close> by fastforce
    from Suc.prems False h ps obtain nl where po: \<open>po = Netty_parse_line nl\<close>
      and loop: \<open>netty_read_headers_loop fixes config fuel st2 nl = (st', Netty_headers_next ns)\<close>
      by (cases po) (auto simp: split: netty_parse_outcome.splits)
    from Suc.IH[OF loop] have \<open>soundness_only_headers_changed st2 st'\<close> .
    then show ?thesis
      using soundness_only_headers_changed_trans[OF handle_line_only_headers[OF h] soundness_only_headers_changed_trans[OF parser_step_only_headers[OF ps]]]
      by blast
  qed
qed

section \<open>2. The head of the message\<close>

theorem read_headers_sound:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_fix_websocket_content_length fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>netty_fix_connect_with_body fixes\<close>
    \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>soundness_header_stage_invariant st []\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    \<open>netty_read_headers fixes config st = (st', Netty_headers_next ns)\<close>
  shows \<open>\<exists>Ls inp' fs. inp = join_lines_crlf Ls @ crlf_s @ inp' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
      netty_ds_buffer st' = map netty_byte_of_octet inp' \<and> list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs \<and>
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
  have inv1: \<open>soundness_header_stage_invariant st1 []\<close> by (rule soundness_header_stage_invariant_parser_step[OF assms(8) ps])
  from header_loop_sound[OF assms(1,7) inv1 l(4) l(2) loop]
  obtain Ls stE inp'' accE where
    hl: \<open>netty_read_headers_finish fixes config stE = Netty_st_ok st'\<close> \<open>ns = netty_ds_state st'\<close> \<open>soundness_header_stage_invariant stE accE\<close>
    \<open>netty_ds_buffer stE = map netty_byte_of_octet inp''\<close>
    \<open>l = [] \<and> Ls = [] \<and> inp'' = inp1 \<and> accE = [] \<or>
     l \<noteq> [] \<and> inp1 = join_lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl obs_fold_step [] (l # Ls)\<close>
    by blast
  from framing_sound[OF assms(5,6,2,3,4) hl(3,1)] obtain fs where fr:
    \<open>list_all2 parses_field_line accE fs\<close> \<open>netty_ds_headers st' = soundness_header_stage_headers fs\<close> \<open>netty_ds_message st' \<noteq> None\<close>
    \<open>netty_ds_buffer st' = netty_ds_buffer stE\<close> \<open>soundness_framing_decision fixes st'\<close> by blast
  have oh: \<open>soundness_only_headers_changed st st'\<close>
    using soundness_only_headers_changed_trans[OF parser_step_only_headers[OF ps] read_headers_loop_only_headers[OF assms(5,6) loop]] .
  from hl(5) show ?thesis
  proof
    assume a: \<open>l = [] \<and> Ls = [] \<and> inp'' = inp1 \<and> accE = []\<close>
    then show ?thesis using l fr hl(2,4) oh by (intro exI[of _ \<open>[]\<close>] exI[of _ inp''] exI[of _ fs]) (simp add: join_lines_crlf_def)
  next
    assume a: \<open>l \<noteq> [] \<and> inp1 = join_lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl obs_fold_step [] (l # Ls)\<close>
    then show ?thesis using a l fr hl(2,4) oh
      by (intro exI[of _ \<open>l # Ls\<close>] exI[of _ inp''] exI[of _ fs]) (auto simp: join_lines_crlf_def)
  qed
qed

section \<open>3. Stage READ_HEADER: what the decoder emits\<close>

text \<open>
  @{text soundness_decoded_head_framing} is the framing decision as a property of the message and its header list alone (no decoder state): the Content-Length @{text c}
  is the single all-digit field or -1 without one, a Transfer-Encoding forces HTTP/1.1, no Content-Length and a final, exact @{text chunked}
  (AF-31), and a CONNECT request has no declared body (AF-26).
\<close>

definition soundness_decoded_head_framing :: \<open>netty_assumed_fixes \<Rightarrow> netty_http_request \<Rightarrow> netty_headers \<Rightarrow> int \<Rightarrow> bool\<close> where
  \<open>soundness_decoded_head_framing fixes m H c =
    (let TEs = netty_headers_get_all H netty_header_name_transfer_encoding;
         CLs = netty_headers_get_all H netty_header_name_content_length in
     ((CLs = [] \<and> c = - 1) \<or> (\<exists>f. CLs = [f] \<and> list_all netty_character_is_digit f \<and> netty_long_parse_long f = Netty_returns c \<and> 0 \<le> c) \<or> TEs \<noteq> []) \<and>
     (TEs = [] \<or> (netty_hv_identity (netty_rl_version (netty_req_line m)) = Netty_http_1_1_constant \<and> CLs = [] \<and>
        netty_is_transfer_encoding_chunked_in fixes H \<and> netty_is_last_transfer_encoding_chunked_in fixes TEs = Netty_returns True \<and>
        \<not> netty_te_has_chunked_parameters fixes TEs)) \<and>
     (netty_rl_method (netty_req_line m) = ''CONNECT'' \<longrightarrow> TEs = [] \<and> c \<le> 0))\<close>

lemma soundness_framing_decision_decoded_head_framing:
  \<open>soundness_framing_decision fixes st1 \<Longrightarrow> netty_ds_message st1 = Some m \<Longrightarrow> soundness_decoded_head_framing fixes m (netty_ds_headers st1) (netty_ds_content_length st1)\<close>
  by (auto simp: soundness_framing_decision_def soundness_decoded_head_framing_def soundness_is_http_1_1_def Let_def split: if_splits)

theorem decode_read_header_sound:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_fix_websocket_content_length fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>netty_fix_connect_with_body fixes\<close>
    \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_config_chunked_supported config\<close>
    \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>soundness_header_stage_invariant st []\<close> \<open>netty_ds_message st = Some m0\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    \<open>netty_decode_read_header fixes config st = (st', out)\<close>
  shows \<open>out = [] \<or>
    (\<exists>m ex. out = [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure ex \<rparr>)] \<and> netty_ds_state st' = Netty_bad_message \<and>
        netty_ds_buffer st' = []) \<or>
    (\<exists>Ls inp' fs c. let mf = m0\<lparr> netty_req_headers := soundness_header_stage_headers fs \<rparr>; H = soundness_header_stage_headers fs in
      inp = join_lines_crlf Ls @ crlf_s @ inp' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
      list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs \<and> soundness_decoded_head_framing fixes mf H c \<and>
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
    with assms(12) Pair show ?thesis by (simp add: netty_decode_read_header_def)
  next
    case (Netty_headers_throws ex)
    with assms(12) Pair show ?thesis
      by (auto simp: netty_decode_read_header_def netty_invalid_message_def Let_def split: option.splits)
  next
    case (Netty_headers_next ns)
    from read_headers_sound[OF assms(1,2,3,4,5,6,8,9,11)] Pair Netty_headers_next
    obtain Ls inp' fs where
      rs: \<open>inp = join_lines_crlf Ls @ crlf_s @ inp'\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
        \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp'\<close> \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close>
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

