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
  \<^enum> the framing decision (Content-Length, Transfer-Encoding, next state) is the one described in @{const framing_decision} (Section 3 of @{text Framing_Stage}).
  Section 1 shows that nothing but the headers of the message is ever edited by this stage.
\<close>

section \<open>1. Only the headers of the message change\<close>

definition only_headers_changed :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>only_headers_changed st st' \<longleftrightarrow>
    (\<exists>h. netty_ds_message st' = (case netty_ds_message st of Some m \<Rightarrow> Some (m\<lparr> netty_req_headers := h \<rparr>) | None \<Rightarrow> None))\<close>

lemma only_headers_changed_refl: \<open>only_headers_changed st st\<close>
proof (cases \<open>netty_ds_message st\<close>)
  case None then show ?thesis unfolding only_headers_changed_def by (intro exI[of _ \<open>[]\<close>]) simp
next
  case (Some m) then show ?thesis unfolding only_headers_changed_def by (intro exI[of _ \<open>netty_req_headers m\<close>]) simp
qed

lemma only_headers_changed_trans: \<open>only_headers_changed a b \<Longrightarrow> only_headers_changed b c \<Longrightarrow> only_headers_changed a c\<close>
proof -
  assume ab: \<open>only_headers_changed a b\<close> and bc: \<open>only_headers_changed b c\<close>
  from ab obtain h1 where h1: \<open>netty_ds_message b = (case netty_ds_message a of Some m \<Rightarrow> Some (m\<lparr> netty_req_headers := h1 \<rparr>) | None \<Rightarrow> None)\<close>
    unfolding only_headers_changed_def by blast
  from bc obtain h2 where h2: \<open>netty_ds_message c = (case netty_ds_message b of Some m \<Rightarrow> Some (m\<lparr> netty_req_headers := h2 \<rparr>) | None \<Rightarrow> None)\<close>
    unfolding only_headers_changed_def by blast
  show ?thesis unfolding only_headers_changed_def
    by (intro exI[of _ h2]) (cases \<open>netty_ds_message a\<close>; simp add: h1 h2)
qed

lemma only_headers_changed_message_same:
  assumes m: \<open>netty_ds_message st' = netty_ds_message st\<close>
  shows \<open>only_headers_changed st st'\<close>
proof (cases \<open>netty_ds_message st\<close>)
  case None then show ?thesis unfolding only_headers_changed_def by (intro exI[of _ \<open>[]\<close>]) (simp add: m)
next
  case (Some x) then show ?thesis unfolding only_headers_changed_def by (intro exI[of _ \<open>netty_req_headers x\<close>]) (simp add: m)
qed

lemma add_pending_only_headers:
  assumes \<open>netty_add_pending_header st = Netty_st_ok st1\<close>
  shows \<open>only_headers_changed st st1\<close>
proof (cases \<open>netty_ds_name st\<close>)
  case None with assms show ?thesis by (simp add: netty_add_pending_header_def only_headers_changed_refl)
next
  case (Some n)
  with assms obtain h where \<open>st1 = netty_ds_set_headers st h\<close>
    by (auto simp: netty_add_pending_header_def split: netty_result.splits)
  then show ?thesis
    unfolding only_headers_changed_def netty_ds_set_headers_def by (intro exI[of _ h]) simp
qed

lemma handle_line_only_headers:
  assumes \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close>
  shows \<open>only_headers_changed st st1\<close>
proof -
  from assms have h: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_handle_line_checked_def split: if_splits)
  show ?thesis
  proof (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
    case True
    with h have \<open>netty_ds_message st1 = netty_ds_message st\<close> by (auto simp: netty_read_headers_handle_line_def)
    then show ?thesis by (rule only_headers_changed_message_same)
  next
    case False
    with h obtain s0 where p: \<open>netty_add_pending_header st = Netty_st_ok s0\<close>
      by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_handle_line_def netty_st_bind_def)
    from h False p have \<open>netty_ds_message st1 = netty_ds_message s0\<close>
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def split: netty_result.splits prod.splits)
    then show ?thesis using only_headers_changed_trans[OF add_pending_only_headers[OF p]] only_headers_changed_message_same by blast
  qed
qed

lemma parser_step_only_headers:
  assumes \<open>netty_header_parser_step config st = (st2, po)\<close>
  shows \<open>only_headers_changed st st2\<close>
  using assms by (intro only_headers_changed_message_same) (auto simp: netty_header_parser_step_def Let_def)

lemma finish_only_headers:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_read_headers_finish fixes config st = Netty_st_ok st1\<close>
  shows \<open>only_headers_changed st st1\<close>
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
    by (simp add: fin_same_def s0'_def)
  then show ?thesis using add_pending_only_headers[OF p] only_headers_changed_trans only_headers_changed_message_same by blast
qed

lemma read_headers_loop_only_headers:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_read_headers_loop fixes config fuel st line = (st', Netty_headers_next ns)\<close>
  shows \<open>only_headers_changed st st'\<close>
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
    from Suc.IH[OF loop] have \<open>only_headers_changed st2 st'\<close> .
    then show ?thesis
      using only_headers_changed_trans[OF handle_line_only_headers[OF h] only_headers_changed_trans[OF parser_step_only_headers[OF ps]]]
      by blast
  qed
qed

section \<open>2. The head of the message\<close>

theorem read_headers_sound:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_fix_websocket_content_length fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>netty_fix_connect_with_body fixes\<close>
    \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>hs_inv st []\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    \<open>netty_read_headers fixes config st = (st', Netty_headers_next ns)\<close>
  shows \<open>\<exists>Ls inp' fs. inp = lines_crlf Ls @ crlf_s @ inp' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and>
      netty_ds_buffer st' = map netty_byte_of_octet inp' \<and> list_all2 parses_field_line (foldl fold_step [] Ls) fs \<and>
      netty_ds_headers st' = hs_headers_of fs \<and> netty_ds_message st' \<noteq> None \<and> ns = netty_ds_state st' \<and>
      framing_decision fixes st' \<and> only_headers_changed st st'\<close>
proof -
  obtain st1 po where ps: \<open>netty_header_parser_step config st = (st1, po)\<close> by fastforce
  from assms(10) ps obtain l1 where po: \<open>po = Netty_parse_line l1\<close>
    and loop: \<open>netty_read_headers_loop fixes config (length (netty_ds_buffer st1) + 1) st1 l1 = (st', Netty_headers_next ns)\<close>
    by (cases po) (auto simp: netty_read_headers_def split: netty_parse_outcome.splits)
  from parser_step_line[OF assms(7,9) ps[unfolded po]]
  obtain l inp1 where
    l: \<open>inp = l @ crlf_s @ inp1\<close> \<open>l1 = map netty_byte_of_octet l\<close> \<open>lf_octet \<notin> set l\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp1\<close> by blast
  have inv1: \<open>hs_inv st1 []\<close> by (rule hs_inv_parser_step[OF assms(8) ps])
  from header_loop_sound[OF assms(1,7) inv1 l(4) l(2) loop]
  obtain Ls stE inp'' accE where
    hl: \<open>netty_read_headers_finish fixes config stE = Netty_st_ok st'\<close> \<open>ns = netty_ds_state st'\<close> \<open>hs_inv stE accE\<close>
    \<open>netty_ds_buffer stE = map netty_byte_of_octet inp''\<close>
    \<open>l = [] \<and> Ls = [] \<and> inp'' = inp1 \<and> accE = [] \<or>
     l \<noteq> [] \<and> inp1 = lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl fold_step [] (l # Ls)\<close>
    by blast
  from framing_sound[OF assms(5,6,2,3,4) hl(3,1)] obtain fs where fr:
    \<open>list_all2 parses_field_line accE fs\<close> \<open>netty_ds_headers st' = hs_headers_of fs\<close> \<open>netty_ds_message st' \<noteq> None\<close>
    \<open>netty_ds_buffer st' = netty_ds_buffer stE\<close> \<open>framing_decision fixes st'\<close> by blast
  have oh: \<open>only_headers_changed st st'\<close>
    using only_headers_changed_trans[OF parser_step_only_headers[OF ps] read_headers_loop_only_headers[OF assms(5,6) loop]] .
  from hl(5) show ?thesis
  proof
    assume a: \<open>l = [] \<and> Ls = [] \<and> inp'' = inp1 \<and> accE = []\<close>
    then show ?thesis using l fr hl(2,4) oh by (intro exI[of _ \<open>[]\<close>] exI[of _ inp''] exI[of _ fs]) (simp add: lines_crlf_def)
  next
    assume a: \<open>l \<noteq> [] \<and> inp1 = lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl fold_step [] (l # Ls)\<close>
    then show ?thesis using a l fr hl(2,4) oh
      by (intro exI[of _ \<open>l # Ls\<close>] exI[of _ inp''] exI[of _ fs]) (auto simp: lines_crlf_def)
  qed
qed

end

