theory Head_Closing
  imports Soundness_Defs
begin

section \<open>Overview\<close>

text \<open>
  The one place where the decoder's view of a request meets the profile's. @{text closed_of_head}: if the decoder has read a head (leading empty lines, the request line, the
  field lines, the empty line) that is accepted line by line, with the framing decision @{const soundness_decoded_head_framing} it took, and the body octets that follow have the
  length or shape that decision asks for, then the whole octets are a @{const soundness_closed_message}: the profile reads exactly the request made of the three request-line words,
  the field lines and that body.
  Everything the decoder checked on the way (Section 2 of the profile, the framing selection of RFC 9112 section 6.3) is used through @{thm soundness_framing_bridge_profile_framing} and
  @{thm profile_complete_of_head}.
\<close>

definition soundness_body_shape :: \<open>(octet list \<times> octet list) list \<Rightarrow> int \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>soundness_body_shape fs c B \<longleftrightarrow>
    (if netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding \<noteq> []
     then (\<exists>content trailer. chunked_body_decodes B content trailer) \<and> chunk_sizes_bounded B
     else if c = - 1 then B = [] else length B = nat c)\<close>

lemma closed_of_head:
  fixes w0 w1 w2 l Ls fs B k c m fx
  assumes \<open>netty_fix_quoted_transfer_coding fx\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fx\<close>
    \<open>soundness_request_line_ok l w0 w1 w2\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
    \<open>list_all2 parses_field_line (foldl obs_fold_step [] Ls) fs\<close>
    \<open>soundness_decoded_head_framing fx m (soundness_header_stage_headers fs) c\<close>
    \<open>netty_hv_identity (netty_rl_version (netty_req_line m)) = Netty_http_1_1_constant \<Longrightarrow> w2 = ''HTTP/1.1''\<close>
    \<open>netty_rl_method (netty_req_line m) = w0\<close>
    \<open>soundness_body_shape fs c B\<close>
  shows \<open>soundness_closed_message (repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B)
      \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<and>
    (if netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding \<noteq> []
     then body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> = Chunked_framing
     else body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<noteq> Chunked_framing)\<close>
proof -
  define req where \<open>req = \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr>\<close>
  have fv: \<open>\<forall>nv \<in> set (req_fields req). snd nv \<in> lang field_value\<close>
  proof -
    have \<open>\<forall>nv \<in> set fs. snd nv \<in> lang field_value\<close>
    proof
      fix nv assume \<open>nv \<in> set fs\<close>
      then obtain i where i: \<open>i < length fs\<close> \<open>nv = fs ! i\<close> by (auto simp: in_set_conv_nth)
      from assms(5) i(1) have \<open>parses_field_line (foldl obs_fold_step [] Ls ! i) (fs ! i)\<close> by (simp add: list_all2_conv_all_nth)
      then show \<open>snd nv \<in> lang field_value\<close> using i(2) by (auto simp: parses_field_line_def)
    qed
    then show ?thesis by (simp add: req_def)
  qed
  have nocl: \<open>\<not> CL_list_of_equal_values es_profile_config\<close> by (simp add: es_profile_config_def)
  have fb: \<open>\<not> pred_R9112_6_3_02 es_profile_config req \<and> \<not> pred_R9112_6_1_12 es_profile_config req \<and> \<not> pred_R9112_6_3_04 es_profile_config req \<and>
      \<not> pred_R9112_6_3_05 es_profile_config req \<and> \<not> pred_R9112_7_1_04 es_profile_config req
      \<and> length (filter (\<lambda>m. ci_equal (coding_name m) ''chunked'') (te_codings req)) \<le> 1
      \<and> (if field_values req ''Transfer-Encoding'' \<noteq> [] then body_framing es_profile_config req = Chunked_framing
         else if c = - 1 then body_framing es_profile_config req = No_body
         else body_framing es_profile_config req = Content_length (nat c) \<and> c < 2 ^ 63)
      \<and> (req_method req = ''CONNECT'' \<longrightarrow> \<not> declares_content es_profile_config req)\<close>
    by (rule soundness_framing_bridge_profile_framing[OF assms(1,2) nocl fv, of m c]) (use assms(6-8) in \<open>simp_all add: req_def\<close>)
  have te: \<open>field_values req ''Transfer-Encoding'' = netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding\<close>
    by (simp add: soundness_framing_bridge_transfer_encoding_values field_values_def req_def)
  have ver: \<open>w2 = ''HTTP/1.0'' \<or> w2 = ''HTTP/1.1''\<close> using assms(3) by (simp add: soundness_request_line_ok_def)
  have rq: \<open>es_profile_request_ok req\<close> and bc: \<open>body_complete (body_framing es_profile_config req) B\<close>
  proof -
    from assms(9) have bs: \<open>soundness_body_shape fs c B\<close> .
    show \<open>es_profile_request_ok req\<close> and \<open>body_complete (body_framing es_profile_config req) B\<close>
      using fb bs ver te unfolding soundness_body_shape_def es_profile_request_ok_def body_complete_def
      by (auto simp: req_def split: if_splits body_length.splits)
  qed
  have n7102: \<open>\<not> pred_R9112_7_1_02 es_profile_config req\<close>
  proof (cases \<open>field_values req ''Transfer-Encoding'' = []\<close>)
    case True
    then show ?thesis by (simp add: pred_R9112_7_1_02_def chunked_is_final_def te_codings_def)
  next
    case False
    with assms(9) te have \<open>\<exists>content trailer. chunked_body_decodes B content trailer\<close> by (simp add: soundness_body_shape_def)
    then show ?thesis by (auto simp: pred_R9112_7_1_02_def chunk_framing_ok_iff req_def intro: exI[of _ B] exI[of _ \<open>[]\<close>])
  qed
  have pc: \<open>profile_complete (repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B)\<close>
  proof -
    from assms(3) have r1: \<open>l \<noteq> []\<close> and r2: \<open>\<not> netty_iso_control (hd l)\<close> and r3: \<open>\<not> netty_control_or_whitespace (last l)\<close>
      and r4: \<open>lf_octet \<notin> set l\<close> and r5: \<open>split_words_acc [] l = [w0, w1, w2]\<close> and r6: \<open>w0 \<in> lang method\<close> and r7: \<open>w1 \<in> lang request_target\<close>
      and r8: \<open>w2 \<in> lang HTTP_version\<close>
      by (simp_all add: soundness_request_line_ok_def)
    note f = fb[unfolded req_def]
    show ?thesis
      using profile_complete_of_head[OF r1 r2 r3 r4 assms(4) r5 r6 r7 r8 assms(5)
          conjunct1[OF f] conjunct1[OF conjunct2[OF conjunct2[OF f]]] conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF f]]]]
          n7102[unfolded req_def] conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF f]]]]] bc[unfolded req_def] rq[unfolded req_def]]
        by blast
  qed
  have hl: \<open>head_lines (lenient es_profile_config) (repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B) = Some (l # Ls, B)\<close>
  proof -
    have k: \<open>octet_code cr_octet = 13\<close> \<open>octet_code lf_octet = 10\<close> by eval+
    from assms(3) have \<open>l \<noteq> []\<close> \<open>\<not> netty_iso_control (hd l)\<close> \<open>lf_octet \<notin> set l\<close> by (simp_all add: soundness_request_line_ok_def)
    then have \<open>hd l \<noteq> cr_octet\<close> \<open>hd l \<noteq> lf_octet\<close> using k unfolding netty_iso_control_def by auto
    then show ?thesis by (rule head_lines_built[OF \<open>l \<noteq> []\<close> _ _ \<open>lf_octet \<notin> set l\<close> assms(4)])
  qed
  have pr: \<open>parses_request (normalise (lenient es_profile_config) (repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls @ crlf_s @ B)) req\<close>
    unfolding normalise_built[OF hl] req_def
    by (rule parses_request_built) (use assms(3,5) in \<open>simp_all add: soundness_request_line_ok_def\<close>)
  have framing: \<open>if netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding \<noteq> []
     then body_framing es_profile_config req = Chunked_framing else body_framing es_profile_config req \<noteq> Chunked_framing\<close>
    using fb te by (auto split: if_splits)
  show ?thesis
    unfolding soundness_closed_message_def req_def[symmetric]
    using expected_outcome_of_complete[OF pc pr] framing by (simp add: req_def[symmetric])
qed

end
