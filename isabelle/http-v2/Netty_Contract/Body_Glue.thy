theory Body_Glue
  imports Head_Closing Body_Lines Header_Field
begin

section \<open>Overview\<close>

text \<open>
  What the body states need to know about the head. @{text head_ctx} packages the outcome of @{text closed_of_head} (Head_Closing) for the head octets @{text hr} (leading empty lines,
  request line, field lines, empty line) and the request object @{text mf} that the decoder emitted for them: whatever body of the shape the head asks for follows, the profile
  reads exactly one request from @{text hr} and that body, and @{text mf} carries the same method, target, version and field lines.
  Section 1 has the definition and how a head establishes it; section 2 how a finished body closes a message (@{text head_ctx_matches_length},
  @{text head_ctx_matches_chunked}): the grouped message (head, data, trailers, success) matches the profile request.
\<close>

section \<open>1. The head context\<close>

definition head_ctx :: \<open>octet list \<Rightarrow> netty_http_request \<Rightarrow> int \<Rightarrow> bool\<close> where
  \<open>head_ctx hr mf c \<longleftrightarrow>
    (\<exists>w0 w1 w2 fs.
      netty_req_result mf = Netty_decoder_success \<and> netty_rl_method (netty_req_line mf) = w0 \<and> netty_rl_uri (netty_req_line mf) = w1 \<and>
      netty_hv_text (netty_rl_version (netty_req_line mf)) = w2 \<and> netty_req_headers mf = hs_headers_of fs \<and>
      (\<forall>B. body_shape fs c B \<longrightarrow>
        closed_msg (hr @ B) \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<and>
        (if netty_headers_get_all (hs_headers_of fs) netty_header_name_transfer_encoding \<noteq> []
         then body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> = Chunked_framing
         else body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<noteq> Chunked_framing)))\<close>

lemma head_ctx_of_head:
  assumes \<open>netty_fix_quoted_transfer_coding fx\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fx\<close>
    \<open>rline_ok l w0 w1 w2\<close> \<open>\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x\<close>
    \<open>list_all2 parses_field_line (foldl fold_step [] Ls) fs\<close>
    \<open>decoded_head_framing fx mf (hs_headers_of fs) c\<close> \<open>rl_ok (netty_req_line mf) w0 w1 w2\<close>
    \<open>netty_req_result mf = Netty_decoder_success\<close> \<open>netty_req_headers mf = hs_headers_of fs\<close>
  shows \<open>head_ctx (crlf_rep k @ l @ crlf_s @ lines_crlf Ls @ crlf_s) mf c\<close>
proof -
  from assms(7) have v: \<open>netty_hv_identity (netty_rl_version (netty_req_line mf)) = Netty_http_1_1_constant \<Longrightarrow> w2 = ''HTTP/1.1''\<close>
    \<open>netty_rl_method (netty_req_line mf) = w0\<close> \<open>netty_rl_uri (netty_req_line mf) = w1\<close> \<open>netty_hv_text (netty_rl_version (netty_req_line mf)) = w2\<close>
    by (simp_all add: rl_ok_def)
  have univ: \<open>\<forall>B. body_shape fs c B \<longrightarrow>
        closed_msg ((crlf_rep k @ l @ crlf_s @ lines_crlf Ls @ crlf_s) @ B) \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<and>
        (if netty_headers_get_all (hs_headers_of fs) netty_header_name_transfer_encoding \<noteq> []
         then body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> = Chunked_framing
         else body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<noteq> Chunked_framing)\<close>
    using closed_of_head[OF assms(1,2,3,4,5,6) v(1,2)] by (simp only: append_assoc) blast
  show ?thesis
    unfolding head_ctx_def
    by (rule exI[of _ w0], rule exI[of _ w1], rule exI[of _ w2], rule exI[of _ fs], intro conjI,
        (rule assms(8) v(2) v(3) v(4) assms(9) univ)+)
qed

section \<open>2. A finished body closes the message\<close>

lemma decoded_fields_hs_headers_of [simp]: \<open>decoded_fields (hs_headers_of fs) = fs\<close>
proof -
  have a: \<open>\<And>c. netty_octet_of_byte (netty_byte_of_octet c) = c\<close> by (rule hf_octet_of_byte_of_octet)
  show ?thesis by (induction fs) (auto simp: decoded_fields_def hs_headers_of_def a comp_def)
qed

lemma head_ctx_matches_length:
  assumes \<open>head_ctx hr mf c\<close> \<open>netty_headers_get_all (netty_req_headers mf) netty_header_name_transfer_encoding = []\<close>
    \<open>if c = - 1 then B = [] else length B = nat c\<close>
  shows \<open>\<exists>req. closed_msg (hr @ B) req \<and> message_matches \<lparr> dm_head = mf, dm_data = B, dm_trailers = [], dm_last = Some Netty_decoder_success \<rparr> req\<close>
proof -
  from assms(1) obtain w0 w1 w2 fs where h:
    \<open>netty_req_result mf = Netty_decoder_success\<close> \<open>netty_rl_method (netty_req_line mf) = w0\<close> \<open>netty_rl_uri (netty_req_line mf) = w1\<close>
    \<open>netty_hv_text (netty_rl_version (netty_req_line mf)) = w2\<close> \<open>netty_req_headers mf = hs_headers_of fs\<close>
    and cl: \<open>\<forall>B. body_shape fs c B \<longrightarrow> closed_msg (hr @ B) \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<and>
        (if netty_headers_get_all (hs_headers_of fs) netty_header_name_transfer_encoding \<noteq> []
         then body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> = Chunked_framing
         else body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<noteq> Chunked_framing)\<close>
    unfolding head_ctx_def by blast
  from assms(2) h(5) have te: \<open>netty_headers_get_all (hs_headers_of fs) netty_header_name_transfer_encoding = []\<close> by simp
  from assms(3) te have bs: \<open>body_shape fs c B\<close> by (simp add: body_shape_def)
  from cl bs te have c1: \<open>closed_msg (hr @ B) \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr>\<close>
    and c2: \<open>body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<noteq> Chunked_framing\<close> by simp_all
  show ?thesis
    by (rule exI[of _ \<open>\<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr>\<close>], rule conjI[OF c1])
       (use h c2 in \<open>auto simp: message_matches_def dm_complete_def decoded_request_def split: body_length.splits\<close>)
qed

lemma head_ctx_matches_chunked:
  assumes \<open>head_ctx hr mf c\<close> \<open>netty_headers_get_all (netty_req_headers mf) netty_header_name_transfer_encoding \<noteq> []\<close>
    \<open>chunked_body_decodes B D trailer\<close> \<open>chunk_sizes_bounded B\<close> \<open>trailer_agrees trailer T\<close>
  shows \<open>\<exists>req. closed_msg (hr @ B) req \<and> message_matches \<lparr> dm_head = mf, dm_data = D, dm_trailers = T, dm_last = Some Netty_decoder_success \<rparr> req\<close>
proof -
  from assms(1) obtain w0 w1 w2 fs where h:
    \<open>netty_req_result mf = Netty_decoder_success\<close> \<open>netty_rl_method (netty_req_line mf) = w0\<close> \<open>netty_rl_uri (netty_req_line mf) = w1\<close>
    \<open>netty_hv_text (netty_rl_version (netty_req_line mf)) = w2\<close> \<open>netty_req_headers mf = hs_headers_of fs\<close>
    and cl: \<open>\<forall>B. body_shape fs c B \<longrightarrow> closed_msg (hr @ B) \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<and>
        (if netty_headers_get_all (hs_headers_of fs) netty_header_name_transfer_encoding \<noteq> []
         then body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> = Chunked_framing
         else body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> \<noteq> Chunked_framing)\<close>
    unfolding head_ctx_def by blast
  from assms(2) h(5) have te: \<open>netty_headers_get_all (hs_headers_of fs) netty_header_name_transfer_encoding \<noteq> []\<close> by simp
  from assms(3,4) te have bs: \<open>body_shape fs c B\<close> by (auto simp: body_shape_def)
  from cl bs te have c1: \<open>closed_msg (hr @ B) \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr>\<close>
    and c2: \<open>body_framing es_profile_config \<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr> = Chunked_framing\<close> by simp_all
  show ?thesis
    by (rule exI[of _ \<open>\<lparr> req_method = w0, req_target = w1, req_version = w2, req_fields = fs, req_body = B \<rparr>\<close>], rule conjI[OF c1])
       (use h c2 assms(3,5) in \<open>auto simp: message_matches_def dm_complete_def decoded_request_def\<close>)
qed

end
