theory Step_Footer
  imports Step_Chunk Trailer_Stage
begin

section \<open>Overview\<close>

text \<open>
  The last step of a chunked body: @{text READ_CHUNK_FOOTER} (HttpObjectDecoder.java L541-552, RFC 9112 section 7.1.2).
  The trailer lines are read by @{const netty_read_trailing_headers}; while they are incomplete the state stays, an error is an invalid chunk,
  and at the empty line the @{verbatim \<open>LastHttpContent\<close>} is emitted and the decoder is reset (@{text resetNow}).
  In that last case the whole message (head, chunks, last chunk, trailer section) is a message of the profile (@{text head_ctx_matches_chunked}) that equals the decoded one.
\<close>

lemma lines_with_crlf_is_lines_crlf: \<open>lines_with_crlf Ls = lines_crlf Ls\<close>
  by (simp add: lines_with_crlf_def lines_crlf_def)

lemma step_chunk_footer:
  assumes \<open>step_ok fixes config\<close> \<open>pend_inv st P op\<close> \<open>netty_ds_state st = Netty_read_chunk_footer\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close>
    \<open>netty_decode_read_chunk_footer fixes config st = (st', out)\<close>
  shows \<open>post st P op Bf st' out\<close>
proof -
  from assms(2,3) obtain hr mf c C ds zdg ext Ls where h: \<open>hctx_te hr mf c True\<close> \<open>list_all valid_chunk C\<close> \<open>zdg \<in> lang chunk_size\<close> \<open>hex_value zdg = 0\<close> \<open>ext \<in> lang chunk_ext\<close>
    \<open>P = hr @ chunks_enc C @ zdg @ ext @ crlf_s @ lines_crlf Ls\<close> \<open>op = body_outs mf ds\<close> \<open>concat ds = chunks_data C\<close> \<open>ts_lines_ok Ls\<close> \<open>ti_inv st Ls\<close>
    by (auto simp: pend_inv_def pi_footer_def)
  from assms(1) have fx: \<open>netty_fix_trailer_obs_fold fixes\<close> \<open>netty_fix_trailer_validation fixes\<close> by (simp_all add: step_ok_def)
  note cfg = step_ok_strict_crlf[OF assms(1)]
  obtain st1 o1 where r: \<open>netty_read_trailing_headers fixes config st = (st1, o1)\<close> by (cases \<open>netty_read_trailing_headers fixes config st\<close>)
  note tr = ts_read_trailing_headers[OF fx cfg h(10) assms(4) r]
  have bad: \<open>\<exists>mf ds. op = body_outs mf ds\<close> using h(7) by blast
  show ?thesis
  proof (cases o1)
    case Netty_trailer_incomplete
    with assms(5) r have st': \<open>st' = st1\<close> \<open>out = []\<close> by (simp_all add: netty_decode_read_chunk_footer_def)
    from tr Netty_trailer_incomplete obtain Ls' inp'' where t: \<open>Bf = lines_crlf Ls' @ inp''\<close> \<open>ts_lines_ok Ls'\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp''\<close>
      \<open>ti_inv st1 (Ls @ Ls')\<close> \<open>netty_ds_state st1 = netty_ds_state st\<close> by blast
    have \<open>pi_footer st1 (P @ lines_crlf Ls') (op @ [])\<close> unfolding pi_footer_def
      by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ ds], rule exI[of _ zdg], rule exI[of _ ext], rule exI[of _ \<open>Ls @ Ls'\<close>])
         (use h t in \<open>simp add: lines_crlf_append ts_lines_ok_def ball_Un\<close>)
    then show ?thesis using st' t assms(3) unfolding post_def fall_def
      by (intro disjI1 exI[of _ \<open>lines_crlf Ls'\<close>] exI[of _ inp'']) (simp add: pend_inv_def)
  next
    case (Netty_trailer_throws e)
    with assms(5) r have \<open>(st', out) = netty_invalid_chunk st1 e\<close> by (simp add: netty_decode_read_chunk_footer_def)
    then have \<open>st' = fst (netty_invalid_chunk st1 e)\<close> \<open>out = snd (netty_invalid_chunk st1 e)\<close> by (metis fst_conv, metis snd_conv)
    then show ?thesis using fall_invalid_chunk[OF bad] by (simp add: post_def)
  next
    case (Netty_trailer_last T)
    with assms(5) r have st': \<open>st' = netty_reset_now st1\<close> \<open>out = [Netty_last_http_content_object [] T Netty_decoder_success]\<close>
      by (simp_all add: netty_decode_read_chunk_footer_def)
    from tr Netty_trailer_last obtain Ls' inp'' fs where t: \<open>Bf = lines_crlf Ls' @ crlf_s @ inp''\<close> \<open>list_all2 parses_field_line (Ls @ Ls') fs\<close>
      \<open>T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (hs_headers_of fs)\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp''\<close> by blast
    from h(1) have hc: \<open>head_ctx hr mf c\<close> and te: \<open>netty_headers_get_all (netty_req_headers mf) netty_header_name_transfer_encoding \<noteq> []\<close> by (simp_all add: hctx_te_def)
    from last_chunk_closing[OF h(3,4,5) t(2)] have lc: \<open>chunked_body_decodes (zdg @ ext @ crlf_s @ lines_with_crlf (Ls @ Ls') @ crlf_s) [] (lines_with_crlf (Ls @ Ls'))\<close>
      \<open>chunk_sizes_bounded (zdg @ ext @ crlf_s @ lines_with_crlf (Ls @ Ls') @ crlf_s)\<close> by blast+
    from chunks_closing[OF h(2) lc(1) lc(2)] have cc: \<open>chunked_body_decodes (chunks_enc C @ (zdg @ ext @ crlf_s @ lines_with_crlf (Ls @ Ls') @ crlf_s)) (chunks_data C @ []) (lines_with_crlf (Ls @ Ls'))\<close>
      \<open>chunk_sizes_bounded (chunks_enc C @ (zdg @ ext @ crlf_s @ lines_with_crlf (Ls @ Ls') @ crlf_s))\<close> by blast+
    have ta: \<open>trailer_agrees (lines_with_crlf (Ls @ Ls')) T\<close> unfolding trailer_agrees_def lines_with_crlf_def t(3)
      by (rule exI[of _ \<open>Ls @ Ls'\<close>], rule exI[of _ fs]) (simp add: t(2) ts_filter_decoded ts_perm_def)
    from head_ctx_matches_chunked[OF hc te cc(1) cc(2) ta]
    obtain req where
      cm: \<open>closed_msg (hr @ (chunks_enc C @ (zdg @ ext @ crlf_s @ lines_with_crlf (Ls @ Ls') @ crlf_s))) req\<close> and
      mm: \<open>message_matches \<lparr> dm_head = mf, dm_data = chunks_data C @ [], dm_trailers = T, dm_last = Some Netty_decoder_success \<rparr> req\<close> by blast
    have pc: \<open>P @ (lines_crlf Ls' @ crlf_s) = hr @ (chunks_enc C @ (zdg @ ext @ crlf_s @ lines_with_crlf (Ls @ Ls') @ crlf_s))\<close>
      by (simp add: h(6) lines_crlf_append lines_with_crlf_is_lines_crlf)
    have co: \<open>closed_outs (op @ out)\<close> using st'(2) by (simp add: closed_outs_def is_last_obj_def)
    have ho: \<open>head_ok (op @ out)\<close> using h(7) by (simp add: head_ok_body_outs_app)
    have lm: \<open>list_all2 message_matches (group_objects (op @ out)) [req]\<close> using h(7,8) st'(2) mm by (simp add: group_body_outs_last)
    have c1: \<open>closed_msg (P @ (lines_crlf Ls' @ crlf_s)) req\<close> by (subst pc) (rule cm)
    show ?thesis unfolding post_def finished_def
      by (rule disjI2, rule exI[of _ \<open>lines_crlf Ls' @ crlf_s\<close>], rule exI[of _ inp''], rule exI[of _ req], intro conjI)
         (use t(1) t(4) c1 st' co ho lm in \<open>simp_all add: pend_inv_reset_now\<close>)
  qed
qed

end
