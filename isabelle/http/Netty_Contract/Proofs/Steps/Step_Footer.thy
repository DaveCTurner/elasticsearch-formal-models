theory Step_Footer
  imports Step_Chunk Trailer_Stage
begin

section \<open>Overview\<close>

text \<open>
  The last step of a chunked body: @{text READ_CHUNK_FOOTER} (HttpObjectDecoder.java L541-552, RFC 9112 section 7.1.2).
  The trailer lines are read by @{const netty_read_trailing_headers}; while they are incomplete the state stays, an error is an invalid chunk,
  and at the empty line the @{verbatim \<open>LastHttpContent\<close>} is emitted and the decoder is reset (@{text resetNow}).
  In that last case the whole message (head, chunks, last chunk, trailer section) is a message of the profile (@{text soundness_head_context_matches_chunked}) that equals the decoded one.
\<close>

lemma soundness_lines_with_crlf_is_lines_crlf: \<open>soundness_lines_with_crlf Ls = join_lines_crlf Ls\<close>
  by (simp add: soundness_lines_with_crlf_def join_lines_crlf_def)

lemma step_chunk_footer:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_chunk_footer\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_decode_read_chunk_footer fixes config st = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from assms(2,3) obtain hr mf c C ds zdg ext Ls where h: \<open>soundness_head_context_te hr mf c True\<close> \<open>list_all soundness_valid_chunk C\<close> \<open>zdg \<in> lang chunk_size\<close> \<open>hex_value zdg = 0\<close> \<open>ext \<in> lang chunk_ext\<close>
    \<open>pending = hr @ soundness_chunks_encoding C @ zdg @ ext @ crlf_s @ join_lines_crlf Ls\<close> \<open>pending_objs = soundness_body_outputs mf ds\<close> \<open>concat ds = soundness_chunks_data C\<close> \<open>soundness_trailer_lines_ok Ls\<close> \<open>soundness_trailer_invariant st Ls\<close>
    by (auto simp: soundness_pending_invariant_def soundness_pending_footer_def)
  from assms(1) have fx: \<open>netty_fix_trailer_obs_fold fixes\<close> \<open>netty_fix_trailer_validation fixes\<close> by (simp_all add: soundness_step_ok_def)
  note cfg = soundness_step_ok_strict_crlf[OF assms(1)]
  obtain st1 o1 where r: \<open>netty_read_trailing_headers fixes config st = (st1, o1)\<close> by (cases \<open>netty_read_trailing_headers fixes config st\<close>)
  note tr = soundness_trailer_stage_read_trailing_headers[OF fx cfg h(10) assms(4) r]
  have bad: \<open>\<exists>mf ds. pending_objs = soundness_body_outputs mf ds\<close> using h(7) by blast
  show ?thesis
  proof (cases o1)
    case Netty_trailer_incomplete
    with assms(5) r have st': \<open>st' = st1\<close> \<open>out = []\<close> by (simp_all add: netty_decode_read_chunk_footer_def)
    from tr Netty_trailer_incomplete obtain Ls' inp'' where t: \<open>unconsumed = join_lines_crlf Ls' @ inp''\<close> \<open>soundness_trailer_lines_ok Ls'\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp''\<close>
      \<open>soundness_trailer_invariant st1 (Ls @ Ls')\<close> \<open>netty_ds_state st1 = netty_ds_state st\<close> by blast
    have \<open>soundness_pending_footer st1 (pending @ join_lines_crlf Ls') (pending_objs @ [])\<close> unfolding soundness_pending_footer_def
      by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ ds], rule exI[of _ zdg], rule exI[of _ ext], rule exI[of _ \<open>Ls @ Ls'\<close>])
         (use h t in \<open>simp add: join_lines_crlf_append soundness_trailer_lines_ok_def ball_Un\<close>)
    then show ?thesis using st' t assms(3) unfolding soundness_step_result_def soundness_step_continues_def
      by (intro disjI1 exI[of _ \<open>join_lines_crlf Ls'\<close>] exI[of _ inp'']) (simp add: soundness_pending_invariant_def)
  next
    case (Netty_trailer_throws e)
    with assms(5) r have \<open>(st', out) = netty_invalid_chunk st1 e\<close> by (simp add: netty_decode_read_chunk_footer_def)
    then have \<open>st' = fst (netty_invalid_chunk st1 e)\<close> \<open>out = snd (netty_invalid_chunk st1 e)\<close> by (metis fst_conv, metis snd_conv)
    then show ?thesis using soundness_step_continues_invalid_chunk[OF bad] by (simp add: soundness_step_result_def)
  next
    case (Netty_trailer_last T)
    with assms(5) r have st': \<open>st' = netty_reset_now st1\<close> \<open>out = [Netty_last_http_content_object [] T Netty_decoder_success]\<close>
      by (simp_all add: netty_decode_read_chunk_footer_def)
    from tr Netty_trailer_last obtain Ls' inp'' fs where t: \<open>unconsumed = join_lines_crlf Ls' @ crlf_s @ inp''\<close> \<open>list_all2 parses_field_line (Ls @ Ls') fs\<close>
      \<open>T = filter (\<lambda>nv. netty_is_permitted_trailing_header (fst nv)) (soundness_header_stage_headers fs)\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet inp''\<close> by blast
    from h(1) have hc: \<open>soundness_head_context hr mf c\<close> and te: \<open>netty_headers_get_all (netty_req_headers mf) netty_header_name_transfer_encoding \<noteq> []\<close> by (simp_all add: soundness_head_context_te_def)
    from last_chunk_closing[OF h(3,4,5) t(2)] have lc: \<open>chunked_body_decodes (zdg @ ext @ crlf_s @ soundness_lines_with_crlf (Ls @ Ls') @ crlf_s) [] (soundness_lines_with_crlf (Ls @ Ls'))\<close>
      \<open>chunk_sizes_bounded (zdg @ ext @ crlf_s @ soundness_lines_with_crlf (Ls @ Ls') @ crlf_s)\<close> by blast+
    from chunks_closing[OF h(2) lc(1) lc(2)] have cc: \<open>chunked_body_decodes (soundness_chunks_encoding C @ (zdg @ ext @ crlf_s @ soundness_lines_with_crlf (Ls @ Ls') @ crlf_s)) (soundness_chunks_data C @ []) (soundness_lines_with_crlf (Ls @ Ls'))\<close>
      \<open>chunk_sizes_bounded (soundness_chunks_encoding C @ (zdg @ ext @ crlf_s @ soundness_lines_with_crlf (Ls @ Ls') @ crlf_s))\<close> by blast+
    have ta: \<open>trailer_agrees (soundness_lines_with_crlf (Ls @ Ls')) T\<close> unfolding trailer_agrees_def soundness_lines_with_crlf_def t(3)
      by (rule exI[of _ \<open>Ls @ Ls'\<close>], rule exI[of _ fs]) (simp add: t(2) soundness_trailer_stage_filter_decoded soundness_trailer_permutation_def)
    from soundness_head_context_matches_chunked[OF hc te cc(1) cc(2) ta]
    obtain req where
      cm: \<open>soundness_closed_message (hr @ (soundness_chunks_encoding C @ (zdg @ ext @ crlf_s @ soundness_lines_with_crlf (Ls @ Ls') @ crlf_s))) req\<close> and
      mm: \<open>message_matches \<lparr> dm_head = mf, dm_data = soundness_chunks_data C @ [], dm_trailers = T, dm_last = Some Netty_decoder_success \<rparr> req\<close> by blast
    have pc: \<open>pending @ (join_lines_crlf Ls' @ crlf_s) = hr @ (soundness_chunks_encoding C @ (zdg @ ext @ crlf_s @ soundness_lines_with_crlf (Ls @ Ls') @ crlf_s))\<close>
      by (simp add: h(6) join_lines_crlf_append soundness_lines_with_crlf_is_lines_crlf)
    have co: \<open>soundness_closed_outputs (pending_objs @ out)\<close> using st'(2) by (simp add: soundness_closed_outputs_def soundness_is_last_object_def)
    have ho: \<open>soundness_head_ok (pending_objs @ out)\<close> using h(7) by (simp add: soundness_head_ok_body_outs_app)
    have lm: \<open>list_all2 message_matches (group_objects (pending_objs @ out)) [req]\<close> using h(7,8) st'(2) mm by (simp add: group_body_outs_last)
    have c1: \<open>soundness_closed_message (pending @ (join_lines_crlf Ls' @ crlf_s)) req\<close> by (subst pc) (rule cm)
    show ?thesis unfolding soundness_step_result_def soundness_step_finishes_def
      by (rule disjI2, rule exI[of _ \<open>join_lines_crlf Ls' @ crlf_s\<close>], rule exI[of _ inp''], rule exI[of _ req], intro conjI)
         (use t(1) t(4) c1 st' co ho lm in \<open>simp_all add: soundness_pending_invariant_reset_now\<close>)
  qed
qed

end
