theory Step_Simple
  imports Decoder_Pend
begin

section \<open>Overview\<close>

text \<open>
  The steps of the decoder that need little: waiting in @{text BAD_MESSAGE} (HttpObjectDecoder.java L553-557, @{verbatim \<open>buffer.skipBytes(buffer.readableBytes())\<close>}) and reading a
  Content-Length body (@{text READ_FIXED_LENGTH_CONTENT}, L454-483). Each is a lemma that the step is described by @{const soundness_step_result} (Decoder_Pend).
  Section 1 has small facts about resetting; section 2 the discarding after a failure; section 3 the fixed-length body.
\<close>

section \<open>1. Small facts\<close>

lemma octets_of_bytes [simp]: \<open>map netty_octet_of_byte (map netty_byte_of_octet xs) = xs\<close>
  by (induction xs) (simp_all add: soundness_header_field_octet_of_byte_of_octet)

lemma octets_of_bytes_comp [simp]: \<open>map (netty_octet_of_byte \<circ> netty_byte_of_octet) xs = xs\<close>
  by (induction xs) (simp_all add: soundness_header_field_octet_of_byte_of_octet)

lemma reset_now_fields [simp]:
  \<open>netty_ds_state (netty_reset_now st) = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message (netty_reset_now st) = None\<close>
  \<open>netty_ds_name (netty_reset_now st) = None\<close> \<open>netty_ds_trailer (netty_reset_now st) = None\<close> \<open>netty_ds_buffer (netty_reset_now st) = netty_ds_buffer st\<close>
  by (simp_all add: netty_reset_now_def netty_clear_content_length_def)

lemma soundness_pending_invariant_reset_now: \<open>soundness_pending_invariant (netty_reset_now st) [] []\<close>
  by (auto simp: soundness_pending_invariant_def soundness_pending_initial_def soundness_no_name_or_trailer_def intro: exI[of _ 0])

section \<open>2. Discarding after a failure\<close>

lemma step_bad_message:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_bad_message\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_decode_bad_message st = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from assms(4) have \<open>st' = st\<lparr> netty_ds_buffer := [] \<rparr>\<close> \<open>out = []\<close> by (simp_all add: netty_decode_bad_message_def)
  moreover from assms(1,2) have \<open>soundness_failed_shape pending_objs\<close> by (simp add: soundness_pending_invariant_def)
  ultimately show ?thesis using assms(2) unfolding soundness_step_result_def soundness_step_continues_def
    by (intro disjI1 exI[of _ unconsumed] exI[of _ \<open>[]\<close>]) (simp add: soundness_pending_invariant_def)
qed

section \<open>3. A Content-Length body\<close>

text \<open>
  Java (L454-483): @{verbatim \<open>toRead = Math.min(readLimit, maxChunkSize); if (toRead > chunkSize) toRead = (int) chunkSize; ... chunkSize -= toRead;\<close>}
  @{verbatim \<open>if (chunkSize == 0) { out.add(new DefaultLastHttpContent(content, trailersFactory)); resetNow(); } else out.add(new DefaultHttpContent(content));\<close>}
  The state counts what is missing: @{text \<open>chunk_size = c - length Bd\<close>}. The data that is read extends the body; when nothing is missing, the body is complete,
  has length @{text c}, and @{text soundness_head_context_matches_length} (Body_Glue) says that the profile reads one request from the head and this body, equal to the decoded message.
\<close>

lemma step_fixed_length:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_fixed_length_content\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_decode_read_fixed_length_content config st = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from assms(1,2) obtain hr mf c Bd ds where h: \<open>soundness_head_context_te hr mf c False\<close> \<open>0 < c\<close> \<open>pending = hr @ Bd\<close> \<open>pending_objs = soundness_body_outputs mf ds\<close> \<open>concat ds = Bd\<close>
    \<open>netty_ds_chunk_size st = c - int (length Bd)\<close> \<open>0 < netty_ds_chunk_size st\<close> \<open>soundness_no_name_or_trailer st\<close>
    by (auto simp: soundness_pending_invariant_def soundness_pending_fixed_def)
  show ?thesis
  proof (cases \<open>unconsumed = []\<close>)
    case True
    with assms(3,4) have \<open>st' = st\<close> \<open>out = []\<close> by (simp_all add: netty_decode_read_fixed_length_content_def)
    with assms(1,3) True show ?thesis unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>]) simp
  next
    case False
    define cs where \<open>cs = netty_ds_chunk_size st\<close>
    define rd0 where \<open>rd0 = int (min (length unconsumed) (netty_config_max_chunk_size config))\<close>
    define t where \<open>t = (if rd0 > cs then cs else rd0)\<close>
    have t: \<open>0 \<le> t\<close> \<open>t \<le> cs\<close> \<open>t \<le> int (length unconsumed)\<close> using h(7) unfolding t_def rd0_def cs_def by auto
    define n where \<open>n = nat t\<close>
    have nt: \<open>int n = t\<close> using t(1) by (simp add: n_def)
    have n_le: \<open>n \<le> length unconsumed\<close> using t(3) nt by linarith
    define content where \<open>content = take n unconsumed\<close>
    have len: \<open>length content = n\<close> using n_le by (simp add: content_def)
    define st1 where \<open>st1 = st\<lparr> netty_ds_buffer := drop n (netty_ds_buffer st), netty_ds_chunk_size := cs - t \<rparr>\<close>
    have b1: \<open>netty_ds_buffer st1 = map netty_byte_of_octet (drop n unconsumed)\<close> using assms(3) by (simp add: st1_def drop_map)
    have cs1: \<open>netty_ds_chunk_size st1 = cs - t\<close> by (simp add: st1_def)
    have res: \<open>(if cs - t = 0 then (netty_reset_now st1, [Netty_last_http_content_object content [] Netty_decoder_success])
                else (st1, [Netty_http_content_object content])) = (st', out)\<close>
      by (rule trans[OF _ assms(4)]) (use assms(3) False in \<open>simp add: netty_decode_read_fixed_length_content_def Let_def cs_def rd0_def t_def n_def content_def st1_def take_map\<close>)
    have bf: \<open>unconsumed = content @ drop n unconsumed\<close> by (simp add: content_def)
    show ?thesis
    proof (cases \<open>cs - t = 0\<close>)
      case True
      with res have st': \<open>st' = netty_reset_now st1\<close> and out: \<open>out = [Netty_last_http_content_object content [] Netty_decoder_success]\<close> by simp_all
      from True h(6) have ln: \<open>length (Bd @ content) = nat c\<close> using h(2) len nt t(2) unfolding cs_def
        by (simp add: nat_add_distrib)
      from h(1) have hc: \<open>soundness_head_context hr mf c\<close> and te: \<open>netty_headers_get_all (netty_req_headers mf) netty_header_name_transfer_encoding = []\<close> by (simp_all add: soundness_head_context_te_def)
      have cond: \<open>if c = - 1 then Bd @ content = [] else length (Bd @ content) = nat c\<close> using h(2) ln by simp
      from soundness_head_context_matches_length[OF hc te cond]
      obtain req where
        cm: \<open>soundness_closed_message (hr @ (Bd @ content)) req\<close> and mm: \<open>message_matches \<lparr> dm_head = mf, dm_data = Bd @ content, dm_trailers = [], dm_last = Some Netty_decoder_success \<rparr> req\<close> by blast
      have co: \<open>soundness_closed_outputs (pending_objs @ out)\<close> using h(4) out by (simp add: soundness_closed_outputs_def soundness_is_last_object_def)
      have ho: \<open>soundness_head_ok (pending_objs @ out)\<close> using h(4) by (simp add: soundness_head_ok_body_outs_app)
      have lm: \<open>list_all2 message_matches (group_objects (pending_objs @ out)) [req]\<close> using h(4,5) out mm by (simp add: group_body_outs_last)
      have c1: \<open>soundness_closed_message (pending @ content) req\<close> using cm h(3) by simp
      have b2: \<open>netty_ds_buffer st' = map netty_byte_of_octet (drop n unconsumed)\<close> using st' b1 by simp
      show ?thesis unfolding soundness_step_result_def soundness_step_finishes_def
        by (intro disjI2 exI[of _ content] exI[of _ \<open>drop n unconsumed\<close>] exI[of _ req] conjI bf b2 c1 co ho lm) (simp add: st' soundness_pending_invariant_reset_now)
    next
      case False
      with res have st': \<open>st' = st1\<close> and out: \<open>out = [Netty_http_content_object content]\<close> by simp_all
      from False t(2) have pos: \<open>0 < cs - t\<close> by linarith
      have \<open>soundness_pending_fixed st1 (pending @ content) (pending_objs @ out)\<close> unfolding soundness_pending_fixed_def
        by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ \<open>Bd @ content\<close>], rule exI[of _ \<open>ds @ [content]\<close>])
           (use h pos cs1 len nt in \<open>simp add: out soundness_body_outputs_def cs_def soundness_no_name_or_trailer_def st1_def\<close>)
      then show ?thesis using st' b1 bf unfolding soundness_step_result_def soundness_step_continues_def
        by (intro disjI1 exI[of _ content] exI[of _ \<open>drop n unconsumed\<close>]) (simp add: soundness_pending_invariant_def st1_def assms(2) st' )
    qed
  qed
qed

end
