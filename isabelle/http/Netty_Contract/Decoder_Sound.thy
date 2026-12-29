theory Decoder_Sound
  imports Step_Footer
begin

text \<open>
  Front door of Netty_Contract: the soundness theorem @{text decoder_sound_proved}. Previous: Assumptions. The proof is assembled from Proofs/Steps, Proofs/Bridges, Proofs/Head, Proofs/Body and Proofs/Lines. Next session: ES_Model.
\<close>

section \<open>Overview\<close>

text \<open>
  Soundness of the decoder, assembled. Top-down:
  \<^enum> section 1: the premises hold for the contract's fixes and ES configuration (@{text step_ok_contract});
  \<^enum> section 2: one @{const netty_decode} call is described by @{const soundness_step_result}, state by state (@{text decode_post}), hence preserves @{const soundness_invariant};
  \<^enum> section 3: this lifts over @{const netty_call_decode_loop}, @{const netty_channel_read} and @{const netty_channel_read_all};
  \<^enum> section 4: end of input (@{const netty_decode_last}, @{const netty_channel_input_closed}) keeps the weaker @{const soundness_output_invariant};
  \<^enum> section 5: @{text decoder_sound_proved}, for every segmentation and either value of the end-of-input flag. Within-limits is not needed.
\<close>

section \<open>1. The premises for the contract's configuration\<close>

lemma soundness_step_ok_contract: \<open>soundness_step_ok contract_fixes es_decoder_config\<close>
  by (simp add: soundness_step_ok_def contract_fixes_def netty_all_assumed_fixes_def es_decoder_config_def netty_elasticsearch_decoder_config_def netty_default_decoder_config_def)

section \<open>2. One decode call\<close>

lemma decode_post:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close> \<open>netty_decode fixes config st = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  have ce: \<open>netty_fix_chunk_extension fixes\<close> using assms(1) by (simp add: soundness_step_ok_def)
  show ?thesis
  proof (cases \<open>netty_ds_state st\<close>)
    case Netty_skip_initial_line_chars
    then show ?thesis using assms(4) by (intro step_initial[OF assms(1,2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_read_initial
    then show ?thesis using assms(4) by (intro step_initial[OF assms(1,2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_read_header
    then show ?thesis using assms(4) by (intro step_read_header[OF assms(1,2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_read_variable_length_content
    then show ?thesis using assms(2) by (simp add: soundness_pending_invariant_def)
  next
    case Netty_read_fixed_length_content
    then show ?thesis using assms(4) by (intro step_fixed_length[OF assms(2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_read_chunk_size
    then show ?thesis using assms(4) by (intro step_chunk_size_then_content[OF assms(2) _ assms(3) ce]) (simp_all add: netty_decode_def)
  next
    case Netty_read_chunked_content
    then show ?thesis using assms(4) by (intro step_content_then_delimiter[OF assms(2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_read_chunk_delimiter
    then show ?thesis using assms(4) by (intro step_chunk_delimiter[OF assms(2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_read_chunk_footer
    then show ?thesis using assms(4) by (intro step_chunk_footer[OF assms(1,2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_bad_message
    then show ?thesis using assms(4) by (intro step_bad_message[OF assms(2) _ assms(3)]) (simp_all add: netty_decode_def)
  next
    case Netty_skip_control_chars
    then show ?thesis using assms(2) by (simp add: soundness_pending_invariant_def)
  qed
qed

lemma soundness_invariant_decode:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_invariant raw st outs\<close> \<open>netty_decode fixes config st = (st1, out)\<close>
  shows \<open>soundness_invariant raw st1 (outs @ out)\<close>
  by (rule soundness_invariant_step[OF assms(2)]) (rule decode_post[OF assms(1) _ _ assms(3)])

section \<open>3. Lifting to the reads\<close>

lemma soundness_invariant_call_decode_loop:
  assumes \<open>soundness_step_ok fixes config\<close>
  shows \<open>soundness_invariant raw st outs \<Longrightarrow> netty_call_decode_loop fixes config fuel st = (st', out) \<Longrightarrow> soundness_invariant raw st' (outs @ out)\<close>
proof (induction fuel arbitrary: st outs st' out)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>netty_ds_buffer st = []\<close>)
    case True
    with Suc show ?thesis by simp
  next
    case False
    note nb = False
    obtain st1 o1 where d: \<open>netty_decode fixes config st = (st1, o1)\<close> by (cases \<open>netty_decode fixes config st\<close>)
    have i1: \<open>soundness_invariant raw st1 (outs @ o1)\<close> by (rule soundness_invariant_decode[OF assms Suc.prems(1) d])
    show ?thesis
    proof (cases \<open>length (netty_ds_buffer st1) = length (netty_ds_buffer st)\<close>)
      case True
      with Suc.prems(2) nb d i1 show ?thesis by simp
    next
      case False
      obtain st2 o2 where r: \<open>netty_call_decode_loop fixes config fuel st1 = (st2, o2)\<close> by (cases \<open>netty_call_decode_loop fixes config fuel st1\<close>)
      from Suc.prems(2) nb d False r have \<open>st' = st2\<close> \<open>out = o1 @ o2\<close> by simp_all
      moreover from Suc.IH[OF i1 r] have \<open>soundness_invariant raw st2 ((outs @ o1) @ o2)\<close> .
      ultimately show ?thesis by simp
    qed
  qed
qed

lemma soundness_invariant_channel_read:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_invariant raw st outs\<close> \<open>netty_channel_read fixes config st s = (st', out)\<close>
  shows \<open>soundness_invariant (raw @ s) st' (outs @ out)\<close>
proof -
  have \<open>soundness_invariant (raw @ s) (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>) outs\<close> by (rule soundness_invariant_append_input[OF assms(2)])
  moreover from assms(3) have \<open>netty_call_decode_loop fixes config (length (netty_ds_buffer (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>)) + 1)
    (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>) = (st', out)\<close>
    by (simp add: netty_channel_read_def netty_call_decode_def)
  ultimately show ?thesis by (rule soundness_invariant_call_decode_loop[OF assms(1)])
qed

lemma soundness_invariant_channel_read_all:
  assumes \<open>soundness_step_ok fixes config\<close>
  shows \<open>soundness_invariant raw st outs \<Longrightarrow> netty_channel_read_all fixes config segs st = (st', out) \<Longrightarrow> soundness_invariant (raw @ concat segs) st' (outs @ out)\<close>
proof (induction segs arbitrary: raw st outs st' out)
  case Nil
  then show ?case by simp
next
  case (Cons soundness_segment segs)
  obtain st1 o1 where r: \<open>netty_channel_read fixes config st soundness_segment = (st1, o1)\<close> by (cases \<open>netty_channel_read fixes config st soundness_segment\<close>)
  obtain st2 o2 where r2: \<open>netty_channel_read_all fixes config segs st1 = (st2, o2)\<close> by (cases \<open>netty_channel_read_all fixes config segs st1\<close>)
  from Cons.prems(2) r r2 have \<open>st' = st2\<close> \<open>out = o1 @ o2\<close> by simp_all
  moreover from Cons.IH[OF soundness_invariant_channel_read[OF assms Cons.prems(1) r] r2] have \<open>soundness_invariant (raw @ soundness_segment @ concat segs) st2 ((outs @ o1) @ o2)\<close> by simp
  ultimately show ?case by simp
qed

lemma soundness_invariant_initial: \<open>soundness_invariant [] (netty_initial_decoder_state fixes config) []\<close>
proof -
  let ?s = \<open>netty_initial_decoder_state fixes config\<close>
  have f: \<open>netty_ds_state ?s = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message ?s = None\<close> \<open>netty_ds_name ?s = None\<close> \<open>netty_ds_trailer ?s = None\<close>
    \<open>netty_ds_buffer ?s = []\<close> by (simp_all add: netty_initial_decoder_state_def)
  have p: \<open>soundness_pending_invariant ?s [] []\<close> unfolding soundness_pending_invariant_def soundness_pending_initial_def soundness_no_name_or_trailer_def using f by (simp add: exI[of _ 0])
  then show ?thesis unfolding soundness_invariant_def
    by (intro exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>]) (intro conjI, simp_all add: f p group_objects_def)
qed

section \<open>4. End of input\<close>

lemma soundness_output_invariant_decode_last_by_state:
  assumes \<open>soundness_invariant raw st outs\<close> \<open>netty_decode_last_by_state st = (st', out)\<close>
  shows \<open>soundness_output_invariant raw (outs @ out)\<close>
proof -
  note base = soundness_invariant_invc[OF assms(1)]
  obtain closed_messages reqs pending unconsumed closed_objs pending_objs where h: \<open>raw = concat closed_messages @ pending @ unconsumed\<close> \<open>list_all2 soundness_closed_message closed_messages reqs\<close> \<open>outs = closed_objs @ pending_objs\<close> \<open>soundness_closed_outputs closed_objs\<close> \<open>soundness_head_ok closed_objs\<close>
    \<open>list_all2 message_matches (group_objects closed_objs) reqs\<close> \<open>soundness_pending_invariant st pending pending_objs\<close> using assms(1) unfolding soundness_invariant_def by blast
  show ?thesis
  proof (cases \<open>netty_ds_state st = Netty_read_header\<close>)
    case True
    with h(7) have pending_objs: \<open>pending_objs = []\<close> by (simp add: soundness_pending_invariant_def soundness_pending_header_def)
    from assms(2) True obtain st1 where o: \<open>out = [Netty_http_request_object ((case netty_ds_message st of Some m \<Rightarrow> m | None \<Rightarrow> netty_create_invalid_message)
        \<lparr> netty_req_result := Netty_decoder_failure Premature_channel_closure_exception \<rparr>)]\<close>
      by (auto simp: netty_decode_last_by_state_def netty_invalid_message_def Let_def split: prod.splits)
    have nc: \<open>soundness_no_complete_message out\<close> unfolding o by (cases \<open>netty_ds_message st\<close>) (simp_all add: soundness_no_complete_message_failed_head)
    have \<open>soundness_head_ok out\<close> unfolding o by (simp add: soundness_head_ok_def)
    then show ?thesis using h nc pending_objs unfolding soundness_output_invariant_def
      by (intro exI[of _ closed_messages] exI[of _ reqs] exI[of _ \<open>pending @ unconsumed\<close>] exI[of _ closed_objs] exI[of _ out]) simp
  next
    case False
    have \<open>out = []\<close> using assms(2) False h(7)
      by (cases \<open>netty_ds_state st\<close>) (auto simp: netty_decode_last_by_state_def soundness_pending_invariant_def split: if_splits)
    with base show ?thesis by simp
  qed
qed

lemma soundness_output_invariant_channel_input_closed:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_invariant raw st outs\<close> \<open>netty_channel_input_closed fixes config st = (st', out)\<close>
  shows \<open>soundness_output_invariant raw (outs @ out)\<close>
proof -
  obtain st1 o1 where c: \<open>netty_call_decode fixes config st = (st1, o1)\<close> by (cases \<open>netty_call_decode fixes config st\<close>)
  obtain st2 o2 where l: \<open>netty_decode_last fixes config st1 = (st2, o2)\<close> by (cases \<open>netty_decode_last fixes config st1\<close>)
  from assms(3) c l have out: \<open>out = o1 @ o2\<close> by (simp add: netty_channel_input_closed_def)
  from c have i1: \<open>soundness_invariant raw st1 (outs @ o1)\<close> unfolding netty_call_decode_def by (rule soundness_invariant_call_decode_loop[OF assms(1) assms(2)])
  obtain st3 o3 where d: \<open>(if netty_ds_buffer st1 = [] then (st1, []) else netty_decode fixes config st1) = (st3, o3)\<close> by fastforce
  have i3: \<open>soundness_invariant raw st3 ((outs @ o1) @ o3)\<close>
  proof (cases \<open>netty_ds_buffer st1 = []\<close>)
    case True
    with d have \<open>st3 = st1\<close> \<open>o3 = []\<close> by simp_all
    with i1 show ?thesis by simp
  next
    case False
    with d have \<open>netty_decode fixes config st1 = (st3, o3)\<close> by simp
    from soundness_invariant_decode[OF assms(1) i1 this]
    show ?thesis .
  qed
  obtain st4 o4 where b: \<open>netty_decode_last_by_state st3 = (st4, o4)\<close> by (cases \<open>netty_decode_last_by_state st3\<close>)
  from l d b have \<open>o2 = o3 @ o4\<close> by (simp add: netty_decode_last_def)
  with soundness_output_invariant_decode_last_by_state[OF i3 b] out
  show ?thesis by simp
qed

section \<open>5. Soundness for every segmentation\<close>

theorem decoder_sound_proved: \<open>decoder_sound_contract\<close>
proof -
  have *: \<open>decoder_sound segs input_closed raw\<close> if soundness_segment: \<open>is_segmentation segs raw\<close> for segs input_closed raw
  proof -
    note ok = soundness_step_ok_contract
    obtain st1 o1 where r: \<open>netty_channel_read_all contract_fixes es_decoder_config segs (netty_initial_decoder_state contract_fixes es_decoder_config) = (st1, o1)\<close>
      by (cases \<open>netty_channel_read_all contract_fixes es_decoder_config segs (netty_initial_decoder_state contract_fixes es_decoder_config)\<close>)
    from soundness_invariant_channel_read_all[OF ok soundness_invariant_initial r] soundness_segment
    have i1: \<open>soundness_invariant raw st1 o1\<close> by (simp add: is_segmentation_def)
    have inv: \<open>soundness_output_invariant raw (decode_reads es_decoder_config segs input_closed)\<close>
    proof (cases input_closed)
      case True
      obtain st2 o2 where c: \<open>netty_channel_input_closed contract_fixes es_decoder_config st1 = (st2, o2)\<close> by (cases \<open>netty_channel_input_closed contract_fixes es_decoder_config st1\<close>)
      from soundness_output_invariant_channel_input_closed[OF ok i1 c] True r c
      show ?thesis by (simp add: decode_reads_def netty_decode_segments_def)
    next
      case False
      with soundness_invariant_invc[OF i1] r show ?thesis by (simp add: decode_reads_def netty_decode_segments_def)
    qed
    obtain reqs trm where ps: \<open>profile_stream raw = (reqs, trm)\<close> by (cases \<open>profile_stream raw\<close>)
    from soundness_output_invariant_sound[OF inv ps]
    show ?thesis by (simp add: decoder_sound_def ps msgs_of_def)
  qed
  then show ?thesis by (simp add: decoder_sound_contract_def)
qed

end
