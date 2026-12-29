theory Decoder_Sound
  imports Step_Footer
begin

section \<open>Overview\<close>

text \<open>
  Soundness of the decoder, assembled. Top-down:
  \<^enum> section 1: the premises hold for the contract's fixes and ES configuration (@{text step_ok_contract});
  \<^enum> section 2: one @{const netty_decode} call is described by @{const post}, state by state (@{text decode_post}), hence preserves @{const INV};
  \<^enum> section 3: this lifts over @{const netty_call_decode_loop}, @{const netty_channel_read} and @{const netty_channel_read_all};
  \<^enum> section 4: end of input (@{const netty_decode_last}, @{const netty_channel_input_closed}) keeps the weaker @{const invc};
  \<^enum> section 5: @{text decoder_sound_proved}, for every segmentation and either value of the end-of-input flag. Within-limits is not needed.
\<close>

section \<open>1. The premises for the contract's configuration\<close>

lemma step_ok_contract: \<open>step_ok contract_fixes es_decoder_config\<close>
  by (simp add: step_ok_def contract_fixes_def netty_all_assumed_fixes_def es_decoder_config_def netty_elasticsearch_decoder_config_def netty_default_decoder_config_def)

section \<open>2. One decode call\<close>

lemma decode_post:
  assumes \<open>step_ok fixes config\<close> \<open>pend_inv st P op\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close> \<open>netty_decode fixes config st = (st', out)\<close>
  shows \<open>post st P op Bf st' out\<close>
proof -
  have ce: \<open>netty_fix_chunk_extension fixes\<close> using assms(1) by (simp add: step_ok_def)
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
    then show ?thesis using assms(2) by (simp add: pend_inv_def)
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
    then show ?thesis using assms(2) by (simp add: pend_inv_def)
  qed
qed

lemma INV_decode:
  assumes \<open>step_ok fixes config\<close> \<open>INV raw st outs\<close> \<open>netty_decode fixes config st = (st1, out)\<close>
  shows \<open>INV raw st1 (outs @ out)\<close>
  by (rule INV_step[OF assms(2)]) (rule decode_post[OF assms(1) _ _ assms(3)])

section \<open>3. Lifting to the reads\<close>

lemma INV_call_decode_loop:
  assumes \<open>step_ok fixes config\<close>
  shows \<open>INV raw st outs \<Longrightarrow> netty_call_decode_loop fixes config fuel st = (st', out) \<Longrightarrow> INV raw st' (outs @ out)\<close>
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
    have i1: \<open>INV raw st1 (outs @ o1)\<close> by (rule INV_decode[OF assms Suc.prems(1) d])
    show ?thesis
    proof (cases \<open>length (netty_ds_buffer st1) = length (netty_ds_buffer st)\<close>)
      case True
      with Suc.prems(2) nb d i1 show ?thesis by simp
    next
      case False
      obtain st2 o2 where r: \<open>netty_call_decode_loop fixes config fuel st1 = (st2, o2)\<close> by (cases \<open>netty_call_decode_loop fixes config fuel st1\<close>)
      from Suc.prems(2) nb d False r have \<open>st' = st2\<close> \<open>out = o1 @ o2\<close> by simp_all
      moreover from Suc.IH[OF i1 r] have \<open>INV raw st2 ((outs @ o1) @ o2)\<close> .
      ultimately show ?thesis by simp
    qed
  qed
qed

lemma INV_channel_read:
  assumes \<open>step_ok fixes config\<close> \<open>INV raw st outs\<close> \<open>netty_channel_read fixes config st s = (st', out)\<close>
  shows \<open>INV (raw @ s) st' (outs @ out)\<close>
proof -
  have \<open>INV (raw @ s) (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>) outs\<close> by (rule INV_append_input[OF assms(2)])
  moreover from assms(3) have \<open>netty_call_decode_loop fixes config (length (netty_ds_buffer (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>)) + 1)
    (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>) = (st', out)\<close>
    by (simp add: netty_channel_read_def netty_call_decode_def)
  ultimately show ?thesis by (rule INV_call_decode_loop[OF assms(1)])
qed

lemma INV_channel_read_all:
  assumes \<open>step_ok fixes config\<close>
  shows \<open>INV raw st outs \<Longrightarrow> netty_channel_read_all fixes config segs st = (st', out) \<Longrightarrow> INV (raw @ concat segs) st' (outs @ out)\<close>
proof (induction segs arbitrary: raw st outs st' out)
  case Nil
  then show ?case by simp
next
  case (Cons seg segs)
  obtain st1 o1 where r: \<open>netty_channel_read fixes config st seg = (st1, o1)\<close> by (cases \<open>netty_channel_read fixes config st seg\<close>)
  obtain st2 o2 where r2: \<open>netty_channel_read_all fixes config segs st1 = (st2, o2)\<close> by (cases \<open>netty_channel_read_all fixes config segs st1\<close>)
  from Cons.prems(2) r r2 have \<open>st' = st2\<close> \<open>out = o1 @ o2\<close> by simp_all
  moreover from Cons.IH[OF INV_channel_read[OF assms Cons.prems(1) r] r2] have \<open>INV (raw @ seg @ concat segs) st2 ((outs @ o1) @ o2)\<close> by simp
  ultimately show ?case by simp
qed

lemma INV_initial: \<open>INV [] (netty_initial_decoder_state fixes config) []\<close>
proof -
  let ?s = \<open>netty_initial_decoder_state fixes config\<close>
  have f: \<open>netty_ds_state ?s = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message ?s = None\<close> \<open>netty_ds_name ?s = None\<close> \<open>netty_ds_trailer ?s = None\<close>
    \<open>netty_ds_buffer ?s = []\<close> by (simp_all add: netty_initial_decoder_state_def)
  have p: \<open>pend_inv ?s [] []\<close> unfolding pend_inv_def pi_initial_def nt_none_def using f by (simp add: exI[of _ 0])
  then show ?thesis unfolding INV_def
    by (intro exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>] exI[of _ \<open>[]\<close>]) (intro conjI, simp_all add: f p group_objects_def)
qed

section \<open>4. End of input\<close>

lemma invc_decode_last_by_state:
  assumes \<open>INV raw st outs\<close> \<open>netty_decode_last_by_state st = (st', out)\<close>
  shows \<open>invc raw (outs @ out)\<close>
proof -
  note base = INV_invc[OF assms(1)]
  obtain Ms reqs P Bf oc op where h: \<open>raw = concat Ms @ P @ Bf\<close> \<open>list_all2 closed_msg Ms reqs\<close> \<open>outs = oc @ op\<close> \<open>closed_outs oc\<close> \<open>head_ok oc\<close>
    \<open>list_all2 message_matches (group_objects oc) reqs\<close> \<open>pend_inv st P op\<close> using assms(1) unfolding INV_def by blast
  show ?thesis
  proof (cases \<open>netty_ds_state st = Netty_read_header\<close>)
    case True
    with h(7) have op: \<open>op = []\<close> by (simp add: pend_inv_def pi_header_def)
    from assms(2) True obtain st1 where o: \<open>out = [Netty_http_request_object ((case netty_ds_message st of Some m \<Rightarrow> m | None \<Rightarrow> netty_create_invalid_message)
        \<lparr> netty_req_result := Netty_decoder_failure Premature_channel_closure_exception \<rparr>)]\<close>
      by (auto simp: netty_decode_last_by_state_def netty_invalid_message_def Let_def split: prod.splits)
    have nc: \<open>no_complete out\<close> unfolding o by (cases \<open>netty_ds_message st\<close>) (simp_all add: no_complete_failed_head)
    have \<open>head_ok out\<close> unfolding o by (simp add: head_ok_def)
    then show ?thesis using h nc op unfolding invc_def
      by (intro exI[of _ Ms] exI[of _ reqs] exI[of _ \<open>P @ Bf\<close>] exI[of _ oc] exI[of _ out]) simp
  next
    case False
    have \<open>out = []\<close> using assms(2) False h(7)
      by (cases \<open>netty_ds_state st\<close>) (auto simp: netty_decode_last_by_state_def pend_inv_def split: if_splits)
    with base show ?thesis by simp
  qed
qed

lemma invc_channel_input_closed:
  assumes \<open>step_ok fixes config\<close> \<open>INV raw st outs\<close> \<open>netty_channel_input_closed fixes config st = (st', out)\<close>
  shows \<open>invc raw (outs @ out)\<close>
proof -
  obtain st1 o1 where c: \<open>netty_call_decode fixes config st = (st1, o1)\<close> by (cases \<open>netty_call_decode fixes config st\<close>)
  obtain st2 o2 where l: \<open>netty_decode_last fixes config st1 = (st2, o2)\<close> by (cases \<open>netty_decode_last fixes config st1\<close>)
  from assms(3) c l have out: \<open>out = o1 @ o2\<close> by (simp add: netty_channel_input_closed_def)
  from c have i1: \<open>INV raw st1 (outs @ o1)\<close> unfolding netty_call_decode_def by (rule INV_call_decode_loop[OF assms(1) assms(2)])
  obtain st3 o3 where d: \<open>(if netty_ds_buffer st1 = [] then (st1, []) else netty_decode fixes config st1) = (st3, o3)\<close> by fastforce
  have i3: \<open>INV raw st3 ((outs @ o1) @ o3)\<close>
  proof (cases \<open>netty_ds_buffer st1 = []\<close>)
    case True
    with d have \<open>st3 = st1\<close> \<open>o3 = []\<close> by simp_all
    with i1 show ?thesis by simp
  next
    case False
    with d have \<open>netty_decode fixes config st1 = (st3, o3)\<close> by simp
    from INV_decode[OF assms(1) i1 this] show ?thesis .
  qed
  obtain st4 o4 where b: \<open>netty_decode_last_by_state st3 = (st4, o4)\<close> by (cases \<open>netty_decode_last_by_state st3\<close>)
  from l d b have \<open>o2 = o3 @ o4\<close> by (simp add: netty_decode_last_def)
  with invc_decode_last_by_state[OF i3 b] out show ?thesis by simp
qed

section \<open>5. Soundness for every segmentation\<close>

theorem decoder_sound_proved: \<open>decoder_sound_contract\<close>
proof -
  have *: \<open>decoder_sound segs ended raw\<close> if seg: \<open>is_segmentation segs raw\<close> for segs ended raw
  proof -
    note ok = step_ok_contract
    obtain st1 o1 where r: \<open>netty_channel_read_all contract_fixes es_decoder_config segs (netty_initial_decoder_state contract_fixes es_decoder_config) = (st1, o1)\<close>
      by (cases \<open>netty_channel_read_all contract_fixes es_decoder_config segs (netty_initial_decoder_state contract_fixes es_decoder_config)\<close>)
    from INV_channel_read_all[OF ok INV_initial r] seg
    have i1: \<open>INV raw st1 o1\<close> by (simp add: is_segmentation_def)
    have inv: \<open>invc raw (decode_reads es_decoder_config segs ended)\<close>
    proof (cases ended)
      case True
      obtain st2 o2 where c: \<open>netty_channel_input_closed contract_fixes es_decoder_config st1 = (st2, o2)\<close> by (cases \<open>netty_channel_input_closed contract_fixes es_decoder_config st1\<close>)
      from invc_channel_input_closed[OF ok i1 c] True r c
      show ?thesis by (simp add: decode_reads_def netty_decode_segments_def)
    next
      case False
      with INV_invc[OF i1] r show ?thesis by (simp add: decode_reads_def netty_decode_segments_def)
    qed
    obtain reqs trm where ps: \<open>profile_stream raw = (reqs, trm)\<close> by (cases \<open>profile_stream raw\<close>)
    from invc_sound[OF inv ps] show ?thesis by (simp add: decoder_sound_def ps msgs_of_def)
  qed
  then show ?thesis by (simp add: decoder_sound_contract_def)
qed

end
