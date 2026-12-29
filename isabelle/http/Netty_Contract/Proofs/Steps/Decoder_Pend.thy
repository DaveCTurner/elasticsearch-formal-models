theory Decoder_Pend
  imports Decoder_Outputs Frame_Facts Initial_Cases Body_Lines
begin

section \<open>Overview\<close>

text \<open>
  The soundness invariant of the decoder, the part about the message that is in progress. Where the decoder is, in state @{text st}, the octets of the current message that it
  has consumed are @{text P} (the pending octets) and the objects it has emitted for it are @{text op}; the octets it has not consumed are @{text Bf} (the buffer).
  @{text \<open>soundness_pending_invariant st P op\<close>} says, state by state, what @{text P} and @{text op} look like and what the state remembers (section 1):
  \<^item> leading lines / waiting for the request line: nothing emitted, @{text pending} only CR LF pairs;
  \<^item> reading the head: the request line and the field lines so far, as the profile cuts them;
  \<^item> a Content-Length body: the head, the data so far; the state counts what is missing;
  \<^item> a chunked body: the head, the chunks so far, and the position inside the chunk that is being read (size line, data, delimiter, trailer section);
  \<^item> after a failure: @{text pending} is whatever was consumed, the objects end with exactly one failure.
  A decoding step is described by @{text soundness_step_result} (section 2): the step consumes @{text Cons} from the buffer and either the message goes on (the invariant holds for the
  new state and @{text \<open>pending @ Cons\<close>}), or it is finished: the octets @{text \<open>pending @ Cons\<close>} are one closed profile message @{text req}, the emitted objects group into a single message
  that matches @{text req}, and the decoder is back at the start. Section 3 assembles the invariant over the whole input (@{text soundness_invariant}) and shows that one step preserves it.
\<close>

section \<open>1. The invariant per state\<close>

definition soundness_no_name_or_trailer :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>soundness_no_name_or_trailer st \<longleftrightarrow> netty_ds_name st = None \<and> netty_ds_trailer st = None\<close>

definition soundness_pending_initial :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_pending_initial st pending pending_objs \<longleftrightarrow>
    netty_ds_message st = None \<and> soundness_no_name_or_trailer st \<and> pending_objs = [] \<and> (\<exists>k. pending = repeated_crlf k) \<and>
    (netty_ds_state st = Netty_read_initial \<longrightarrow> (\<exists>c R. netty_ds_buffer st = c # R \<and> soundness_read_initial_first_ok c))\<close>

definition soundness_pending_header :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_pending_header st pending pending_objs \<longleftrightarrow>
    netty_ds_trailer st = None \<and> pending_objs = [] \<and>
    (\<exists>m0 k l w0 w1 w2 Ls0. netty_ds_message st = Some m0 \<and> netty_req_result m0 = Netty_decoder_success \<and> soundness_request_line_ok l w0 w1 w2 \<and>
       soundness_rl_ok (netty_req_line m0) w0 w1 w2 \<and> soundness_trailer_lines_ok Ls0 \<and> pending = repeated_crlf k @ l @ crlf_s @ join_lines_crlf Ls0 \<and> soundness_header_stage_invariant st (foldl obs_fold_step [] Ls0))\<close>

definition soundness_head_context_te :: \<open>octet list \<Rightarrow> netty_http_request \<Rightarrow> int \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>soundness_head_context_te hr mf c chunked \<longleftrightarrow> soundness_head_context hr mf c \<and> ((netty_headers_get_all (netty_req_headers mf) netty_header_name_transfer_encoding \<noteq> []) = chunked)\<close>

definition soundness_pending_fixed :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_pending_fixed st pending pending_objs \<longleftrightarrow>
    (\<exists>hr mf c Bd ds. soundness_head_context_te hr mf c False \<and> 0 < c \<and> pending = hr @ Bd \<and> pending_objs = soundness_body_outputs mf ds \<and> concat ds = Bd \<and>
       netty_ds_chunk_size st = c - int (length Bd) \<and> 0 < netty_ds_chunk_size st \<and> soundness_no_name_or_trailer st)\<close>

definition soundness_pending_chunk_size :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_pending_chunk_size st pending pending_objs \<longleftrightarrow>
    (\<exists>hr mf c C ds. soundness_head_context_te hr mf c True \<and> list_all soundness_valid_chunk C \<and> pending = hr @ soundness_chunks_encoding C \<and> pending_objs = soundness_body_outputs mf ds \<and> concat ds = soundness_chunks_data C \<and> soundness_no_name_or_trailer st)\<close>

text \<open>Inside a chunk: size digits @{text dg}, extension @{text ext}, and the data @{text Dp} read so far (fewer octets than the size while reading data, all of them while waiting for the delimiter).\<close>

definition soundness_pending_chunk_data :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>soundness_pending_chunk_data st pending pending_objs complete \<longleftrightarrow>
    (\<exists>hr mf c C ds dg ext Dp. soundness_head_context_te hr mf c True \<and> list_all soundness_valid_chunk C \<and> dg \<in> lang chunk_size \<and> ext \<in> lang chunk_ext \<and>
       0 < hex_value dg \<and> hex_value dg \<le> 2 ^ 31 - 1 \<and> (if complete then length Dp = hex_value dg else length Dp < hex_value dg) \<and>
       pending = hr @ soundness_chunks_encoding C @ dg @ ext @ crlf_s @ Dp \<and> pending_objs = soundness_body_outputs mf ds \<and> concat ds = soundness_chunks_data C @ Dp \<and>
       netty_ds_chunk_size st = int (hex_value dg - length Dp) \<and> soundness_no_name_or_trailer st)\<close>

definition soundness_pending_footer :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_pending_footer st pending pending_objs \<longleftrightarrow>
    (\<exists>hr mf c C ds zdg ext Ls. soundness_head_context_te hr mf c True \<and> list_all soundness_valid_chunk C \<and> zdg \<in> lang chunk_size \<and> hex_value zdg = 0 \<and> ext \<in> lang chunk_ext \<and>
       pending = hr @ soundness_chunks_encoding C @ zdg @ ext @ crlf_s @ join_lines_crlf Ls \<and> pending_objs = soundness_body_outputs mf ds \<and> concat ds = soundness_chunks_data C \<and> soundness_trailer_lines_ok Ls \<and> soundness_trailer_invariant st Ls)\<close>

definition soundness_failed_shape :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_failed_shape pending_objs \<longleftrightarrow>
    pending_objs = [] \<or> (\<exists>m e. pending_objs = [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)]) \<or>
    (\<exists>mf ds e. pending_objs = soundness_body_outputs mf ds @ [Netty_last_http_content_object [] [] (Netty_decoder_failure e)])\<close>

definition soundness_pending_invariant :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_pending_invariant st pending pending_objs =
    (case netty_ds_state st of
       Netty_skip_initial_line_chars \<Rightarrow> soundness_pending_initial st pending pending_objs
     | Netty_read_initial \<Rightarrow> soundness_pending_initial st pending pending_objs
     | Netty_read_header \<Rightarrow> soundness_pending_header st pending pending_objs
     | Netty_read_fixed_length_content \<Rightarrow> soundness_pending_fixed st pending pending_objs
     | Netty_read_chunk_size \<Rightarrow> soundness_pending_chunk_size st pending pending_objs
     | Netty_read_chunked_content \<Rightarrow> soundness_pending_chunk_data st pending pending_objs False
     | Netty_read_chunk_delimiter \<Rightarrow> soundness_pending_chunk_data st pending pending_objs True
     | Netty_read_chunk_footer \<Rightarrow> soundness_pending_footer st pending pending_objs
     | Netty_bad_message \<Rightarrow> soundness_failed_shape pending_objs
     | Netty_read_variable_length_content \<Rightarrow> False
     | Netty_skip_control_chars \<Rightarrow> False)\<close>

lemma soundness_pending_invariant_shape: \<open>soundness_pending_invariant st pending pending_objs \<Longrightarrow> soundness_no_complete_message pending_objs \<and> soundness_head_ok pending_objs\<close>
proof (cases \<open>netty_ds_state st\<close>)
  case Netty_bad_message
  assume \<open>soundness_pending_invariant st pending pending_objs\<close>
  with Netty_bad_message have b: \<open>soundness_failed_shape pending_objs\<close> by (simp add: soundness_pending_invariant_def)
  then show ?thesis
    by (auto simp: soundness_failed_shape_def soundness_no_complete_message_failed_head soundness_no_complete_message_body_outs_failed soundness_head_ok_Req soundness_head_ok_body_outs_app)
qed (auto simp: soundness_pending_invariant_def soundness_pending_initial_def soundness_pending_header_def soundness_pending_fixed_def soundness_pending_chunk_size_def soundness_pending_chunk_data_def soundness_pending_footer_def soundness_no_complete_message_body_outs)

lemma soundness_pending_invariant_append_buffer: \<open>soundness_pending_invariant st pending pending_objs \<Longrightarrow> soundness_pending_invariant (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ b \<rparr>) pending pending_objs\<close>
  by (cases \<open>netty_ds_state st\<close>)
     (auto simp: soundness_pending_invariant_def soundness_pending_initial_def soundness_pending_header_def soundness_pending_fixed_def soundness_pending_chunk_size_def soundness_pending_chunk_data_def soundness_pending_footer_def soundness_no_name_or_trailer_def soundness_header_stage_invariant_def soundness_trailer_invariant_def
        netty_ds_headers_def)

section \<open>2. A decoding step\<close>

text \<open>
  @{text \<open>soundness_step_continues st P op Bf st' out\<close>}: the step consumed a prefix of the buffer @{text Bf}, the message goes on, and the invariant holds for the new state.
  @{text \<open>soundness_step_result\<close>}: either that, or the step finished the message.
\<close>

definition soundness_step_continues :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_step_continues st pending pending_objs unconsumed st' out \<longleftrightarrow>
    (\<exists>Cons Bf'. unconsumed = Cons @ Bf' \<and> netty_ds_buffer st' = map netty_byte_of_octet Bf' \<and> soundness_pending_invariant st' (pending @ Cons) (pending_objs @ out))\<close>

definition soundness_step_finishes :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_step_finishes st pending pending_objs unconsumed st' out \<longleftrightarrow>
    (\<exists>Cons Bf' req. unconsumed = Cons @ Bf' \<and> netty_ds_buffer st' = map netty_byte_of_octet Bf' \<and> soundness_closed_message (pending @ Cons) req \<and> soundness_closed_outputs (pending_objs @ out) \<and>
       soundness_head_ok (pending_objs @ out) \<and> list_all2 message_matches (group_objects (pending_objs @ out)) [req] \<and> soundness_pending_invariant st' [] [])\<close>

definition soundness_step_result :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_step_result st pending pending_objs unconsumed st' out \<longleftrightarrow> soundness_step_continues st pending pending_objs unconsumed st' out \<or> soundness_step_finishes st pending pending_objs unconsumed st' out\<close>

text \<open>Two steps in a row: the first goes on, the second is described for the state the first reached.\<close>

lemma soundness_step_result_after_fall:
  assumes \<open>soundness_step_continues st pending pending_objs unconsumed st1 o1\<close>
    \<open>\<And>P1 op1 Bf1. soundness_pending_invariant st1 P1 op1 \<Longrightarrow> netty_ds_buffer st1 = map netty_byte_of_octet Bf1 \<Longrightarrow> soundness_step_result st1 P1 op1 Bf1 st2 o2\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st2 (o1 @ o2)\<close>
proof -
  from assms(1) obtain C1 B1 where b: \<open>unconsumed = C1 @ B1\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet B1\<close> \<open>soundness_pending_invariant st1 (pending @ C1) (pending_objs @ o1)\<close>
    unfolding soundness_step_continues_def by blast
  from assms(2)[OF b(3,2)] have d: \<open>soundness_step_continues st1 (pending @ C1) (pending_objs @ o1) B1 st2 o2 \<or> soundness_step_finishes st1 (pending @ C1) (pending_objs @ o1) B1 st2 o2\<close> by (simp add: soundness_step_result_def)
  from d show ?thesis
  proof (elim disjE)
    assume \<open>soundness_step_continues st1 (pending @ C1) (pending_objs @ o1) B1 st2 o2\<close>
    then obtain C2 B2 where \<open>B1 = C2 @ B2\<close> \<open>netty_ds_buffer st2 = map netty_byte_of_octet B2\<close> \<open>soundness_pending_invariant st2 (pending @ C1 @ C2) (pending_objs @ o1 @ o2)\<close>
      unfolding soundness_step_continues_def by auto
    then show ?thesis using b(1) unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ \<open>C1 @ C2\<close>] exI[of _ B2]) simp
  next
    assume \<open>soundness_step_finishes st1 (pending @ C1) (pending_objs @ o1) B1 st2 o2\<close>
    then obtain C2 B2 req where \<open>B1 = C2 @ B2\<close> \<open>netty_ds_buffer st2 = map netty_byte_of_octet B2\<close> \<open>soundness_closed_message (pending @ C1 @ C2) req\<close>
      \<open>soundness_closed_outputs (pending_objs @ o1 @ o2)\<close> \<open>soundness_head_ok (pending_objs @ o1 @ o2)\<close> \<open>list_all2 message_matches (group_objects (pending_objs @ o1 @ o2)) [req]\<close> \<open>soundness_pending_invariant st2 [] []\<close>
      unfolding soundness_step_finishes_def by auto
    then show ?thesis using b(1) unfolding soundness_step_result_def soundness_step_finishes_def by (intro disjI2 exI[of _ \<open>C1 @ C2\<close>] exI[of _ B2] exI[of _ req]) simp
  qed
qed

section \<open>3. The invariant over the whole input\<close>

text \<open>
  @{text \<open>soundness_invariant raw st outs\<close>}: @{text raw} is the input received so far; the first messages are closed profile messages, in the order of the requests @{text reqs} that the
  profile reads from them, the objects of those messages match them; then the message in progress (section 1), then the buffer.
\<close>

definition soundness_invariant :: \<open>octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_invariant raw st outs \<longleftrightarrow>
    (\<exists>closed_messages reqs pending unconsumed closed_objs pending_objs. raw = concat closed_messages @ pending @ unconsumed \<and> netty_ds_buffer st = map netty_byte_of_octet unconsumed \<and> list_all2 soundness_closed_message closed_messages reqs \<and> outs = closed_objs @ pending_objs \<and>
       soundness_closed_outputs closed_objs \<and> soundness_head_ok closed_objs \<and> list_all2 message_matches (group_objects closed_objs) reqs \<and> soundness_pending_invariant st pending pending_objs)\<close>

lemma soundness_invariant_invc: \<open>soundness_invariant raw st outs \<Longrightarrow> soundness_output_invariant raw outs\<close>
  unfolding soundness_invariant_def soundness_output_invariant_def using soundness_pending_invariant_shape by blast

lemma soundness_invariant_append_input:
  assumes \<open>soundness_invariant raw st outs\<close>
  shows \<open>soundness_invariant (raw @ s) (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>) outs\<close>
proof -
  from assms obtain closed_messages reqs pending unconsumed closed_objs pending_objs where h: \<open>raw = concat closed_messages @ pending @ unconsumed\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>list_all2 soundness_closed_message closed_messages reqs\<close> \<open>outs = closed_objs @ pending_objs\<close> \<open>soundness_closed_outputs closed_objs\<close> \<open>soundness_head_ok closed_objs\<close> \<open>list_all2 message_matches (group_objects closed_objs) reqs\<close> \<open>soundness_pending_invariant st pending pending_objs\<close>
    unfolding soundness_invariant_def by blast
  show ?thesis unfolding soundness_invariant_def
    by (intro exI[of _ closed_messages] exI[of _ reqs] exI[of _ pending] exI[of _ \<open>unconsumed @ s\<close>] exI[of _ closed_objs] exI[of _ pending_objs])
       (use h soundness_pending_invariant_append_buffer[OF h(8)] in \<open>simp add: netty_bytes_of_string_def\<close>)
qed

lemma soundness_closed_outputs_append: \<open>soundness_closed_outputs closed_objs \<Longrightarrow> soundness_closed_outputs x \<Longrightarrow> soundness_closed_outputs (closed_objs @ x)\<close>
  by (cases \<open>x = []\<close>) (simp_all add: soundness_closed_outputs_def)

lemma soundness_head_ok_append: \<open>soundness_head_ok closed_objs \<Longrightarrow> soundness_head_ok x \<Longrightarrow> soundness_head_ok (closed_objs @ x)\<close>
  by (cases closed_objs) (simp_all add: soundness_head_ok_def)

lemma soundness_invariant_step:
  assumes \<open>soundness_invariant raw st outs\<close>
    \<open>\<And>pending unconsumed pending_objs. soundness_pending_invariant st pending pending_objs \<Longrightarrow> netty_ds_buffer st = map netty_byte_of_octet unconsumed \<Longrightarrow> soundness_step_result st pending pending_objs unconsumed st' out\<close>
  shows \<open>soundness_invariant raw st' (outs @ out)\<close>
proof -
  from assms(1) obtain closed_messages reqs pending unconsumed closed_objs pending_objs where h: \<open>raw = concat closed_messages @ pending @ unconsumed\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>list_all2 soundness_closed_message closed_messages reqs\<close> \<open>outs = closed_objs @ pending_objs\<close> \<open>soundness_closed_outputs closed_objs\<close> \<open>soundness_head_ok closed_objs\<close> \<open>list_all2 message_matches (group_objects closed_objs) reqs\<close> \<open>soundness_pending_invariant st pending pending_objs\<close>
    unfolding soundness_invariant_def by blast
  from assms(2)[OF h(8,2)] show ?thesis unfolding soundness_step_result_def
  proof
    assume \<open>soundness_step_continues st pending pending_objs unconsumed st' out\<close>
    then obtain C B where \<open>unconsumed = C @ B\<close> \<open>netty_ds_buffer st' = map netty_byte_of_octet B\<close> \<open>soundness_pending_invariant st' (pending @ C) (pending_objs @ out)\<close> unfolding soundness_step_continues_def by blast
    then show ?thesis unfolding soundness_invariant_def using h
      by (intro exI[of _ closed_messages] exI[of _ reqs] exI[of _ \<open>pending @ C\<close>] exI[of _ B] exI[of _ closed_objs] exI[of _ \<open>pending_objs @ out\<close>]) simp
  next
    assume \<open>soundness_step_finishes st pending pending_objs unconsumed st' out\<close>
    then obtain C B req where f: \<open>unconsumed = C @ B\<close> \<open>netty_ds_buffer st' = map netty_byte_of_octet B\<close> \<open>soundness_closed_message (pending @ C) req\<close> \<open>soundness_closed_outputs (pending_objs @ out)\<close>
      \<open>soundness_head_ok (pending_objs @ out)\<close> \<open>list_all2 message_matches (group_objects (pending_objs @ out)) [req]\<close> \<open>soundness_pending_invariant st' [] []\<close> unfolding soundness_step_finishes_def by blast
    have g: \<open>group_objects (closed_objs @ (pending_objs @ out)) = group_objects closed_objs @ group_objects (pending_objs @ out)\<close>
      using group_objects_append_closed[of closed_objs \<open>pending_objs @ out\<close>] h(5) by (auto simp: soundness_closed_outputs_def soundness_is_last_object_def)
    show ?thesis unfolding soundness_invariant_def
      by (intro exI[of _ \<open>closed_messages @ [pending @ C]\<close>] exI[of _ \<open>reqs @ [req]\<close>] exI[of _ \<open>[]\<close>] exI[of _ B] exI[of _ \<open>closed_objs @ pending_objs @ out\<close>] exI[of _ \<open>[]\<close>])
         (use h f g soundness_closed_outputs_append soundness_head_ok_append in \<open>auto intro: list_all2_appendI\<close>)
  qed
qed

end
