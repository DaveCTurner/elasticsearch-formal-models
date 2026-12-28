theory Elasticsearch_Http_Body_Acceptance
  imports Elasticsearch_Http_Connection_Machine Elasticsearch_Http_Head_Completeness Elasticsearch_Http_Conformance_C2_Head
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>The Content-Length body, for all segmentations.\<close> This theory is the body half of C2 for requests framed by Content-Length, stated from the state of the decoder
  after the head (it does not re-derive the head; see @{text Elasticsearch_Http_Head_Completeness} and @{text Elasticsearch_Http_Conformance_C2_Head}).

  \<^enum> Section 1, the decoder: in the state @{const Netty_read_fixed_length_content} with @{text r} bytes still to come (@{text es_fixed_state}), a read that brings the total to at most
    @{text r} bytes makes the decoder emit only successful contents, in pieces, whose bytes are the bytes read, and the last piece is the @{const Netty_last_http_content_object} exactly when
    the total is @{text r} (@{text es_fixed_loop}). For every segmentation (@{text es_fixed_read_all}).
  \<^enum> Section 2, the pipeline: successful contents of the request that the pipelining handler is streaming produce no output, whatever the REST layer does, as long as the content size
    handler is counting and the declared length is within the limit (@{text es_pipeline_run_plain_contents} and @{text es_pipeline_run_body}).
  \<^enum> Section 3, the machine: a read of a body piece is a step whose trace is the bytes received and nothing else (@{text es_machine_step_fixed_body}), for every segmentation (@{text es_machine_run_fixed_body}).
  \<^enum> Section 4: C2 for the complete body (@{text es_c2_fixed_body_complete}) and C3 for an incomplete one (@{text es_c3_fixed_body_incomplete}).

  \<^enum> Section 5: the invariant is discharged from the head step (@{text es_c2_content_length_request}): the decoder step @{const netty_decode_read_header} leaves the decoder in @{text es_fixed_state} and the pipeline streaming.

  \<^bold>\<open>What is not proved.\<close> That the buffer is empty after the head, and that the head-phase loop (@{text es_ok_call_decode_loop_in_head_phase}) ends in that decode step: the loop lemma does not expose the post-state (premise of @{text es_c2_content_length_request});
  what happens when more than @{text r} bytes arrive in one read (the rest is the next request, covered by the head theorem again, not composed here); the chunked body.
\<close>

section \<open>1. The decoder in the fixed-length state\<close>

definition es_fixed_state :: \<open>netty_decoder_state \<Rightarrow> nat \<Rightarrow> bool\<close> where
  \<open>es_fixed_state st r = (netty_ds_state st = Netty_read_fixed_length_content \<and> netty_ds_chunk_size st = int r \<and> 0 < r)\<close>

definition es_plain_content :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>es_plain_content obj = (\<exists>bytes. obj = Netty_http_content_object bytes)\<close>

definition es_objects_bytes :: \<open>netty_http_object list \<Rightarrow> string\<close> where
  \<open>es_objects_bytes objs =
    concat (map (\<lambda>obj. case obj of Netty_http_content_object bytes \<Rightarrow> bytes | Netty_last_http_content_object bytes _ _ \<Rightarrow> bytes | _ \<Rightarrow> []) objs)\<close>

lemma es_decode_fixed_dispatch:
  \<open>netty_ds_state st = Netty_read_fixed_length_content \<Longrightarrow> netty_decode variant config st = netty_decode_read_fixed_length_content config st\<close>
  by (simp add: netty_decode_def)

lemma es_reset_now_fields:
  \<open>netty_ds_state (netty_reset_now st) = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer (netty_reset_now st) = netty_ds_buffer st\<close>
  by (simp_all add: netty_reset_now_def netty_clear_content_length_def)

text \<open>
  One call of the decoder in the state reads @{text m} bytes: the least of what is buffered, @{verbatim \<open>maxChunkSize\<close>} and what is still to come.

  [HttpObjectDecoder.java:454-483, as transcribed in @{const netty_decode_read_fixed_length_content}]
\<close>

lemma es_fixed_read_step:
  assumes \<open>es_fixed_state st r\<close> \<open>netty_ds_buffer st = b\<close> \<open>b \<noteq> []\<close> \<open>0 < netty_config_max_chunk_size config\<close>
    \<open>m = min (min (length b) (netty_config_max_chunk_size config)) r\<close>
  shows \<open>netty_decode_read_fixed_length_content config st =
    (let st1 = st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (r - m) \<rparr>
     in if r = m then (netty_reset_now st1, [Netty_last_http_content_object (map netty_octet_of_byte (take m b)) [] Netty_decoder_success])
        else (st1, [Netty_http_content_object (map netty_octet_of_byte (take m b))]))\<close>
    \<open>0 < m\<close>
proof -
  from assms(1) have size: \<open>netty_ds_chunk_size st = int r\<close> and r: \<open>0 < r\<close> by (simp_all add: es_fixed_state_def)
  note m_def = assms(5)
  have m_pos: \<open>0 < m\<close> using assms(3,4) r by (simp add: m_def)
  have m_le: \<open>m \<le> r\<close> by (simp add: m_def)
  have to_read: \<open>(if int (min (length b) (netty_config_max_chunk_size config)) > int r then int r else int (min (length b) (netty_config_max_chunk_size config))) = int m\<close>
    by (simp add: m_def min_def)
  have size1: \<open>int r - int m = int (r - m)\<close> using m_le by simp
  have is_last: \<open>(int (r - m) = 0) = (r = m)\<close> using m_le by simp
  have nl: \<open>(length b = 0) = False\<close> using assms(3) by simp
  show \<open>0 < m\<close> by (rule m_pos)
  show \<open>netty_decode_read_fixed_length_content config st = (let st1 = st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (r - m) \<rparr>
     in if r = m then (netty_reset_now st1, [Netty_last_http_content_object (map netty_octet_of_byte (take m b)) [] Netty_decoder_success])
        else (st1, [Netty_http_content_object (map netty_octet_of_byte (take m b))]))\<close>
    unfolding netty_decode_read_fixed_length_content_def Let_def
    by (simp only: assms(2) size nl to_read nat_int size1 is_last if_False; simp add: m_le le_antisym)
qed

lemma es_fixed_loop_unfold:
  assumes \<open>netty_ds_state st = Netty_read_fixed_length_content\<close> \<open>netty_ds_buffer st \<noteq> []\<close>
  shows \<open>netty_call_decode_loop variant config (Suc fuel) st =
    (case netty_decode_read_fixed_length_content config st of
       (st1, out) \<Rightarrow> if length (netty_ds_buffer st1) = length (netty_ds_buffer st) then (st1, out)
                    else (case netty_call_decode_loop variant config fuel st1 of (st2, out2) \<Rightarrow> (st2, out @ out2)))\<close>
  using assms by (simp only: netty_call_decode_loop.simps es_decode_fixed_dispatch if_False)

lemma es_loop_empty_buffer: \<open>netty_ds_buffer st = [] \<Longrightarrow> netty_call_decode_loop variant config fuel st = (st, [])\<close>
  by (cases fuel) simp_all

definition es_fixed_finished_outputs :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>es_fixed_finished_outputs outs =
    (outs \<noteq> [] \<and> (\<forall>obj \<in> set (butlast outs). es_plain_content obj) \<and> (\<exists>bytes. last outs = Netty_last_http_content_object bytes [] Netty_decoder_success))\<close>

text \<open>
  One iteration of the decode loop, the two cases: the request is not complete (the decoder stays in the state with the rest still to come) or it is (the decoder is reset).
\<close>

lemma es_fixed_loop_step_partial:
  assumes \<open>es_fixed_state st r\<close> \<open>netty_ds_buffer st = b\<close> \<open>b \<noteq> []\<close> \<open>0 < netty_config_max_chunk_size config\<close>
    \<open>m = min (min (length b) (netty_config_max_chunk_size config)) r\<close> \<open>m < r\<close>
  shows \<open>netty_call_decode_loop variant config (Suc fuel) st =
    (case netty_call_decode_loop variant config fuel (st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (r - m) \<rparr>) of
       (st2, out2) \<Rightarrow> (st2, Netty_http_content_object (map netty_octet_of_byte (take m b)) # out2))\<close>
proof -
  have state: \<open>netty_ds_state st = Netty_read_fixed_length_content\<close> using assms(1) by (simp add: es_fixed_state_def)
  note step = es_fixed_read_step[OF assms(1-5)]
  have m_le_b: \<open>m \<le> length b\<close> by (simp add: assms(5))
  have shrinks: \<open>length (drop m b) \<noteq> length b\<close> using step(2) m_le_b by simp
  show ?thesis
    using assms(6) shrinks unfolding es_fixed_loop_unfold[OF state, unfolded assms(2), OF assms(3)] step(1) Let_def
    by simp
qed

lemma es_fixed_loop_step_last:
  assumes \<open>es_fixed_state st r\<close> \<open>netty_ds_buffer st = b\<close> \<open>b \<noteq> []\<close> \<open>0 < netty_config_max_chunk_size config\<close>
    \<open>m = min (min (length b) (netty_config_max_chunk_size config)) r\<close> \<open>m = r\<close> \<open>length b \<le> r\<close>
  shows \<open>netty_call_decode_loop variant config (Suc fuel) st =
    (netty_reset_now (st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (r - m) \<rparr>),
     [Netty_last_http_content_object (map netty_octet_of_byte (take m b)) [] Netty_decoder_success])\<close>
proof -
  have state: \<open>netty_ds_state st = Netty_read_fixed_length_content\<close> using assms(1) by (simp add: es_fixed_state_def)
  note step = es_fixed_read_step[OF assms(1-5)]
  have m_le_b: \<open>m \<le> length b\<close> by (simp add: assms(5))
  have shrinks: \<open>length (drop m b) \<noteq> length b\<close> using step(2) m_le_b by simp
  show ?thesis
    using assms(6,7) shrinks unfolding es_fixed_loop_unfold[OF state, unfolded assms(2), OF assms(3)] step(1) Let_def
    by (simp add: es_reset_now_fields es_loop_empty_buffer drop_all)
qed

text \<open>
  The decode loop (@{const netty_call_decode_loop}) in the state with @{text b} buffered, @{text "length b \<le> r"}: all the bytes are consumed and handed on, in successful
  contents. If fewer than @{text r} bytes were buffered the decoder waits for the rest in the same state; if exactly @{text r}, the last content ends the request and the decoder is
  reset for the next one.
\<close>

lemma es_fixed_loop:
  assumes \<open>es_fixed_state st r\<close> \<open>netty_ds_buffer st = b\<close> \<open>length b \<le> r\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>length b < fuel\<close>
  shows \<open>\<exists>st1 outs. netty_call_decode_loop variant config fuel st = (st1, outs) \<and> netty_ds_buffer st1 = [] \<and> es_objects_bytes outs = map netty_octet_of_byte b \<and>
    (if length b < r then es_fixed_state st1 (r - length b) \<and> (\<forall>obj \<in> set outs. es_plain_content obj)
     else netty_ds_state st1 = Netty_skip_initial_line_chars \<and> es_fixed_finished_outputs outs)\<close>
  using assms
proof (induction fuel arbitrary: st b r)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>b = []\<close>)
    case True
    with Suc.prems show ?thesis by (simp add: es_objects_bytes_def es_fixed_state_def)
  next
    case False
    obtain m where m_def: \<open>m = min (min (length b) (netty_config_max_chunk_size config)) r\<close> by blast
    have m_pos: \<open>0 < m\<close> using es_fixed_read_step(2)[OF Suc.prems(1,2) False Suc.prems(4) m_def] .
    have m_le: \<open>m \<le> length b\<close> \<open>m \<le> r\<close> by (simp_all add: m_def)
    have bytes: \<open>map netty_octet_of_byte (take m b) @ map netty_octet_of_byte (drop m b) = map netty_octet_of_byte b\<close>
      by (simp flip: map_append)
    show ?thesis
    proof (cases \<open>m = r\<close>)
      case True
      note whole = es_fixed_loop_step_last[OF Suc.prems(1,2) False Suc.prems(4) m_def True Suc.prems(3)]
      have len: \<open>length b = r\<close> using True m_le Suc.prems(3) by simp
      have rest: \<open>drop m b = []\<close> using True Suc.prems(3) by simp
      show ?thesis
        using whole bytes True len rest
        by (simp add: es_reset_now_fields es_fixed_finished_outputs_def es_objects_bytes_def)
    next
      case False
      with m_le have lt: \<open>m < r\<close> by simp
      note whole = es_fixed_loop_step_partial[OF Suc.prems(1,2) \<open>b \<noteq> []\<close> Suc.prems(4) m_def lt]
      have fixed1: \<open>es_fixed_state (st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (r - m) \<rparr>) (r - m)\<close>
        using Suc.prems(1) lt by (simp add: es_fixed_state_def)
      have size1: \<open>length (drop m b) \<le> r - m\<close> using Suc.prems(3) by simp
      have fuel1: \<open>length (drop m b) < fuel\<close> using Suc.prems(5) m_pos m_le by simp
      from Suc.IH[OF fixed1 _ size1 Suc.prems(4) fuel1]
      obtain st2 outs2 where loop2: \<open>netty_call_decode_loop variant config fuel (st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (r - m) \<rparr>) = (st2, outs2)\<close>
        \<open>netty_ds_buffer st2 = []\<close> \<open>es_objects_bytes outs2 = map netty_octet_of_byte (drop m b)\<close>
        \<open>if length (drop m b) < r - m then es_fixed_state st2 (r - m - length (drop m b)) \<and> (\<forall>obj \<in> set outs2. es_plain_content obj)
         else netty_ds_state st2 = Netty_skip_initial_line_chars \<and> es_fixed_finished_outputs outs2\<close>
        by auto
      have arith: \<open>r - m - (length b - m) = r - length b\<close> \<open>(length b - m < r - m) = (length b < r)\<close> using m_le Suc.prems(3) by arith+
      show ?thesis
      proof (cases \<open>length b < r\<close>)
        case True
        with loop2(4) arith show ?thesis
          using whole loop2 bytes by (simp add: es_objects_bytes_def es_plain_content_def)
      next
        case False
        with loop2(4) arith show ?thesis
          using whole loop2 bytes
          by (cases outs2) (simp_all add: es_objects_bytes_def es_plain_content_def es_fixed_finished_outputs_def)
      qed
    qed
  qed
qed

text \<open>
  One read (@{const netty_channel_read}) of a non-empty read_bytes of at most @{text r} bytes into an empty buffer.
\<close>

lemma es_fixed_channel_read:
  assumes \<open>es_fixed_state st r\<close> \<open>netty_ds_buffer st = []\<close> \<open>read_bytes \<noteq> []\<close> \<open>length read_bytes \<le> r\<close> \<open>0 < netty_config_max_chunk_size config\<close>
  shows \<open>\<exists>st1 outs. netty_channel_read variant config st read_bytes = (st1, outs) \<and> netty_ds_buffer st1 = [] \<and> es_objects_bytes outs = read_bytes \<and>
    (if length read_bytes < r then es_fixed_state st1 (r - length read_bytes) \<and> (\<forall>obj \<in> set outs. es_plain_content obj)
     else netty_ds_state st1 = Netty_skip_initial_line_chars \<and> es_fixed_finished_outputs outs)\<close>
proof -
  let ?st = \<open>st\<lparr> netty_ds_buffer := netty_bytes_of_string read_bytes \<rparr>\<close>
  have fixed: \<open>es_fixed_state ?st r\<close> using assms(1) by (simp add: es_fixed_state_def)
  have len: \<open>length (netty_bytes_of_string read_bytes) = length read_bytes\<close> by (simp add: netty_bytes_of_string_def)
  have bytes: \<open>map netty_octet_of_byte (netty_bytes_of_string read_bytes) = read_bytes\<close>
    by (simp add: netty_bytes_of_string_def comp_def es_octet_of_byte_of_octet)
  have eq: \<open>netty_channel_read variant config st read_bytes = netty_call_decode_loop variant config (Suc (length read_bytes)) ?st\<close>
    unfolding netty_channel_read_def netty_call_decode_def
    by (simp add: assms(2) len del: netty_call_decode_loop.simps)
  have size: \<open>length (netty_bytes_of_string read_bytes) \<le> r\<close> using len assms(4) by simp
  have fuel: \<open>length (netty_bytes_of_string read_bytes) < Suc (length read_bytes)\<close> using len by simp
  have buf: \<open>netty_ds_buffer ?st = netty_bytes_of_string read_bytes\<close> by simp
  note loop = es_fixed_loop[OF fixed buf size assms(5) fuel, of variant]
  note loop' = loop[unfolded len bytes]
  show ?thesis unfolding eq using loop' by blast
qed

lemma es_fixed_finished_outputs_append:
  assumes \<open>\<forall>obj \<in> set before. es_plain_content obj\<close> \<open>es_fixed_finished_outputs after\<close>
  shows \<open>es_fixed_finished_outputs (before @ after)\<close>
  using assms by (auto simp add: es_fixed_finished_outputs_def butlast_append)

text \<open>
  Every segmentation: the reads are non-empty and together at most @{text r} bytes.
\<close>

lemma es_fixed_read_all:
  assumes \<open>es_fixed_state st r\<close> \<open>netty_ds_buffer st = []\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close> \<open>sum_list (map length reads) \<le> r\<close>
    \<open>0 < netty_config_max_chunk_size config\<close>
  shows \<open>\<exists>st1 outs. netty_channel_read_all variant config reads st = (st1, outs) \<and> netty_ds_buffer st1 = [] \<and> es_objects_bytes outs = concat reads \<and>
    (if sum_list (map length reads) < r then es_fixed_state st1 (r - sum_list (map length reads)) \<and> (\<forall>obj \<in> set outs. es_plain_content obj)
     else netty_ds_state st1 = Netty_skip_initial_line_chars \<and> es_fixed_finished_outputs outs)\<close>
  using assms
proof (induction reads arbitrary: st r)
  case Nil
  then show ?case by (simp add: es_objects_bytes_def es_fixed_state_def)
next
  case (Cons read_bytes reads)
  have seg: \<open>read_bytes \<noteq> []\<close> \<open>length read_bytes \<le> r\<close> using Cons.prems(3,4) by (auto simp add: add_le_imp_le_left)
  from es_fixed_channel_read[OF Cons.prems(1,2) seg Cons.prems(5)]
  obtain st1 out1 where read: \<open>netty_channel_read variant config st read_bytes = (st1, out1)\<close> \<open>netty_ds_buffer st1 = []\<close> \<open>es_objects_bytes out1 = read_bytes\<close>
    \<open>if length read_bytes < r then es_fixed_state st1 (r - length read_bytes) \<and> (\<forall>obj \<in> set out1. es_plain_content obj)
     else netty_ds_state st1 = Netty_skip_initial_line_chars \<and> es_fixed_finished_outputs out1\<close> by blast
  show ?case
  proof (cases \<open>length read_bytes < r\<close>)
    case True
    with read(4) have st1: \<open>es_fixed_state st1 (r - length read_bytes)\<close> and plain1: \<open>\<forall>obj \<in> set out1. es_plain_content obj\<close> by simp_all
    have rest: \<open>sum_list (map length reads) \<le> r - length read_bytes\<close> using Cons.prems(4) by simp
    from Cons.IH[OF st1 read(2) _ rest Cons.prems(5)] Cons.prems(3)
    obtain st2 out2 where all: \<open>netty_channel_read_all variant config reads st1 = (st2, out2)\<close> \<open>netty_ds_buffer st2 = []\<close>
      \<open>es_objects_bytes out2 = concat reads\<close>
      \<open>if sum_list (map length reads) < r - length read_bytes then es_fixed_state st2 (r - length read_bytes - sum_list (map length reads)) \<and> (\<forall>obj \<in> set out2. es_plain_content obj)
       else netty_ds_state st2 = Netty_skip_initial_line_chars \<and> es_fixed_finished_outputs out2\<close> by auto
    have bytes: \<open>es_objects_bytes (out1 @ out2) = read_bytes @ concat reads\<close> using read(3) all(3) by (simp add: es_objects_bytes_def)
    show ?thesis
    proof (cases \<open>sum_list (map length reads) < r - length read_bytes\<close>)
      case True
      with all(4) show ?thesis using read(1) all(1,2) bytes plain1 \<open>length read_bytes < r\<close>
        by (auto simp add: Let_def)
    next
      case False
      with all(4) show ?thesis using read(1) all(1,2) bytes plain1 \<open>length read_bytes < r\<close>
        by (auto simp add: Let_def es_fixed_finished_outputs_append)
    qed
  next
    case False
    with seg have \<open>length read_bytes = r\<close> by simp
    with Cons.prems(3,4) have \<open>reads = []\<close> by (cases reads) simp_all
    then show ?thesis using read False by (simp add: es_objects_bytes_def)
  qed
qed

section \<open>2. The pipeline: successful contents of the request being streamed\<close>

text \<open>
  A request with a body is streaming when the content size handler is counting (it has not rejected the request), the empty chunk handler holds nothing (the request is not
  chunked, it was already handed on with its head), and the pipelining handler has the request as the current one and has not decided to close.
\<close>

definition es_body_streaming :: \<open>es_pipeline_state \<Rightarrow> bool\<close> where
  \<open>es_body_streaming p =
    (es_ps_channel_open p \<and> \<not> es_cs_ignore_content (es_ps_content_size p) \<and> es_ec_current_request (es_ps_empty_chunk p) = None \<and>
     \<not> es_pp_close_decided (es_ps_pipelining p) \<and> (\<exists>sequence request. es_pp_current_request_stream (es_ps_pipelining p) = Some (sequence, request)))\<close>

definition es_successful_content :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>es_successful_content obj =
    (es_plain_content obj \<or> (\<exists>bytes. obj = Netty_last_http_content_object bytes [] Netty_decoder_success))\<close>

lemma es_content_size_stage_passes:
  assumes \<open>es_successful_content obj\<close> \<open>\<not> es_cs_ignore_content cs\<close> \<open>es_cs_current_content_length cs + int (es_content_readable_bytes obj) \<le> es_max_content_length settings\<close>
  shows \<open>es_content_size_channel_read variant settings cs obj =
    (cs\<lparr> es_cs_current_content_length := es_cs_current_content_length cs + int (es_content_readable_bytes obj) \<rparr>, [Es_fire_channel_read (Es_decoded_object obj)])\<close>
  using assms
  by (auto simp add: es_successful_content_def es_plain_content_def es_content_size_channel_read_def es_content_size_handle_content_def Let_def)

lemma es_empty_chunk_stage_passes:
  assumes \<open>es_successful_content obj\<close> \<open>es_ec_current_request ec = None\<close>
  shows \<open>es_empty_chunk_channel_read ec (Es_decoded_object obj) = (ec, [Es_fire_channel_read (Es_decoded_object obj)])\<close>
  using assms by (auto simp add: es_successful_content_def es_plain_content_def es_empty_chunk_channel_read_def)

lemma es_pipelining_stage_streams_content:
  assumes \<open>es_successful_content obj\<close> \<open>\<not> es_pp_close_decided pp\<close> \<open>es_pp_current_request_stream pp = Some (sequence, request)\<close>
  shows \<open>es_pipelining_channel_read variant pp (Es_decoded_object obj) =
    (es_pipelining_finish_read pp obj, [Es_output (Es_request_content_to_rest sequence obj)])\<close>
  using assms
  by (auto simp add: es_successful_content_def es_plain_content_def es_pipelining_channel_read_def es_pipelining_read_content_def es_decoder_failure_cause_def
      es_content_decoder_result_def)

text \<open>
  The whole pipeline for one successful content: it is counted, passes the empty chunk handler untouched, and the pipelining handler hands it to the REST layer
  (@{const Es_request_content_to_rest}, which has no event on the connection). The channel stays open, and the request stays the current one unless this is the last content.
\<close>

definition es_pipeline_after_content :: \<open>es_pipeline_state \<Rightarrow> netty_http_object \<Rightarrow> es_pipeline_state\<close> where
  \<open>es_pipeline_after_content p obj =
    p\<lparr> es_ps_content_size := (es_ps_content_size p)\<lparr> es_cs_current_content_length := es_cs_current_content_length (es_ps_content_size p) + int (es_content_readable_bytes obj) \<rparr>,
       es_ps_pipelining := es_pipelining_finish_read (es_ps_pipelining p) obj \<rparr>\<close>

lemma es_pipeline_step_streams_content:
  assumes \<open>es_body_streaming p\<close> \<open>es_successful_content obj\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p) + int (es_content_readable_bytes obj) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>sequence. es_pipeline_step variant settings p (Es_decoder_emitted obj) = (es_pipeline_after_content p obj, [Es_request_content_to_rest sequence obj])\<close>
proof -
  obtain sequence request where stream: \<open>es_pp_current_request_stream (es_ps_pipelining p) = Some (sequence, request)\<close>
    using assms(1) by (auto simp add: es_body_streaming_def)
  have chan_open: \<open>es_ps_channel_open p\<close> and ignore: \<open>\<not> es_cs_ignore_content (es_ps_content_size p)\<close>
    and held: \<open>es_ec_current_request (es_ps_empty_chunk p) = None\<close> and undecided: \<open>\<not> es_pp_close_decided (es_ps_pipelining p)\<close>
    using assms(1) by (simp_all add: es_body_streaming_def)
  note stage1 = es_content_size_stage_passes[OF assms(2) ignore assms(3), of variant]
  note stage2 = es_empty_chunk_stage_passes[OF assms(2) held]
  note stage3 = es_pipelining_stage_streams_content[OF assms(2) undecided stream, of variant]
  show ?thesis
    using chan_open
    by (intro exI[of _ sequence])
       (simp add: es_pipeline_step_def es_content_size_receive_def es_empty_chunk_receive_def es_pipelining_receive_def es_outputs_until_close_def
          es_pipeline_after_content_def es_run_pipelining_effect_def stage1 stage2 stage3 Let_def)
qed

lemma es_body_streaming_after_plain_content:
  assumes \<open>es_body_streaming p\<close> \<open>es_plain_content obj\<close>
  shows \<open>es_body_streaming (es_pipeline_after_content p obj)\<close>
  using assms
  by (auto simp add: es_body_streaming_def es_pipeline_after_content_def es_pipelining_finish_read_def es_plain_content_def es_content_is_last_def)

lemma es_channel_open_after_content:
  \<open>es_body_streaming p \<Longrightarrow> es_ps_channel_open (es_pipeline_after_content p obj)\<close>
  by (simp add: es_body_streaming_def es_pipeline_after_content_def)

text \<open>
  A run of contents that are not the last: no output on the connection and the request is still streaming. The bound is on the bytes counted so far plus the bytes to come.
\<close>

lemma es_pipeline_run_plain_contents:
  assumes \<open>es_body_streaming p\<close> \<open>\<forall>obj \<in> set objs. es_plain_content obj\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_run variant settings p (map Es_decoder_emitted objs) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_body_streaming p1 \<and>
    es_cs_current_content_length (es_ps_content_size p1) = es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs))\<close>
  using assms
proof (induction objs arbitrary: p)
  case Nil
  then show ?case by (simp add: es_outputs_to_trace_def)
next
  case (Cons obj objs)
  have succ: \<open>es_successful_content obj\<close> using Cons.prems(2) by (simp add: es_successful_content_def)
  have budget: \<open>es_cs_current_content_length (es_ps_content_size p) + int (es_content_readable_bytes obj) \<le> es_max_content_length settings\<close>
    using Cons.prems(3) by simp
  from es_pipeline_step_streams_content[OF Cons.prems(1) succ budget, of variant]
  obtain sequence where step: \<open>es_pipeline_step variant settings p (Es_decoder_emitted obj) = (es_pipeline_after_content p obj, [Es_request_content_to_rest sequence obj])\<close> ..
  have streaming1: \<open>es_body_streaming (es_pipeline_after_content p obj)\<close> using es_body_streaming_after_plain_content Cons.prems by simp
  have count1: \<open>es_cs_current_content_length (es_ps_content_size (es_pipeline_after_content p obj)) = es_cs_current_content_length (es_ps_content_size p) + int (es_content_readable_bytes obj)\<close>
    by (simp add: es_pipeline_after_content_def)
  have plain1: \<open>\<forall>obj \<in> set objs. es_plain_content obj\<close> using Cons.prems(2) by simp
  have budget1: \<open>es_cs_current_content_length (es_ps_content_size (es_pipeline_after_content p obj)) + int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
    using Cons.prems(3) count1 by simp
  from Cons.IH[OF streaming1 plain1 budget1]
  obtain p1 outs where rest: \<open>es_pipeline_run variant settings (es_pipeline_after_content p obj) (map Es_decoder_emitted objs) = (p1, outs)\<close>
    \<open>es_outputs_to_trace outs = []\<close> \<open>es_body_streaming p1\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p1) = es_cs_current_content_length (es_ps_content_size (es_pipeline_after_content p obj)) + int (sum_list (map es_content_readable_bytes objs))\<close>
    by blast
  show ?case
    using step rest count1 by (auto simp add: es_outputs_to_trace_def)
qed

text \<open>
  The last content ends the request: the channel is still open, nothing is written. The request is no longer streaming (the next request is read afresh).
\<close>

lemma es_pipeline_run_body:
  assumes \<open>es_body_streaming p\<close> \<open>\<forall>obj \<in> set objs. es_plain_content obj\<close> \<open>es_successful_content last_obj\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes (objs @ [last_obj]))) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_run variant settings p (map Es_decoder_emitted (objs @ [last_obj])) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_ps_channel_open p1\<close>
proof -
  have budget1: \<open>es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
    using assms(4) by simp
  from es_pipeline_run_plain_contents[OF assms(1,2) budget1, of variant]
  obtain p1 outs1 where run1: \<open>es_pipeline_run variant settings p (map Es_decoder_emitted objs) = (p1, outs1)\<close> \<open>es_outputs_to_trace outs1 = []\<close>
    \<open>es_body_streaming p1\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p1) = es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs))\<close> by blast
  have budget2: \<open>es_cs_current_content_length (es_ps_content_size p1) + int (es_content_readable_bytes last_obj) \<le> es_max_content_length settings\<close>
    using run1(4) assms(4) by simp
  from es_pipeline_step_streams_content[OF run1(3) assms(3) budget2, of variant]
  obtain sequence where step: \<open>es_pipeline_step variant settings p1 (Es_decoder_emitted last_obj) = (es_pipeline_after_content p1 last_obj, [Es_request_content_to_rest sequence last_obj])\<close> ..
  have run_append: \<open>\<And>q events more. es_pipeline_run variant settings q (events @ more) =
      (case es_pipeline_run variant settings q events of (q1, out1) \<Rightarrow> (case es_pipeline_run variant settings q1 more of (q2, out2) \<Rightarrow> (q2, out1 @ out2)))\<close>
    subgoal for q events more
      by (induction events arbitrary: q) (simp_all add: split_def Let_def)
    done
  show ?thesis
    using run1 step es_channel_open_after_content[OF run1(3)]
    by (simp add: run_append es_outputs_to_trace_def)
qed

section \<open>3. The machine\<close>

text \<open>
  The invariant of a request whose body is still to come: the decoder is in the fixed-length state with @{text r} bytes to come and nothing buffered, the pipeline is streaming the
  request, and the declared length (@{text r}) still fits within the limit of the content size handler.
\<close>

definition es_fixed_body_invariant :: \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> nat \<Rightarrow> bool\<close> where
  \<open>es_fixed_body_invariant config state r =
    (es_fixed_state (es_ms_decoder state) r \<and> netty_ds_buffer (es_ms_decoder state) = [] \<and> es_body_streaming (es_ms_pipeline state) \<and>
     es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int r \<le> es_max_content_length (es_mc_pipeline_settings config) \<and>
     0 < netty_config_max_chunk_size (es_mc_decoder_config config))\<close>

lemma es_content_bytes_of_successful:
  assumes \<open>es_successful_content obj\<close>
  shows \<open>es_content_readable_bytes obj = length (es_objects_bytes [obj])\<close>
proof -
  from assms consider (plain) bytes where \<open>obj = Netty_http_content_object bytes\<close> | (last) bytes where \<open>obj = Netty_last_http_content_object bytes [] Netty_decoder_success\<close>
    by (auto simp add: es_successful_content_def es_plain_content_def)
  then show ?thesis by cases (simp_all add: es_content_readable_bytes_def es_objects_bytes_def)
qed

lemma es_sum_readable_bytes:
  assumes \<open>\<forall>obj \<in> set objs. es_successful_content obj\<close>
  shows \<open>sum_list (map es_content_readable_bytes objs) = length (es_objects_bytes objs)\<close>
  using assms
proof (induction objs)
  case Nil
  then show ?case by (simp add: es_objects_bytes_def)
next
  case (Cons obj objs)
  have head: \<open>es_content_readable_bytes obj = length (es_objects_bytes [obj])\<close> using es_content_bytes_of_successful Cons.prems by simp
  have split: \<open>es_objects_bytes (obj # objs) = es_objects_bytes [obj] @ es_objects_bytes objs\<close> by (simp add: es_objects_bytes_def)
  show ?case using Cons.IH Cons.prems head by (simp add: split)
qed

lemma es_fixed_outputs_successful:
  assumes \<open>if n < r then (\<forall>obj \<in> set outs. es_plain_content obj) else es_fixed_finished_outputs outs\<close>
  shows \<open>\<forall>obj \<in> set outs. es_successful_content obj\<close>
proof (cases \<open>n < r\<close>)
  case True
  with assms show ?thesis by (auto simp add: es_successful_content_def)
next
  case False
  then have fin: \<open>es_fixed_finished_outputs outs\<close> using assms by simp
  have eq: \<open>outs = butlast outs @ [last outs]\<close> using fin by (simp add: es_fixed_finished_outputs_def)
  have set_split: \<open>set outs = set (butlast outs @ [last outs])\<close> using eq by (rule arg_cong)
  have \<open>es_successful_content (last outs)\<close> using fin by (auto simp add: es_fixed_finished_outputs_def es_successful_content_def)
  moreover have \<open>\<forall>obj \<in> set (butlast outs). es_successful_content obj\<close> using fin by (simp add: es_fixed_finished_outputs_def es_successful_content_def)
  ultimately show ?thesis using set_split by auto
qed

subsection \<open>One read\<close>

text \<open>
  A non-empty read of at most the remaining @{text r} bytes. The machine answers with the client's bytes and nothing else; if the read does not complete the body, the invariant
  holds for the bytes still to come, otherwise the decoder has reset for the next request.
\<close>

lemma es_machine_step_fixed_body:
  assumes \<open>es_fixed_body_invariant config state r\<close> \<open>read_bytes \<noteq> []\<close> \<open>length read_bytes \<le> r\<close>
  shows \<open>\<exists>state1. es_machine_enabled state (Es_machine_client_bytes read_bytes) \<and>
    es_machine_step config state (Es_machine_client_bytes read_bytes) = (state1, [Client_bytes_received read_bytes]) \<and>
    netty_ds_buffer (es_ms_decoder state1) = [] \<and> es_ps_channel_open (es_ms_pipeline state1) \<and>
    (if length read_bytes < r then es_fixed_body_invariant config state1 (r - length read_bytes)
     else netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars)\<close>
proof -
  note inv = assms(1)[unfolded es_fixed_body_invariant_def]
  have enabled: \<open>es_machine_enabled state (Es_machine_client_bytes read_bytes)\<close>
    using inv assms(2) by (simp add: es_machine_enabled_def es_body_streaming_def)
  from es_fixed_channel_read[OF inv[THEN conjunct1] inv[THEN conjunct2, THEN conjunct1] assms(2,3) inv[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2],
      of \<open>es_mc_decoder_variant config\<close>]
  obtain st1 outs where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) read_bytes = (st1, outs)\<close>
    \<open>netty_ds_buffer st1 = []\<close> \<open>es_objects_bytes outs = read_bytes\<close>
    \<open>if length read_bytes < r then es_fixed_state st1 (r - length read_bytes) \<and> (\<forall>obj \<in> set outs. es_plain_content obj) else netty_ds_state st1 = Netty_skip_initial_line_chars \<and> es_fixed_finished_outputs outs\<close>
    by blast
  have succ: \<open>\<forall>obj \<in> set outs. es_successful_content obj\<close>
  proof (cases \<open>length read_bytes < r\<close>)
    case True
    then show ?thesis using read(4) by (simp add: es_successful_content_def)
  next
    case False
    then show ?thesis using es_fixed_outputs_successful[of \<open>length read_bytes\<close> r outs] read(4) by simp
  qed
  have total: \<open>sum_list (map es_content_readable_bytes outs) = length read_bytes\<close>
    using es_sum_readable_bytes[OF succ] read(3) by simp
  have budget: \<open>es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes outs)) \<le> es_max_content_length (es_mc_pipeline_settings config)\<close>
    using inv total assms(3) by simp
  have streaming: \<open>es_body_streaming (es_ms_pipeline state)\<close> using inv by simp
  show ?thesis
  proof (cases \<open>length read_bytes < r\<close>)
    case True
    have plain: \<open>\<forall>obj \<in> set outs. es_plain_content obj\<close> using read(4) True by simp
    from es_pipeline_run_plain_contents[OF streaming plain budget]
    obtain p1 outs1 where run: \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted outs) = (p1, outs1)\<close>
      \<open>es_outputs_to_trace outs1 = []\<close> \<open>es_body_streaming p1\<close>
      \<open>es_cs_current_content_length (es_ps_content_size p1) = es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes outs))\<close>
      by blast
    have step: \<open>es_machine_step config state (Es_machine_client_bytes read_bytes) =
      (\<lparr> es_ms_decoder = st1, es_ms_pipeline = p1 \<rparr>, [Client_bytes_received read_bytes])\<close>
      using read(1) run by (simp add: es_machine_step_def es_machine_step_client_bytes_def)
    have inv1: \<open>es_fixed_body_invariant config \<lparr> es_ms_decoder = st1, es_ms_pipeline = p1 \<rparr> (r - length read_bytes)\<close>
      using read(2,4) True run(3,4) total inv assms(3) by (simp add: es_fixed_body_invariant_def)
    show ?thesis using enabled step read(2) run(3) inv1 True by (auto simp add: es_body_streaming_def)
  next
    case False
    have fin: \<open>netty_ds_state st1 = Netty_skip_initial_line_chars\<close> \<open>es_fixed_finished_outputs outs\<close> using read(4) False by simp_all
    have shape: \<open>outs = butlast outs @ [last outs]\<close> \<open>\<forall>obj \<in> set (butlast outs). es_plain_content obj\<close> \<open>es_successful_content (last outs)\<close>
      using fin(2) by (simp_all add: es_fixed_finished_outputs_def es_successful_content_def)
    have budget': \<open>es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes (butlast outs @ [last outs]))) \<le> es_max_content_length (es_mc_pipeline_settings config)\<close>
      using budget shape(1) by simp
    from es_pipeline_run_body[OF streaming shape(2,3) budget']
    obtain p1 outs1 where run: \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted (butlast outs @ [last outs])) = (p1, outs1)\<close>
      \<open>es_outputs_to_trace outs1 = []\<close> \<open>es_ps_channel_open p1\<close> by blast
    have step: \<open>es_machine_step config state (Es_machine_client_bytes read_bytes) =
      (\<lparr> es_ms_decoder = st1, es_ms_pipeline = p1 \<rparr>, [Client_bytes_received read_bytes])\<close>
      using read(1) run shape(1) by (simp add: es_machine_step_def es_machine_step_client_bytes_def)
    show ?thesis using enabled step read(2) run(3) fin(1) False by simp
  qed
qed

subsection \<open>Every segmentation\<close>

lemma es_machine_run_fixed_body:
  assumes \<open>es_fixed_body_invariant config state r\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close> \<open>sum_list (map length reads) \<le> r\<close>
  shows \<open>\<exists>state1. es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads) \<and>
    es_ps_channel_open (es_ms_pipeline state1) \<and> netty_ds_buffer (es_ms_decoder state1) = [] \<and>
    (if sum_list (map length reads) < r then es_fixed_body_invariant config state1 (r - sum_list (map length reads))
     else netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars)\<close>
  using assms
proof (induction reads arbitrary: state trace r)
  case Nil
  then show ?case using Nil.prems(1) by (auto simp add: es_fixed_body_invariant_def es_fixed_state_def es_body_streaming_def)
next
  case (Cons read_bytes reads)
  have first: \<open>read_bytes \<noteq> []\<close> \<open>length read_bytes \<le> r\<close> using Cons.prems(2,3) by simp_all
  from es_machine_step_fixed_body[OF Cons.prems(1) first]
  obtain state2 where step: \<open>es_machine_enabled state (Es_machine_client_bytes read_bytes)\<close>
    \<open>es_machine_step config state (Es_machine_client_bytes read_bytes) = (state2, [Client_bytes_received read_bytes])\<close>
    \<open>netty_ds_buffer (es_ms_decoder state2) = []\<close> \<open>es_ps_channel_open (es_ms_pipeline state2)\<close>
    \<open>if length read_bytes < r then es_fixed_body_invariant config state2 (r - length read_bytes) else netty_ds_state (es_ms_decoder state2) = Netty_skip_initial_line_chars\<close>
    by blast
  show ?case
  proof (cases \<open>length read_bytes < r\<close>)
    case True
    have rest: \<open>sum_list (map length reads) \<le> r - length read_bytes\<close> using Cons.prems(3) by simp
    from Cons.IH[OF _ _ rest, of state2 \<open>trace @ [Client_bytes_received read_bytes]\<close>] step(5) True Cons.prems(2)
    obtain state1 where \<open>es_machine_run_from config state2 (trace @ [Client_bytes_received read_bytes]) (map Es_machine_client_bytes reads) =
        Some (state1, (trace @ [Client_bytes_received read_bytes]) @ map Client_bytes_received reads)\<close>
      \<open>es_ps_channel_open (es_ms_pipeline state1)\<close> \<open>netty_ds_buffer (es_ms_decoder state1) = []\<close>
      \<open>if sum_list (map length reads) < r - length read_bytes then es_fixed_body_invariant config state1 (r - length read_bytes - sum_list (map length reads))
       else netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars\<close> by auto
    then show ?thesis using step True by (auto split: if_splits simp add: diff_diff_left add.commute)
  next
    case False
    have len: \<open>length read_bytes = r\<close> using first(2) False by simp
    have \<open>sum_list (map length reads) = 0\<close> using Cons.prems(3) len by simp
    then have \<open>reads = []\<close> using Cons.prems(2) by (cases reads) simp_all
    then show ?thesis using step False by simp
  qed
qed

section \<open>4. C2 and C3 for a Content-Length body\<close>

text \<open>
  \<^bold>\<open>C2 (complete body).\<close> The client sends exactly the declared @{text r} bytes, in any segmentation into non-empty reads. The machine's trace is only the client's reads (no
  response, no close), the channel is open and the decoder is ready for the next request. The decoder's emission of the last content is part of the proof
  (@{text es_fixed_read_all}); the REST layer sees the content through @{const Es_request_content_to_rest}.

  \<^bold>\<open>C3 (incomplete body).\<close> The client sends fewer than @{text r} bytes. The trace is again only the client's reads, and the invariant still holds with the remaining bytes, so
  the machine keeps waiting without having answered. A response before the body is complete can then only come from the REST layer (K-EARLY, T2); the syntax layer is silent.
\<close>

theorem es_c2_fixed_body_complete:
  assumes \<open>es_fixed_body_invariant config state r\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close> \<open>sum_list (map length reads) = r\<close>
  shows \<open>\<exists>state1. es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads) \<and>
    es_ps_channel_open (es_ms_pipeline state1) \<and> netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars\<close>
proof -
  note inv = assms(1)[unfolded es_fixed_body_invariant_def es_fixed_state_def]
  from es_machine_run_fixed_body[OF assms(1,2)] assms(3)
  obtain state1 where \<open>es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads)\<close>
    \<open>es_ps_channel_open (es_ms_pipeline state1)\<close> \<open>netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars\<close> by fastforce
  then show ?thesis by blast
qed

theorem es_c3_fixed_body_incomplete:
  assumes \<open>es_fixed_body_invariant config state r\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close> \<open>sum_list (map length reads) < r\<close>
  shows \<open>\<exists>state1. es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads) \<and>
    es_fixed_body_invariant config state1 (r - sum_list (map length reads))\<close>
proof -
  from es_machine_run_fixed_body[OF assms(1,2)] assms(3)
  obtain state1 where \<open>es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads)\<close>
    \<open>es_fixed_body_invariant config state1 (r - sum_list (map length reads))\<close> by fastforce
  then show ?thesis by blast
qed

section \<open>5. Entering the body: discharging the invariant\<close>

text \<open>
  The head theorem (@{text es_head_accepted_for_all_segmentations}) says that the request is emitted. This section shows what the decoder and the pipeline look like \<^emph>\<open>after\<close>
  that emission, for a request framed by a positive Content-Length: the decoder is in @{const Netty_read_fixed_length_content} with the declared length to come
  (@{text es_head_completion_enters_fixed_body}), and the pipeline is streaming the request with a zero count (@{text es_pipeline_step_starts_streaming}). Together
  they give @{text es_fixed_body_invariant} (@{text es_c2_content_length_request}).

  What is still a premise: that the decoder's buffer is empty after the emission (the head ends at the end of the read; bytes after the head in the same read
  are the next request or the body's first bytes, see the open items in the overview) and that the emission is the decoder step of
  @{const netty_decode_read_header} for the header block of the request (the loop that leads there is @{text es_ok_call_decode_loop_in_head_phase}, which does not expose the
  post-state).
\<close>

lemma es_head_completion_enters_fixed_body:
  assumes \<open>netty_read_headers variant config st = (st1, Netty_headers_next Netty_read_fixed_length_content)\<close> \<open>netty_ds_content_length st1 = int r\<close> \<open>0 < r\<close>
    \<open>es_message_ok st1\<close>
  shows \<open>\<exists>st3 request. netty_decode_read_header variant config st = (st3, [Netty_http_request_object request]) \<and> netty_req_result request = Netty_decoder_success \<and>
    es_fixed_state st3 r \<and> netty_ds_buffer st3 = netty_ds_buffer st1\<close>
proof -
  obtain m where message: \<open>netty_ds_message st1 = Some m\<close> and ok: \<open>netty_req_result m = Netty_decoder_success\<close>
    using assms(4) by (cases \<open>netty_ds_message st1\<close>) (auto simp add: es_message_ok_def es_message_head_def)
  show ?thesis
    using assms(1-3) message ok
    by (simp add: netty_decode_read_header_def Let_def netty_add_current_message_def netty_is_decoding_request_def es_fixed_state_def)
qed

lemma es_pipeline_step_starts_streaming:
  assumes \<open>netty_req_result request = Netty_decoder_success\<close> \<open>es_transport_lets_request_through variant settings request\<close>
    \<open>\<not> netty_is_transfer_encoding_chunked (netty_req_headers request)\<close> \<open>\<not> netty_req_full request\<close>
  shows \<open>\<exists>state1 outputs. es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, outputs) \<and>
    es_body_streaming state1 \<and> es_cs_current_content_length (es_ps_content_size state1) = 0 \<and> es_outputs_to_trace outputs = []\<close>
proof -
  from es_pipeline_step_lets_request_through[OF assms(1,2)]
  obtain state1 outputs where step: \<open>es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, outputs)\<close>
    \<open>es_outputs_to_trace outputs = []\<close> by blast
  from assms(2) obtain content_length where
    expect: \<open>es_content_size_expect_value variant request = None\<close>
    and length: \<open>es_http_util_get_content_length request (- 1) = Netty_returns content_length\<close> \<open>content_length \<le> es_max_content_length settings\<close>
    and parse: \<open>\<not> es_rest_request_parse_fails settings request\<close>
    unfolding es_transport_lets_request_through_def by blast
  have within_limit: \<open>\<not> es_max_content_length settings < content_length\<close> using length(2) by simp
  have \<open>es_body_streaming state1 \<and> es_cs_current_content_length (es_ps_content_size state1) = 0\<close>
    using step(1) assms(1,3,4) expect length(1) within_limit parse
    by (auto simp add: Let_def es_pipeline_step_def es_pipeline_initial_state_def es_content_size_receive_def es_content_size_channel_read_def
        es_content_size_handle_request_def es_content_size_accept_request_def es_content_size_initial_state_def
        es_run_content_size_effects_def es_empty_chunk_receive_def es_empty_chunk_channel_read_def es_pipelining_receive_def
        es_pipelining_channel_read_def es_pipelining_read_request_def es_pipelining_initial_state_def es_pipelining_finish_read_def
        es_incoming_request_def es_handle_incoming_request_def es_body_streaming_def
        es_dispatch_request_def es_transport_initial_state_def es_outputs_until_close_def es_output_to_trace_def es_outputs_to_trace_def
        es_empty_chunk_initial_state_def es_run_pipelining_effects_def es_run_transport_effects_def es_run_transport_effect_def
        es_run_pipelining_effect_def es_run_empty_chunk_effects_def es_content_is_last_def)
  then show ?thesis using step by blast
qed

theorem es_c2_content_length_request:
  fixes config :: es_machine_config
  assumes \<open>netty_read_headers (es_mc_decoder_variant config) (es_mc_decoder_config config) st = (st1, Netty_headers_next Netty_read_fixed_length_content)\<close>
    \<open>netty_ds_content_length st1 = int r\<close> \<open>0 < r\<close> \<open>es_message_ok st1\<close> \<open>netty_ds_buffer st1 = []\<close>
    \<open>0 < netty_config_max_chunk_size (es_mc_decoder_config config)\<close>
    \<open>\<And>request. netty_req_result request = Netty_decoder_success \<Longrightarrow>
      es_transport_lets_request_through (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) request \<and>
      \<not> netty_is_transfer_encoding_chunked (netty_req_headers request) \<and> \<not> netty_req_full request \<and>
      es_http_util_get_content_length request (- 1) = Netty_returns (int r)\<close>
  shows \<open>\<exists>st3 request state1 outputs.
    netty_decode_read_header (es_mc_decoder_variant config) (es_mc_decoder_config config) st = (st3, [Netty_http_request_object request]) \<and>
    es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, outputs) \<and>
    es_outputs_to_trace outputs = [] \<and> es_fixed_body_invariant config \<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr> r\<close>
proof -
  from es_head_completion_enters_fixed_body[OF assms(1-4)]
  obtain st3 request where
    decoded: \<open>netty_decode_read_header (es_mc_decoder_variant config) (es_mc_decoder_config config) st = (st3, [Netty_http_request_object request])\<close>
    and ok: \<open>netty_req_result request = Netty_decoder_success\<close> and fixed: \<open>es_fixed_state st3 r\<close> and buffer: \<open>netty_ds_buffer st3 = netty_ds_buffer st1\<close> by blast
  from assms(7)[OF ok] have through: \<open>es_transport_lets_request_through (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) request\<close>
    and not_chunked: \<open>\<not> netty_is_transfer_encoding_chunked (netty_req_headers request)\<close> and not_full: \<open>\<not> netty_req_full request\<close>
    and length: \<open>es_http_util_get_content_length request (- 1) = Netty_returns (int r)\<close> by blast+
  from through length have within: \<open>int r \<le> es_max_content_length (es_mc_pipeline_settings config)\<close>
    by (auto simp add: es_transport_lets_request_through_def)
  from es_pipeline_step_starts_streaming[OF ok through not_chunked not_full]
  obtain state1 outputs where
    step: \<open>es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, outputs)\<close>
    \<open>es_body_streaming state1\<close> \<open>es_cs_current_content_length (es_ps_content_size state1) = 0\<close> \<open>es_outputs_to_trace outputs = []\<close> by blast
  have \<open>es_fixed_body_invariant config \<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr> r\<close>
    using fixed buffer assms(5,6) step(2,3) within by (simp add: es_fixed_body_invariant_def)
  then show ?thesis using decoded step(1,4) by blast
qed

lemma es_machine_run_from_append:
  \<open>es_machine_run_from config state trace (xs @ ys) =
    (case es_machine_run_from config state trace xs of None \<Rightarrow> None | Some (state1, trace1) \<Rightarrow> es_machine_run_from config state1 trace1 ys)\<close>
  by (induction xs arbitrary: state trace) (auto split: prod.splits)

section \<open>6. C2 for a request with a Content-Length body, from the client's bytes\<close>

text \<open>
  \<^bold>\<open>Statement.\<close> The client's bytes are exactly an acceptable head (the premises of @{text es_c2_head_machine}) in any segmentation into non-empty reads, and the header block
  frames a body of a positive number @{text r} of bytes by Content-Length. Then the machine, run on the reads, produces only the client's reads as trace (no response, no close), and the state
  afterwards satisfies @{const es_fixed_body_invariant} for @{text r}: the decoder awaits the @{text r} bytes with nothing buffered, and the pipeline is streaming the request.
  Together with @{text es_c2_fixed_body_complete} and @{text es_c3_fixed_body_incomplete} this covers a complete Content-Length request from the first byte.

  \<^bold>\<open>Premises.\<close> Besides the head premises and the REST-layer contract (the transport lets the request through), @{text framing} says that the header block that is read is framed by
  Content-Length @{text r} (the next state is @{const Netty_read_fixed_length_content} and the content length is @{text r}). It is stated for every header block read, not derived from the
  field lines. The request ends with its head (nothing follows the empty line); bytes after the head in the same read are not covered here (open item).
\<close>

theorem es_c2_content_length_request_from_bytes:
  fixes config :: es_machine_config
  assumes \<open>netty_bytes_of_string (concat segments) = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # [])\<close>
    \<open>\<forall>segment \<in> set segments. segment \<noteq> []\<close>
    \<open>es_ok_request_line (es_mc_decoder_variant config) (netty_ds_line_parser (es_ms_decoder (es_machine_initial_state config))) line\<close>
    \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>es_ok_stage_block (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder (es_machine_initial_state config)) line block\<close>
    \<open>netty_default_strict_crlf_check (es_mc_decoder_config config) = Some strict_exception\<close> \<open>netty_config_chunked_supported (es_mc_decoder_config config)\<close>
    \<open>\<And>st_pre st1 next_state. netty_read_headers (es_mc_decoder_variant config) (es_mc_decoder_config config) st_pre = (st1, Netty_headers_next next_state) \<Longrightarrow> es_message_ok st1 \<Longrightarrow>
      next_state = Netty_read_fixed_length_content \<and> netty_ds_content_length st1 = int r\<close>
    \<open>0 < r\<close> \<open>0 < netty_config_max_chunk_size (es_mc_decoder_config config)\<close>
    \<open>\<And>request. netty_req_result request = Netty_decoder_success \<Longrightarrow>
      es_transport_lets_request_through (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) request \<and>
      \<not> netty_is_transfer_encoding_chunked (netty_req_headers request) \<and> \<not> netty_req_full request \<and>
      es_http_util_get_content_length request (- 1) = Netty_returns (int r)\<close>
  shows \<open>\<exists>state1. es_machine_run config (map Es_machine_client_bytes segments) = Some (state1, map Client_bytes_received segments) \<and> es_fixed_body_invariant config state1 r\<close>
proof -
  let ?variant = \<open>es_mc_decoder_variant config\<close> and ?config = \<open>es_mc_decoder_config config\<close>
  have initial_decoder: \<open>es_ms_decoder (es_machine_initial_state config) = netty_initial_decoder_state ?variant ?config\<close> by (simp add: es_machine_initial_state_def)
  have initial_pipeline: \<open>es_ms_pipeline (es_machine_initial_state config) = es_pipeline_initial_state\<close> by (simp add: es_machine_initial_state_def)
  have request_line: \<open>es_ok_request_line ?variant (netty_ds_line_parser (netty_initial_decoder_state ?variant ?config)) line\<close> using assms(3) initial_decoder by simp
  have stage: \<open>es_ok_stage_block ?variant ?config (netty_initial_decoder_state ?variant ?config) line block\<close> using assms(5) initial_decoder by simp
  have phase: \<open>es_ok_head_phase ?variant ?config (netty_initial_decoder_state ?variant ?config) (netty_bytes_of_string (concat segments)) line block []\<close>
    using assms(1) request_line assms(4) stage by (simp add: es_ok_head_phase_def es_ok_initial_phase_def netty_initial_decoder_state_def)
  have no_lf: \<open>10 \<notin> set (netty_ds_buffer (netty_initial_decoder_state ?variant ?config))\<close> by (simp add: netty_initial_decoder_state_def)
  from es_ok_read_all_head_post_state[OF phase no_lf assms(6,7)]
  obtain before segment after read_state st_pre st1 next_state where
    split: \<open>segments = before @ segment # after\<close> and before: \<open>netty_channel_read_all ?variant ?config before (netty_initial_decoder_state ?variant ?config) = (read_state, [])\<close>
    and headers: \<open>netty_read_headers ?variant ?config st_pre = (st1, Netty_headers_next next_state)\<close> \<open>es_message_ok st1\<close> \<open>netty_ds_buffer st1 = []\<close>
    and read: \<open>netty_channel_read ?variant ?config read_state segment = netty_decode_read_header ?variant ?config st_pre\<close>
    and after_blank: \<open>\<forall>s \<in> set after. s = []\<close> by blast
  have after_empty: \<open>after = []\<close> using assms(2) split after_blank by (cases after) auto
  have nonempty: \<open>\<forall>segment \<in> set before. segment \<noteq> []\<close> and segment_nonempty: \<open>segment \<noteq> []\<close> using assms(2) split by auto
  from assms(8)[OF headers(1,2)] have framing: \<open>next_state = Netty_read_fixed_length_content\<close> \<open>netty_ds_content_length st1 = int r\<close> by simp_all
  from es_c2_content_length_request[of config st_pre st1 r, OF _ _ assms(9) headers(2,3) assms(10) assms(11)] headers(1) framing
  obtain st3 request state1 outputs where
    decoded: \<open>netty_decode_read_header ?variant ?config st_pre = (st3, [Netty_http_request_object request])\<close>
    and step: \<open>es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, outputs)\<close>
    and trace: \<open>es_outputs_to_trace outputs = []\<close> and invariant: \<open>es_fixed_body_invariant config \<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr> r\<close> by blast
  let ?state_b = \<open>\<lparr> es_ms_decoder = read_state, es_ms_pipeline = es_pipeline_initial_state \<rparr> :: es_machine_state\<close>
  have run_before: \<open>es_machine_run_from config (es_machine_initial_state config) [] (map Es_machine_client_bytes before) = Some (?state_b, map Client_bytes_received before)\<close>
    using es_machine_run_segments_without_objects[of config before \<open>es_machine_initial_state config\<close> read_state \<open>[]\<close>] before nonempty
    by (simp add: initial_decoder initial_pipeline es_machine_initial_state_def es_pipeline_initial_state_def)
  have enabled: \<open>es_machine_enabled ?state_b (Es_machine_client_bytes segment)\<close>
    using segment_nonempty by (simp add: es_machine_enabled_def es_pipeline_initial_state_def es_pipelining_initial_state_def)
  have last: \<open>es_machine_step config ?state_b (Es_machine_client_bytes segment) = (\<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr>, [Client_bytes_received segment])\<close>
    using read decoded step trace by (simp add: es_machine_step_def es_machine_step_client_bytes_def)
  have \<open>es_machine_run config (map Es_machine_client_bytes segments) = Some (\<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr>, map Client_bytes_received segments)\<close>
    using split after_empty run_before enabled last unfolding es_machine_run_def by (simp add: es_machine_run_from_append)
  then show ?thesis using invariant by blast
qed

section \<open>7. C3 for the head phase: a proper prefix of a head gets no response\<close>

text \<open>
  \<^bold>\<open>Statement.\<close> The client has sent the reads @{text segs}, and the bytes still to come (@{text rest}, nonempty) would complete an acceptable head (the premises of
  @{text es_c2_head_machine}). In any segmentation, the decoder emits nothing for @{text segs}: the machine's trace is only the client's reads (no response, no close), the pipeline is
  untouched and the channel is open. This is the converse view of @{text es_ok_read_all_head_post_state}: the request is emitted only by the read that delivers the last byte of the head
  (all later reads are empty), so a read that leaves bytes of the head outstanding cannot emit it. The syntax layer is therefore silent on a proper prefix of an acceptable head.

  What it does not say: a prefix of a head that is \<^emph>\<open>not\<close> acceptable can be rejected early (that is C1, which fires as soon as the defect has arrived).
\<close>

theorem es_c3_head_prefix_machine:
  fixes config :: es_machine_config
  assumes \<open>netty_bytes_of_string (concat (segs @ [rest])) = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # [])\<close>
    \<open>\<forall>segment \<in> set segs. segment \<noteq> []\<close> \<open>rest \<noteq> []\<close>
    \<open>es_ok_request_line (es_mc_decoder_variant config) (netty_ds_line_parser (es_ms_decoder (es_machine_initial_state config))) line\<close>
    \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>es_ok_stage_block (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder (es_machine_initial_state config)) line block\<close>
    \<open>netty_default_strict_crlf_check (es_mc_decoder_config config) = Some strict_exception\<close> \<open>netty_config_chunked_supported (es_mc_decoder_config config)\<close>
  shows \<open>\<exists>decoder1. es_machine_run config (map Es_machine_client_bytes segs)
      = Some (\<lparr> es_ms_decoder = decoder1, es_ms_pipeline = es_pipeline_initial_state \<rparr>, map Client_bytes_received segs) \<and>
    es_ps_channel_open es_pipeline_initial_state\<close>
proof -
  let ?variant = \<open>es_mc_decoder_variant config\<close> and ?config = \<open>es_mc_decoder_config config\<close>
  have initial_decoder: \<open>es_ms_decoder (es_machine_initial_state config) = netty_initial_decoder_state ?variant ?config\<close> by (simp add: es_machine_initial_state_def)
  have initial_pipeline: \<open>es_ms_pipeline (es_machine_initial_state config) = es_pipeline_initial_state\<close> by (simp add: es_machine_initial_state_def)
  have request_line: \<open>es_ok_request_line ?variant (netty_ds_line_parser (netty_initial_decoder_state ?variant ?config)) line\<close> using assms(4) initial_decoder by simp
  have stage: \<open>es_ok_stage_block ?variant ?config (netty_initial_decoder_state ?variant ?config) line block\<close> using assms(6) initial_decoder by simp
  have phase: \<open>es_ok_head_phase ?variant ?config (netty_initial_decoder_state ?variant ?config) (netty_bytes_of_string (concat (segs @ [rest]))) line block []\<close>
    using assms(1) request_line assms(5) stage by (simp add: es_ok_head_phase_def es_ok_initial_phase_def netty_initial_decoder_state_def)
  have no_lf: \<open>10 \<notin> set (netty_ds_buffer (netty_initial_decoder_state ?variant ?config))\<close> by (simp add: netty_initial_decoder_state_def)
  from es_ok_read_all_head_post_state[OF phase no_lf assms(7,8)]
  obtain before segment after read_state where
    split: \<open>segs @ [rest] = before @ segment # after\<close> and before: \<open>netty_channel_read_all ?variant ?config before (netty_initial_decoder_state ?variant ?config) = (read_state, [])\<close>
    and after_blank: \<open>\<forall>s \<in> set after. s = []\<close> by blast
  have after_empty: \<open>after = []\<close>
  proof (cases after rule: rev_cases)
    case Nil
    then show ?thesis .
  next
    case (snoc init last)
    with split after_blank assms(3) show ?thesis by simp
  qed
  with split have before_segs: \<open>before = segs\<close> by simp
  have channel_open: \<open>es_ps_channel_open (es_ms_pipeline (es_machine_initial_state config))\<close>
    by (simp add: es_machine_initial_state_def es_pipeline_initial_state_def es_pipelining_initial_state_def)
  have run: \<open>es_machine_run_from config (es_machine_initial_state config) [] (map Es_machine_client_bytes segs) =
      Some ((es_machine_initial_state config)\<lparr> es_ms_decoder := read_state \<rparr>, [] @ map Client_bytes_received segs)\<close>
    using es_machine_run_segments_without_objects[of config segs \<open>es_machine_initial_state config\<close> read_state \<open>[]\<close>] before before_segs assms(2) channel_open initial_decoder
    by simp
  then show ?thesis using channel_open initial_pipeline
    by (intro exI[of _ read_state]) (simp add: es_machine_run_def es_machine_initial_state_def es_pipeline_initial_state_def es_pipelining_initial_state_def)
qed

end
