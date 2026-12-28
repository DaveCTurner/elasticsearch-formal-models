theory Elasticsearch_Http_Chunked_Defect_Machine
  imports Elasticsearch_Http_Chunked_Doom Elasticsearch_Http_Chunked_Machine Elasticsearch_Http_Conformance_T2
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>C1 for a defective chunked body, at the machine, for every segmentation.\<close> @{text Elasticsearch_Http_Chunked_Doom} shows that the decoder, fed a chunked body whose chunk-size
  line is invalid, emits well-formed contents and then one failed last content, whatever the segmentation. @{text Elasticsearch_Http_Conformance_T2} shows what the pipeline does with a
  failed content (AF-02): the 400 with @{verbatim \<open>Connection: close\<close>} and the close. This theory joins the two for the machine of the assumed fixes (@{const es_machine_assumed_fixes}).

  \<^enum> Section 1, the pipeline: a pipeline that holds the chunked request (before the first content) or streams it (@{text es_fresh_stream}) runs the well-formed contents silently
    (@{text es_doom_pipeline_plain}), and then the failed content makes it write the 400 and close (@{text es_doom_pipeline_failure}).
  \<^enum> Section 2, one read: the invariant @{text es_doom_machine_inv} (the decoder is on the way to the defect, the pipeline is held or fresh, the payload before the defect is within the limit
    of the content size handler) either holds again after the read with a trace that is only the client's bytes, or the read ends with the 400 and the close (@{text es_machine_step_doom_read}).
  \<^enum> Section 3, every segmentation: the machine run on any non-empty reads of a defective body reaches the 400 and the close in one of the reads (@{text es_c1_chunked_defect_machine}). The
    trace satisfies the weak conclusion @{const es_body_defect_closed} that T2 makes of a body defect (@{text es_c1_chunked_defect_body_defect_closed}).

  \<^bold>\<open>Premises and limits.\<close> The REST layer has given no response before the defect (the pipeline is fresh or held: the request's response is the next to be written, nothing is queued); the
  request is the first of the connection (the pipeline state after the head is a premise, as in @{text Elasticsearch_Http_Chunked_Machine}); the defect is the one delimited in the decoder
  theory (an invalid chunk-size line or chunk extension); when the request is still held the payload before the defect is positive (a failure of the very first size line is not covered: there the
  failed content is the first content, which releases the request first); nothing follows the failed body in the client's input that matters, as the channel is closed.
\<close>

section \<open>1. The pipeline\<close>

text \<open>
  The pipeline is \<^emph>\<open>fresh\<close> when it streams a request whose response is the next to be written with nothing queued and no close decided: this is the state to which the first well-formed content
  of a chunked body brings the held pipeline, and which further plain contents keep. It is the state in which @{text es_t2_pipeline_ready} holds.
\<close>

definition es_fresh_stream :: \<open>es_pipeline_state \<Rightarrow> bool\<close> where
  \<open>es_fresh_stream p =
    (es_body_streaming p \<and>
     (\<exists>sequence request. es_pp_current_request_stream (es_ps_pipelining p) = Some (sequence, request) \<and> es_pp_write_sequence (es_ps_pipelining p) = sequence \<and>
       es_pp_holding_queue (es_ps_pipelining p) = []))\<close>

lemma es_fresh_stream_after_plain:
  assumes \<open>es_fresh_stream p\<close> \<open>es_plain_content obj\<close>
  shows \<open>es_fresh_stream (es_pipeline_after_content p obj)\<close>
proof -
  have \<open>es_body_streaming (es_pipeline_after_content p obj)\<close> using assms es_fresh_stream_def es_body_streaming_after_plain_content by blast
  moreover have \<open>es_ps_pipelining (es_pipeline_after_content p obj) = es_ps_pipelining p\<close>
    using assms(2) by (auto simp add: es_pipeline_after_content_def es_pipelining_finish_read_def es_plain_content_def es_content_is_last_def)
  ultimately show ?thesis using assms(1) by (simp add: es_fresh_stream_def)
qed

lemma es_fresh_run_plain:
  assumes \<open>es_fresh_stream p\<close> \<open>\<forall>obj \<in> set objs. es_plain_content obj\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_run variant settings p (map Es_decoder_emitted objs) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_fresh_stream p1 \<and>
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
  from es_pipeline_step_streams_content[OF Cons.prems(1)[unfolded es_fresh_stream_def, THEN conjunct1] succ budget, of variant]
  obtain sequence where step: \<open>es_pipeline_step variant settings p (Es_decoder_emitted obj) = (es_pipeline_after_content p obj, [Es_request_content_to_rest sequence obj])\<close> ..
  have fresh1: \<open>es_fresh_stream (es_pipeline_after_content p obj)\<close> using es_fresh_stream_after_plain Cons.prems by simp
  have count1: \<open>es_cs_current_content_length (es_ps_content_size (es_pipeline_after_content p obj)) = es_cs_current_content_length (es_ps_content_size p) + int (es_content_readable_bytes obj)\<close>
    by (simp add: es_pipeline_after_content_def)
  have plain1: \<open>\<forall>obj \<in> set objs. es_plain_content obj\<close> using Cons.prems(2) by simp
  have budget1: \<open>es_cs_current_content_length (es_ps_content_size (es_pipeline_after_content p obj)) + int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
    using Cons.prems(3) count1 by simp
  from Cons.IH[OF fresh1 plain1 budget1]
  obtain p1 outs where rest: \<open>es_pipeline_run variant settings (es_pipeline_after_content p obj) (map Es_decoder_emitted objs) = (p1, outs)\<close>
    \<open>es_outputs_to_trace outs = []\<close> \<open>es_fresh_stream p1\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p1) = es_cs_current_content_length (es_ps_content_size (es_pipeline_after_content p obj)) + int (sum_list (map es_content_readable_bytes objs))\<close>
    by blast
  show ?case
    using step rest count1 by (auto simp add: es_outputs_to_trace_def)
qed

text \<open>
  The first well-formed content of a chunked body, from the held pipeline: it releases the request (to the REST layer) and leaves the pipeline fresh, with the content counted. This is
  @{text es_pipeline_step_releases_chunked_request} with the position of the pipelining handler spelt out.
\<close>

lemma es_held_releases_plain_fresh:
  assumes \<open>es_chunk_held settings request p\<close> \<open>es_plain_content obj\<close> \<open>int (es_content_readable_bytes obj) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_step variant settings p (Es_decoder_emitted obj) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_fresh_stream p1 \<and>
    es_cs_current_content_length (es_ps_content_size p1) = int (es_content_readable_bytes obj)\<close>
proof -
  note held = assms(1)[unfolded es_chunk_held_def]
  from assms(2) obtain bytes where obj: \<open>obj = Netty_http_content_object bytes\<close> by (auto simp add: es_plain_content_def)
  have released: \<open>es_released_request request obj = request\<close> using obj by (simp add: es_released_request_def es_content_is_last_def)
  have parse: \<open>\<not> es_rest_request_parse_fails settings (es_released_request request obj)\<close> using held released by simp
  have within_limit: \<open>\<not> es_max_content_length settings < int (length bytes)\<close> using assms(3) obj by (simp add: es_content_readable_bytes_def)
  show ?thesis
    using held obj parse within_limit released
    by (simp add: Let_def es_pipeline_step_def es_held_pipeline_def es_pipeline_initial_state_def es_content_size_receive_def es_content_size_channel_read_def
        es_content_size_handle_content_def es_run_content_size_effects_def es_empty_chunk_receive_def es_empty_chunk_channel_read_def
        es_run_empty_chunk_effects_def es_pipelining_receive_def es_pipelining_channel_read_def es_pipelining_read_request_def
        es_pipelining_read_content_def es_pipelining_finish_read_def es_pipelining_initial_state_def es_content_size_initial_state_def
        es_set_transfer_encoding_not_chunked_keeps_result es_content_is_last_def es_content_readable_bytes_def es_run_pipelining_effects_def es_run_pipelining_effect_def
        es_incoming_request_def es_handle_incoming_request_def es_dispatch_request_def es_transport_initial_state_def es_run_transport_effects_def
        es_run_transport_effect_def es_outputs_until_close_def es_output_to_trace_def es_outputs_to_trace_def es_body_streaming_def es_fresh_stream_def
        es_decoder_failure_cause_def es_content_decoder_result_def es_empty_chunk_initial_state_def)
qed

text \<open>
  Well-formed contents from a held or fresh pipeline: nothing is written. If there is at least one content the pipeline is fresh afterwards; without a content nothing changes.
\<close>

lemma es_doom_pipeline_plain:
  assumes \<open>(\<exists>request. es_chunk_held settings request p) \<or> es_fresh_stream p\<close> \<open>\<forall>obj \<in> set objs. es_plain_content obj\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_run variant settings p (map Es_decoder_emitted objs) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and>
    es_cs_current_content_length (es_ps_content_size p1) = es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs)) \<and>
    ((objs = [] \<and> p1 = p) \<or> (objs \<noteq> [] \<and> es_fresh_stream p1))\<close>
proof (cases objs)
  case Nil
  then show ?thesis by (simp add: es_outputs_to_trace_def)
next
  case (Cons first more)
  from assms(1) show ?thesis
  proof
    assume \<open>\<exists>request. es_chunk_held settings request p\<close>
    then obtain request where held: \<open>es_chunk_held settings request p\<close> ..
    have count0: \<open>es_cs_current_content_length (es_ps_content_size p) = 0\<close> using held by (simp add: es_chunk_held_def es_held_pipeline_fields)
    have plain_first: \<open>es_plain_content first\<close> and plain_more: \<open>\<forall>obj \<in> set more. es_plain_content obj\<close> using assms(2) Cons by simp_all
    have budget: \<open>int (es_content_readable_bytes first) + int (sum_list (map es_content_readable_bytes more)) \<le> es_max_content_length settings\<close>
      using assms(3) count0 Cons by simp
    from es_held_releases_plain_fresh[OF held plain_first _, of variant] budget
    obtain p2 outs1 where step: \<open>es_pipeline_step variant settings p (Es_decoder_emitted first) = (p2, outs1)\<close> \<open>es_outputs_to_trace outs1 = []\<close> \<open>es_fresh_stream p2\<close>
      \<open>es_cs_current_content_length (es_ps_content_size p2) = int (es_content_readable_bytes first)\<close> by auto
    have budget2: \<open>es_cs_current_content_length (es_ps_content_size p2) + int (sum_list (map es_content_readable_bytes more)) \<le> es_max_content_length settings\<close>
      using step(4) budget by simp
    from es_fresh_run_plain[OF step(3) plain_more budget2, of variant]
    obtain p3 outs2 where run: \<open>es_pipeline_run variant settings p2 (map Es_decoder_emitted more) = (p3, outs2)\<close> \<open>es_outputs_to_trace outs2 = []\<close> \<open>es_fresh_stream p3\<close>
      \<open>es_cs_current_content_length (es_ps_content_size p3) = es_cs_current_content_length (es_ps_content_size p2) + int (sum_list (map es_content_readable_bytes more))\<close> by blast
    show ?thesis using Cons step run count0 by (auto simp add: es_pipeline_run_cons es_outputs_to_trace_def)
  next
    assume fresh: \<open>es_fresh_stream p\<close>
    from es_fresh_run_plain[OF fresh assms(2,3), of variant] Cons
    show ?thesis by auto
  qed
qed

lemma es_fresh_stream_ready:
  assumes \<open>es_fresh_stream p\<close> \<open>es_cs_current_content_length (es_ps_content_size p) + int (es_content_readable_bytes content) \<le> es_max_content_length es_default_settings\<close>
  shows \<open>\<exists>sequence request. es_t2_pipeline_ready es_default_settings p content sequence request\<close>
  using assms by (auto simp add: es_fresh_stream_def es_body_streaming_def es_t2_pipeline_ready_def)

text \<open>
  \<^bold>\<open>The defect, at the pipeline.\<close> The pipeline is held (with a positive payload before the defect) or fresh; the contents before the defect are well formed and within the limit; then the failed
  last content that the decoder emits for the defect arrives. The pipeline writes the 400 with @{verbatim \<open>Connection: close\<close>} (AF-02) and closes. Nothing is written before.
\<close>

lemma es_pipeline_run_append:
  \<open>es_pipeline_run variant settings p (xs @ ys) =
    (case es_pipeline_run variant settings p xs of (p1, outs1) \<Rightarrow> case es_pipeline_run variant settings p1 ys of (p2, outs2) \<Rightarrow> (p2, outs1 @ outs2))\<close>
  by (induction xs arbitrary: p) (simp_all add: es_pipeline_run_cons split: prod.splits)

lemma es_outputs_to_trace_append: \<open>es_outputs_to_trace (xs @ ys) = es_outputs_to_trace xs @ es_outputs_to_trace ys\<close>
  by (simp add: es_outputs_to_trace_def)

lemma es_doom_pipeline_failure:
  assumes \<open>((\<exists>request. es_chunk_held es_default_settings request p) \<and> 0 < payload) \<or> es_fresh_stream p\<close> \<open>es_plain_objects plain\<close> \<open>es_objects_size plain = payload\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p) + int payload \<le> es_max_content_length es_default_settings\<close>
  shows \<open>\<exists>sequence request p1 outs. es_pipeline_run es_variant_assumed_fixes es_default_settings p
        (map Es_decoder_emitted (plain @ [Netty_last_http_content_object [] [] (Netty_decoder_failure cause)])) = (p1, outs) \<and>
      es_outputs_to_trace outs = [Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server] \<and>
      \<not> es_ps_channel_open p1\<close>
proof -
  let ?failed = \<open>Netty_last_http_content_object [] [] (Netty_decoder_failure cause)\<close>
  have plain': \<open>\<forall>obj \<in> set plain. es_plain_content obj\<close> using assms(2) by (simp add: es_plain_objects_def)
  have size: \<open>sum_list (map es_content_readable_bytes plain) = payload\<close> using assms(3) by (simp add: es_objects_size_def)
  have queue: \<open>(\<exists>request. es_chunk_held es_default_settings request p) \<or> es_fresh_stream p\<close> using assms(1) by blast
  have budget: \<open>es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes plain)) \<le> es_max_content_length es_default_settings\<close>
    using assms(4) size by simp
  from es_doom_pipeline_plain[OF queue plain' budget, of es_variant_assumed_fixes]
  obtain p1 outs1 where run1: \<open>es_pipeline_run es_variant_assumed_fixes es_default_settings p (map Es_decoder_emitted plain) = (p1, outs1)\<close>
    \<open>es_outputs_to_trace outs1 = []\<close> \<open>es_cs_current_content_length (es_ps_content_size p1) = es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes plain))\<close>
    \<open>(plain = [] \<and> p1 = p) \<or> (plain \<noteq> [] \<and> es_fresh_stream p1)\<close> by blast
  have fresh1: \<open>es_fresh_stream p1\<close>
  proof (cases plain)
    case Nil
    then have \<open>payload = 0\<close> using size by simp
    then show ?thesis using assms(1) run1(4) Nil by auto
  next
    case (Cons x xs)
    then show ?thesis using run1(4) by simp
  qed
  have readable0: \<open>es_content_readable_bytes ?failed = 0\<close> by (simp add: es_content_readable_bytes_def)
  have budget1: \<open>es_cs_current_content_length (es_ps_content_size p1) + int (es_content_readable_bytes ?failed) \<le> es_max_content_length es_default_settings\<close>
    using run1(3) size assms(4) readable0 by simp
  from es_fresh_stream_ready[OF fresh1 budget1] obtain sequence request where ready: \<open>es_t2_pipeline_ready es_default_settings p1 ?failed sequence request\<close> by blast
  have cause: \<open>es_decoder_failure_cause (es_content_decoder_result ?failed) = Some cause\<close>
    by (simp add: es_decoder_failure_cause_def es_content_decoder_result_def)
  have not_request: \<open>\<And>request. ?failed \<noteq> Netty_http_request_object request\<close> by simp
  note t2 = es_t2_pipeline_step[OF ready cause not_request]
  obtain p2 outs2 where s: \<open>es_pipeline_step es_variant_assumed_fixes es_default_settings p1 (Es_decoder_emitted ?failed) = (p2, outs2)\<close> by fastforce
  from t2 s have o2: \<open>outs2 = [Es_response_written (es_n4_response (es_bad_request_close_netty4_response sequence request)), Es_channel_closed]\<close>
    and closed: \<open>\<not> es_ps_channel_open p2\<close> by simp_all
  have run2: \<open>es_pipeline_run es_variant_assumed_fixes es_default_settings p1 [Es_decoder_emitted ?failed] = (p2, outs2)\<close> using s by (simp add: es_pipeline_run_cons)
  show ?thesis
    using run1(1,2) run2 o2 closed
    by (intro exI[of _ sequence] exI[of _ request] exI[of _ p2] exI[of _ \<open>outs1 @ outs2\<close>])
       (simp add: es_pipeline_run_append es_outputs_to_trace_append es_output_to_trace_def es_outputs_to_trace_def)
qed

section \<open>2. One read\<close>

text \<open>
  The invariant: the decoder is on the way to a defect of a chunked body (@{const es_doom_inv}, @{text after} are the bytes that follow the defective line, @{text future} the bytes that the
  client has not sent yet); the pipeline holds the request with a positive payload before the defect, or is fresh; the payload before the defect is within the limit.
\<close>

definition es_doom_machine_inv :: \<open>es_machine_state \<Rightarrow> es_position \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_doom_machine_inv state p after future =
    (es_doom_inv netty_variant_assumed_fixes (es_ms_decoder state) p after future \<and>
     (((\<exists>request. es_chunk_held es_default_settings request (es_ms_pipeline state)) \<and> 0 < es_pos_payload p) \<or> es_fresh_stream (es_ms_pipeline state)) \<and>
     es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (es_pos_payload p) \<le> es_max_content_length es_default_settings)\<close>

lemma es_doom_machine_inv_channel_open: \<open>es_doom_machine_inv state p after future \<Longrightarrow> es_ps_channel_open (es_ms_pipeline state)\<close>
  by (auto simp add: es_doom_machine_inv_def es_chunk_held_def es_held_pipeline_fields es_fresh_stream_def es_body_streaming_def)

lemma es_machine_assumed_fixes_parts:
  \<open>es_mc_decoder_variant es_machine_assumed_fixes = netty_variant_assumed_fixes\<close> \<open>es_mc_decoder_config es_machine_assumed_fixes = netty_elasticsearch_decoder_config\<close>
  \<open>es_mc_pipeline_variant es_machine_assumed_fixes = es_variant_assumed_fixes\<close> \<open>es_mc_pipeline_settings es_machine_assumed_fixes = es_default_settings\<close>
  by (simp_all add: es_machine_assumed_fixes_def)

lemma es_machine_step_doom_read:
  assumes \<open>es_doom_machine_inv state p after (netty_bytes_of_string read_bytes @ rest)\<close> \<open>read_bytes \<noteq> []\<close>
  shows \<open>\<exists>state1 trace. es_machine_enabled state (Es_machine_client_bytes read_bytes) \<and>
    es_machine_step es_machine_assumed_fixes state (Es_machine_client_bytes read_bytes) = (state1, trace) \<and>
    ((rest \<noteq> [] \<and> trace = [Client_bytes_received read_bytes] \<and> (\<exists>p1. es_doom_machine_inv state1 p1 after rest)) \<or>
     (\<exists>sequence request. trace = [Client_bytes_received read_bytes,
        Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server] \<and>
      \<not> es_ps_channel_open (es_ms_pipeline state1)))\<close>
proof -
  note inv = assms(1)[unfolded es_doom_machine_inv_def]
  have enabled: \<open>es_machine_enabled state (Es_machine_client_bytes read_bytes)\<close>
    using es_doom_machine_inv_channel_open[OF assms(1)] assms(2) by (simp add: es_machine_enabled_def)
  have chunk: \<open>0 < netty_config_max_chunk_size netty_elasticsearch_decoder_config\<close> \<open>netty_config_allow_partial_chunks netty_elasticsearch_decoder_config\<close>
    by (simp_all add: netty_elasticsearch_decoder_config_def netty_default_decoder_config_def)
  from es_doom_channel_read[OF inv[THEN conjunct1] chunk]
  obtain st1 outs where read: \<open>netty_channel_read netty_variant_assumed_fixes netty_elasticsearch_decoder_config (es_ms_decoder state) read_bytes = (st1, outs)\<close>
    and outcome: \<open>es_doom_outcome netty_variant_assumed_fixes p after rest st1 outs\<close> by blast
  note pl = inv[THEN conjunct2, THEN conjunct1]
  note budget = inv[THEN conjunct2, THEN conjunct2]
  from outcome[unfolded es_doom_outcome_def] consider
    (continue) p1 where \<open>rest \<noteq> []\<close> \<open>es_doom_inv netty_variant_assumed_fixes st1 p1 after rest\<close> \<open>es_plain_objects outs\<close> \<open>es_objects_size outs + es_pos_payload p1 = es_pos_payload p\<close>
  | (failed) plain failed where \<open>outs = plain @ failed\<close> \<open>es_plain_objects plain\<close> \<open>es_objects_size plain = es_pos_payload p\<close> \<open>es_doom_failed st1 failed\<close>
    by blast
  then show ?thesis
  proof cases
    case continue
    have plain': \<open>\<forall>obj \<in> set outs. es_plain_content obj\<close> using continue(3) by (simp add: es_plain_objects_def)
    have size: \<open>sum_list (map es_content_readable_bytes outs) = es_objects_size outs\<close> by (simp add: es_objects_size_def)
    have within: \<open>es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes outs)) \<le> es_max_content_length es_default_settings\<close>
      using budget continue(4) size by simp
    have queue: \<open>(\<exists>request. es_chunk_held es_default_settings request (es_ms_pipeline state)) \<or> es_fresh_stream (es_ms_pipeline state)\<close> using pl by blast
    from es_doom_pipeline_plain[OF queue plain' within, of es_variant_assumed_fixes]
    obtain pl1 outs1 where run: \<open>es_pipeline_run es_variant_assumed_fixes es_default_settings (es_ms_pipeline state) (map Es_decoder_emitted outs) = (pl1, outs1)\<close>
      \<open>es_outputs_to_trace outs1 = []\<close>
      \<open>es_cs_current_content_length (es_ps_content_size pl1) = es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes outs))\<close>
      \<open>(outs = [] \<and> pl1 = es_ms_pipeline state) \<or> (outs \<noteq> [] \<and> es_fresh_stream pl1)\<close> by blast
    have step: \<open>es_machine_step es_machine_assumed_fixes state (Es_machine_client_bytes read_bytes) = (\<lparr> es_ms_decoder = st1, es_ms_pipeline = pl1 \<rparr>, [Client_bytes_received read_bytes])\<close>
      using read run(1,2) by (simp add: es_machine_step_def es_machine_step_client_bytes_def es_machine_assumed_fixes_def)
    have inv1: \<open>es_doom_machine_inv \<lparr> es_ms_decoder = st1, es_ms_pipeline = pl1 \<rparr> p1 after rest\<close>
    proof (cases \<open>outs = []\<close>)
      case True
      then have \<open>pl1 = es_ms_pipeline state\<close> \<open>es_objects_size outs = 0\<close> using run(4) by (simp_all add: es_objects_size_def)
      then show ?thesis using continue(2,4) pl budget by (simp add: es_doom_machine_inv_def)
    next
      case False
      then have fresh: \<open>es_fresh_stream pl1\<close> using run(4) by blast
      have \<open>es_cs_current_content_length (es_ps_content_size pl1) + int (es_pos_payload p1) \<le> es_max_content_length es_default_settings\<close>
        using run(3) size budget continue(4) by simp
      then show ?thesis using continue(2) fresh by (simp add: es_doom_machine_inv_def)
    qed
    show ?thesis using enabled step continue(1) inv1 by auto
  next
    case failed
    have queue: \<open>((\<exists>request. es_chunk_held es_default_settings request (es_ms_pipeline state)) \<and> 0 < es_pos_payload p) \<or> es_fresh_stream (es_ms_pipeline state)\<close> using pl by blast
    obtain cause where failed_obj: \<open>failed = [Netty_last_http_content_object [] [] (Netty_decoder_failure cause)]\<close> using failed(4) by (auto simp add: es_doom_failed_def)
    from es_doom_pipeline_failure[OF queue failed(2,3) budget, of cause] failed_obj failed(1)
    obtain sequence request pl1 outs1 where run: \<open>es_pipeline_run es_variant_assumed_fixes es_default_settings (es_ms_pipeline state) (map Es_decoder_emitted outs) = (pl1, outs1)\<close>
      \<open>es_outputs_to_trace outs1 = [Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server]\<close>
      \<open>\<not> es_ps_channel_open pl1\<close> by blast
    have step: \<open>es_machine_step es_machine_assumed_fixes state (Es_machine_client_bytes read_bytes) = (\<lparr> es_ms_decoder = st1, es_ms_pipeline = pl1 \<rparr>, Client_bytes_received read_bytes # es_outputs_to_trace outs1)\<close>
      using read run(1) by (simp add: es_machine_step_def es_machine_step_client_bytes_def es_machine_assumed_fixes_def)
    show ?thesis using enabled step run(2,3) by auto
  qed
qed

section \<open>3. Every segmentation\<close>

text \<open>
  \<^bold>\<open>C1 for a defective chunked body.\<close> The client's remaining bytes are exactly the bytes up to and including the defective chunk-size line and what follows it, in any segmentation into
  non-empty reads. The machine reads them one after the other. In some read (the first, @{text r}, after the reads @{text reads1}) it writes the 400 with @{verbatim \<open>Connection: close\<close>} and
  closes; until then its trace is only the client's reads. The reads after that one do not happen, as the channel is closed (@{const es_machine_enabled}).
\<close>

theorem es_c1_chunked_defect_machine:
  assumes \<open>es_doom_machine_inv state p after (es_segments_bytes reads)\<close> \<open>reads \<noteq> []\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close>
  shows \<open>\<exists>reads1 r reads2 state1 sequence request. reads = reads1 @ r # reads2 \<and>
    es_machine_run_from es_machine_assumed_fixes state trace (map Es_machine_client_bytes (reads1 @ [r])) =
      Some (state1, trace @ map Client_bytes_received reads1 @ [Client_bytes_received r,
        Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server]) \<and>
    \<not> es_ps_channel_open (es_ms_pipeline state1)\<close>
  using assms
proof (induction reads arbitrary: state p trace)
  case Nil
  then show ?case by simp
next
  case (Cons read_bytes reads)
  have nonempty: \<open>read_bytes \<noteq> []\<close> using Cons.prems(3) by simp
  define rest where \<open>rest = es_segments_bytes reads\<close>
  have inv: \<open>es_doom_machine_inv state p after (netty_bytes_of_string read_bytes @ rest)\<close> using Cons.prems(1) by (simp add: es_segments_bytes_def rest_def)
  from es_machine_step_doom_read[OF inv nonempty]
  obtain state2 tr where step: \<open>es_machine_enabled state (Es_machine_client_bytes read_bytes)\<close>
    \<open>es_machine_step es_machine_assumed_fixes state (Es_machine_client_bytes read_bytes) = (state2, tr)\<close>
    and outcome: \<open>(rest \<noteq> [] \<and> tr = [Client_bytes_received read_bytes] \<and> (\<exists>p1. es_doom_machine_inv state2 p1 after rest)) \<or>
      (\<exists>sequence request. tr = [Client_bytes_received read_bytes,
        Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server] \<and>
       \<not> es_ps_channel_open (es_ms_pipeline state2))\<close> by blast
  from outcome show ?case
  proof
    assume cont: \<open>rest \<noteq> [] \<and> tr = [Client_bytes_received read_bytes] \<and> (\<exists>p1. es_doom_machine_inv state2 p1 after rest)\<close>
    then obtain p1 where p1: \<open>es_doom_machine_inv state2 p1 after (es_segments_bytes reads)\<close> by (auto simp add: rest_def)
    have reads_ne: \<open>reads \<noteq> []\<close> using cont by (auto simp add: rest_def es_segments_bytes_def)
    from Cons.IH[OF p1 reads_ne, of \<open>trace @ [Client_bytes_received read_bytes]\<close>] Cons.prems(3)
    obtain reads1 r reads2 state1 sequence request where \<open>reads = reads1 @ r # reads2\<close>
      \<open>es_machine_run_from es_machine_assumed_fixes state2 (trace @ [Client_bytes_received read_bytes]) (map Es_machine_client_bytes (reads1 @ [r])) =
        Some (state1, (trace @ [Client_bytes_received read_bytes]) @ map Client_bytes_received reads1 @ [Client_bytes_received r,
          Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server])\<close>
      \<open>\<not> es_ps_channel_open (es_ms_pipeline state1)\<close> by auto
    then show ?thesis using step cont
      by (intro exI[of _ \<open>read_bytes # reads1\<close>] exI[of _ r] exI[of _ reads2] exI[of _ state1] exI[of _ sequence] exI[of _ request]) auto
  next
    assume \<open>\<exists>sequence request. tr = [Client_bytes_received read_bytes,
        Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server] \<and>
      \<not> es_ps_channel_open (es_ms_pipeline state2)\<close>
    then obtain sequence request where tr: \<open>tr = [Client_bytes_received read_bytes,
        Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server]\<close>
      and closed: \<open>\<not> es_ps_channel_open (es_ms_pipeline state2)\<close> by blast
    show ?thesis using step tr closed
      by (intro exI[of _ \<open>[]\<close>] exI[of _ read_bytes] exI[of _ reads] exI[of _ state2] exI[of _ sequence] exI[of _ request]) simp
  qed
qed

text \<open>
  The weak conclusion of T2 for a body defect (@{const es_body_defect_closed}) holds of the trace of the run: some response was written and the server closed the connection.
\<close>

corollary es_c1_chunked_defect_body_defect_closed:
  assumes \<open>es_doom_machine_inv state p after (es_segments_bytes reads)\<close> \<open>reads \<noteq> []\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close>
  shows \<open>\<exists>reads1 r reads2 state1 trace1. reads = reads1 @ r # reads2 \<and>
    es_machine_run_from es_machine_assumed_fixes state [] (map Es_machine_client_bytes (reads1 @ [r])) = Some (state1, trace1) \<and> es_body_defect_closed trace1\<close>
proof -
  obtain reads1 r reads2 state1 sequence request where split: \<open>reads = reads1 @ r # reads2\<close>
    and run: \<open>es_machine_run_from es_machine_assumed_fixes state [] (map Es_machine_client_bytes (reads1 @ [r])) =
      Some (state1, [] @ map Client_bytes_received reads1 @ [Client_bytes_received r,
        Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server])\<close>
    using es_c1_chunked_defect_machine[OF assms, of \<open>[]\<close>] by metis
  have nonempty: \<open>es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request)) \<noteq> []\<close>
    by (simp add: es_render_response_def)
  have closed: \<open>es_body_defect_closed ([] @ map Client_bytes_received reads1 @ [Client_bytes_received r,
        Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server])\<close>
    using nonempty by (simp add: es_body_defect_closed_def server_closed_connection_def sent_bytes_def)
  show ?thesis using split run closed by blast
qed

end
