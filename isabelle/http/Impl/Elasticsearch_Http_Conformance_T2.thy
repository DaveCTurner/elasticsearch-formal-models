theory Elasticsearch_Http_Conformance_T2
  imports Elasticsearch_Http_Body_Phase_Rejection Elasticsearch_Http_Conformance_C1
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>T2 at machine level (confirmed by the user; see @{verbatim \<open>conformance/CONTRACTS.md\<close>}, K-EARLY).\<close> A defect in the body of a request cannot be answered with a
  4xx in every case: the REST layer may already have answered the request before the body was consumed (K-EARLY allows it). The weaker requirement, T2, is that the server closes the
  connection after a body defect, and that when it has not answered the request, the answer is the 400.

  This theory states the \<^emph>\<open>primary\<close> T2 statement for the machine: one step of @{const es_machine_step_client_bytes} in which the decoder emits a content object that carries a
  decoder failure (the chunk-size line, the extension, the chunk terminator or a trailer was malformed) while the pipeline has a request whose response has not been written.
  The trace of the step is the bytes received, the 400 response with @{verbatim \<open>Connection: close\<close>} and the close by the server (@{text es_t2_machine_step}). Its corollary,
  @{text es_t2_machine_step_body_defect_closed}, is the weak trace predicate @{const es_body_defect_closed} of Section 4 of the body phase theory.

  \<^bold>\<open>What the statement assumes, and why it is conditional.\<close>
  \<^enum> The decoder emits the failed content: this is the hypothesis, not derived. The all-segmentations lift of a body defect (a doom invariant for the chunk-size state, like
    @{text Head_Doom} for the head) is not done; what is proved is the decoder-level fact for each chunk syntax rule (@{text es_chunk_size_line_iff} and the others of the chunk syntax
    theories) and the pipeline-level reaction here.
  \<^enum> The state of the pipeline is \<^emph>\<open>ready\<close> (@{text es_t2_pipeline_ready}): the channel is open, the empty chunk handler holds no request, the content size handler is counting
    and the failed content does not exceed the limit (otherwise the 413 of that handler answers first), the pipelining handler has the request as the current stream, its response is the next
    to be written, nothing is held and the close is not yet decided.
  \<^enum> When the response of the request is not the next one to be written (earlier pipelined requests are unanswered), or when it has been written already, the 400 is not the output; the
    close alone follows from @{text es_pipelining_failed_content_closes_after_response}. These cases are not lifted to the machine.
\<close>

section \<open>1. The ready state\<close>

definition es_t2_pipeline_ready ::
  \<open>es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> netty_http_object \<Rightarrow> nat \<Rightarrow> netty_http_request \<Rightarrow> bool\<close> where
  \<open>es_t2_pipeline_ready settings pipeline content sequence request =
    (es_ps_channel_open pipeline \<and> es_ec_current_request (es_ps_empty_chunk pipeline) = None \<and>
     \<not> es_cs_ignore_content (es_ps_content_size pipeline) \<and>
     es_cs_current_content_length (es_ps_content_size pipeline) + int (es_content_readable_bytes content) \<le> es_max_content_length settings \<and>
     es_pp_current_request_stream (es_ps_pipelining pipeline) = Some (sequence, request) \<and>
     es_pp_write_sequence (es_ps_pipelining pipeline) = sequence \<and> es_pp_holding_queue (es_ps_pipelining pipeline) = [] \<and>
     \<not> es_pp_close_decided (es_ps_pipelining pipeline))\<close>

lemma es_ps_pipelining_of_update:
  \<open>es_ps_pipelining (pipeline\<lparr> es_ps_content_size := cs, es_ps_empty_chunk := ec \<rparr>) = es_ps_pipelining pipeline\<close>
  by (cases pipeline) simp

section \<open>2. One event\<close>

text \<open>
  The pipeline step on a failed content object in a ready state: the content passes the content size handler and the empty chunk handler (nothing held) and the pipelining handler rejects
  the request (AF-02): the 400 is written and the channel is closed.
\<close>

lemma es_t2_pipeline_step:
  assumes \<open>es_t2_pipeline_ready es_default_settings pipeline content sequence request\<close>
    \<open>es_decoder_failure_cause (es_content_decoder_result content) = Some cause\<close> \<open>\<And>request. content \<noteq> Netty_http_request_object request\<close>
  shows \<open>snd (es_pipeline_step es_variant_assumed_fixes es_default_settings pipeline (Es_decoder_emitted content))
      = [Es_response_written (es_n4_response (es_bad_request_close_netty4_response sequence request)), Es_channel_closed]\<close>
    \<open>\<not> es_ps_channel_open (fst (es_pipeline_step es_variant_assumed_fixes es_default_settings pipeline (Es_decoder_emitted content)))\<close>
proof -
  note ready = assms(1)[unfolded es_t2_pipeline_ready_def]
  have not_request: \<open>\<And>r. content \<noteq> Netty_http_request_object r\<close> using assms(3) .
  have read: \<open>es_content_size_channel_read es_variant_assumed_fixes es_default_settings (es_ps_content_size pipeline) content =
      ((es_ps_content_size pipeline)\<lparr> es_cs_current_content_length := es_cs_current_content_length (es_ps_content_size pipeline) + int (es_content_readable_bytes content) \<rparr>,
       [Es_fire_channel_read (Es_decoded_object content)])\<close>
  proof (cases content)
    case (Netty_http_request_object r)
    with not_request show ?thesis by blast
  next
    case (Netty_http_content_object c)
    with ready show ?thesis
      by (simp add: es_content_size_channel_read_def es_content_size_handle_content_def Let_def)
  next
    case (Netty_last_http_content_object c t r)
    with ready show ?thesis
      by (simp add: es_content_size_channel_read_def es_content_size_handle_content_def Let_def)
  qed
  have r1: \<open>es_pp_current_request_stream (es_ps_pipelining pipeline) = Some (sequence, request)\<close> using ready by blast
  have r2: \<open>es_pp_write_sequence (es_ps_pipelining pipeline) = sequence\<close> using ready by blast
  have r3: \<open>es_pp_holding_queue (es_ps_pipelining pipeline) = []\<close> using ready by blast
  have r4: \<open>\<not> es_pp_close_decided (es_ps_pipelining pipeline)\<close> using ready by blast
  have rejected: \<open>snd (es_pipelining_receive es_variant_assumed_fixes es_default_settings
        (pipeline\<lparr> es_ps_content_size := cs, es_ps_empty_chunk := ec \<rparr>) (Es_decoded_object content))
      = [Es_response_written (es_n4_response (es_bad_request_close_netty4_response sequence request)), Es_channel_closed]\<close> for cs ec
  proof -
    have pp: \<open>es_ps_pipelining (pipeline\<lparr> es_ps_content_size := cs, es_ps_empty_chunk := ec \<rparr>) = es_ps_pipelining pipeline\<close>
      by (rule es_ps_pipelining_of_update)
    have a1: \<open>es_pp_current_request_stream (es_ps_pipelining (pipeline\<lparr> es_ps_content_size := cs, es_ps_empty_chunk := ec \<rparr>)) = Some (sequence, request)\<close>
      by (subst pp) (rule r1)
    have a3: \<open>sequence = es_pp_write_sequence (es_ps_pipelining (pipeline\<lparr> es_ps_content_size := cs, es_ps_empty_chunk := ec \<rparr>))\<close>
      by (subst pp) (rule r2 [symmetric])
    have a4: \<open>es_pp_holding_queue (es_ps_pipelining (pipeline\<lparr> es_ps_content_size := cs, es_ps_empty_chunk := ec \<rparr>)) = []\<close>
      by (subst pp) (rule r3)
    have a5: \<open>\<not> es_pp_close_decided (es_ps_pipelining (pipeline\<lparr> es_ps_content_size := cs, es_ps_empty_chunk := ec \<rparr>))\<close>
      by (subst pp) (rule r4)
    show ?thesis
      by (rule es_pipelining_receive_failed_content_writes_400_and_closes[OF a1 assms(2) a3 a4 a5 not_request])
  qed
  have empty: \<open>es_empty_chunk_channel_read (es_ps_empty_chunk pipeline) (Es_decoded_object content) = (es_ps_empty_chunk pipeline, [Es_fire_channel_read (Es_decoded_object content)])\<close>
  proof (cases content)
    case (Netty_http_request_object r)
    with not_request show ?thesis by blast
  next
    case (Netty_http_content_object c)
    then show ?thesis using ready by (simp add: es_empty_chunk_channel_read_def)
  next
    case (Netty_last_http_content_object c t r)
    then show ?thesis using ready by (simp add: es_empty_chunk_channel_read_def)
  qed
  have raw: \<open>snd (es_content_size_receive es_variant_assumed_fixes es_default_settings pipeline content)
      = [Es_response_written (es_n4_response (es_bad_request_close_netty4_response sequence request)), Es_channel_closed]\<close>
    using rejected[where ec=\<open>es_ps_empty_chunk pipeline\<close>]
    by (simp add: es_content_size_receive_def read es_empty_chunk_receive_def empty Let_def split_def)
  show \<open>snd (es_pipeline_step es_variant_assumed_fixes es_default_settings pipeline (Es_decoder_emitted content))
      = [Es_response_written (es_n4_response (es_bad_request_close_netty4_response sequence request)), Es_channel_closed]\<close>
    using ready raw by (simp add: es_pipeline_step_def es_outputs_until_close_def split_def Let_def)
  show \<open>\<not> es_ps_channel_open (fst (es_pipeline_step es_variant_assumed_fixes es_default_settings pipeline (Es_decoder_emitted content)))\<close>
    using ready raw by (simp add: es_pipeline_step_def es_outputs_until_close_def split_def Let_def)
qed

section \<open>3. The machine step\<close>

text \<open>
  \<^bold>\<open>T2 at machine level (primary statement).\<close> The decoder reads the client's bytes and emits a failed content object first; the pipeline is ready. The step then
  records the bytes received, the 400 with @{verbatim \<open>Connection: close\<close>} and the close by the server, and the channel is closed; later objects of the same read are dropped.
\<close>

theorem es_t2_machine_step:
  assumes \<open>es_t2_pipeline_ready es_default_settings (es_ms_pipeline state) content sequence request\<close>
    \<open>netty_channel_read netty_variant_assumed_fixes netty_elasticsearch_decoder_config (es_ms_decoder state) bytes = (decoder1, content # objects)\<close>
    \<open>es_decoder_failure_cause (es_content_decoder_result content) = Some cause\<close> \<open>\<And>request. content \<noteq> Netty_http_request_object request\<close>
  shows \<open>snd (es_machine_step_client_bytes es_machine_assumed_fixes state bytes)
      = [Client_bytes_received bytes,
         Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server]\<close>
    \<open>\<not> es_ps_channel_open (es_ms_pipeline (fst (es_machine_step_client_bytes es_machine_assumed_fixes state bytes)))\<close>
proof -
  note step = es_t2_pipeline_step[OF assms(1,3,4)]
  obtain pipeline1 outputs1 where s: \<open>es_pipeline_step es_variant_assumed_fixes es_default_settings (es_ms_pipeline state) (Es_decoder_emitted content) = (pipeline1, outputs1)\<close>
    by (cases \<open>es_pipeline_step es_variant_assumed_fixes es_default_settings (es_ms_pipeline state) (Es_decoder_emitted content)\<close>) auto
  from step s have o: \<open>outputs1 = [Es_response_written (es_n4_response (es_bad_request_close_netty4_response sequence request)), Es_channel_closed]\<close>
    and closed: \<open>\<not> es_ps_channel_open pipeline1\<close> by simp_all
  show \<open>snd (es_machine_step_client_bytes es_machine_assumed_fixes state bytes)
      = [Client_bytes_received bytes,
         Server_bytes_sent (es_render_response (es_n4_response (es_bad_request_close_netty4_response sequence request))), Connection_closed_by_server]\<close>
    using assms(2) s o es_pipeline_run_closed[OF closed]
    by (simp add: es_machine_step_client_bytes_def es_machine_assumed_fixes_def es_outputs_to_trace_def Let_def split_def)
  show \<open>\<not> es_ps_channel_open (es_ms_pipeline (fst (es_machine_step_client_bytes es_machine_assumed_fixes state bytes)))\<close>
    using assms(2) s closed es_pipeline_run_closed[OF closed]
    by (simp add: es_machine_step_client_bytes_def es_machine_assumed_fixes_def Let_def split_def)
qed

text \<open>The corollary: the weak trace predicate of Section 4 of the body phase theory.\<close>

corollary es_t2_machine_step_body_defect_closed:
  assumes \<open>es_t2_pipeline_ready es_default_settings (es_ms_pipeline state) content sequence request\<close>
    \<open>netty_channel_read netty_variant_assumed_fixes netty_elasticsearch_decoder_config (es_ms_decoder state) bytes = (decoder1, content # objects)\<close>
    \<open>es_decoder_failure_cause (es_content_decoder_result content) = Some cause\<close> \<open>\<And>request. content \<noteq> Netty_http_request_object request\<close>
  shows \<open>es_body_defect_closed (snd (es_machine_step_client_bytes es_machine_assumed_fixes state bytes))\<close>
proof -
  have \<open>es_render_response r \<noteq> []\<close> for r by (simp add: es_render_response_def)
  then show ?thesis
    using es_t2_machine_step(1)[OF assms]
    by (simp add: es_body_defect_closed_def server_closed_connection_def sent_bytes_def)
qed

end
