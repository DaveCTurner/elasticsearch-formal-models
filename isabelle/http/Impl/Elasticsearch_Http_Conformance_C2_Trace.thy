theory Elasticsearch_Http_Conformance_C2_Trace
  imports Elasticsearch_Http_Chunked_Machine
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>(e) C2 at the trace level.\<close> The earlier theories show, for the machine, that a complete acceptable request is read without any output of the syntax layer. This theory turns that into a
  statement in @{text Connection_Trace} terms: the trace of the run is a trace of @{const es_machine_behaviour}, and it satisfies @{const well_formed_input_not_rejected_by_syntax} for \<^emph>\<open>every\<close>
  REST-layer contract, because the run sends no octet at all (@{text silent_trace_not_rejected_by_syntax}); the first response of a trace that sends nothing does not exist, so nothing can
  be a syntax-level rejection.

  \<^enum> Section 1, a silent run is a behaviour that satisfies C2 (@{text es_silent_run_is_c2}).
  \<^enum> Section 2, a complete request with a Content-Length body: head (@{text es_c2_content_length_request_from_bytes}) and body (@{text es_c2_fixed_body_complete}) in any segmentation
    (@{text es_c2_content_length_request_trace}).
  \<^enum> Section 3, a complete request with a chunked body: the body half is proved (@{text es_c2_chunked_body_machine}); the head half is a \<^emph>\<open>named premise\<close> (@{text head_run}: the
    machine reads the head segments and reaches a state that satisfies @{const es_chunked_inv}). For Content-Length the analogous step is proved
    (@{text es_c2_content_length_request_from_bytes}); for chunked it needs the decoder link @{text \<open>Netty_read_chunk_size\<close>} after the head, which is not yet written (documented gap).

  \<^bold>\<open>Limits.\<close> The request is the first of the connection; nothing follows the body in the same read (open item (d)); the premises of the head theorems are those of
  @{text es_c2_content_length_request_from_bytes}; the \<open>trace\<close> is a trace of the machine, i.e. of the executions in which the REST layer has not (yet) answered; a REST layer that answers
  early (T2) produces a longer trace, whose status is constrained by the contract, not by this theorem.
\<close>

section \<open>1. A silent run satisfies C2\<close>

lemma es_sent_bytes_of_client_reads: \<open>sent_bytes (map Client_bytes_received reads) = []\<close>
  by (simp add: sent_bytes_def)

lemma es_silent_run_is_c2:
  assumes \<open>es_machine_run config events = Some (state, trace)\<close> \<open>sent_bytes trace = []\<close>
  shows \<open>trace \<in> behaviour_traces (es_machine_behaviour config)\<close>
    \<open>well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel trace\<close>
proof -
  show \<open>trace \<in> behaviour_traces (es_machine_behaviour config)\<close>
    using es_machine_run_execution[OF assms(1)] by (auto simp add: es_machine_behaviour_def)
  show \<open>well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel trace\<close> by (rule silent_trace_not_rejected_by_syntax[OF assms(2)])
qed

section \<open>2. A complete request with a Content-Length body\<close>

text \<open>
  The client's bytes are an acceptable head (in any segmentation) followed by exactly the declared @{text r} bytes of body (in any segmentation into non-empty reads). The premises are those of
  @{text es_c2_content_length_request_from_bytes}. The machine reads all of it silently, the channel stays open and the decoder is ready for the next request.
\<close>

theorem es_c2_content_length_request_trace:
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
    \<open>\<forall>read_bytes \<in> set body_reads. read_bytes \<noteq> []\<close> \<open>sum_list (map length body_reads) = r\<close>
  shows \<open>\<exists>state1. es_machine_run config (map Es_machine_client_bytes (segments @ body_reads)) = Some (state1, map Client_bytes_received (segments @ body_reads)) \<and>
    es_ps_channel_open (es_ms_pipeline state1) \<and> netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars \<and>
    map Client_bytes_received (segments @ body_reads) \<in> behaviour_traces (es_machine_behaviour config) \<and>
    well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel (map Client_bytes_received (segments @ body_reads))\<close>
proof -
  have \<open>\<exists>state1. es_machine_run config (map Es_machine_client_bytes segments) = Some (state1, map Client_bytes_received segments) \<and> es_fixed_body_invariant config state1 r\<close>
    using assms(1-11) by (rule es_c2_content_length_request_from_bytes)
  then obtain state1 where head: \<open>es_machine_run config (map Es_machine_client_bytes segments) = Some (state1, map Client_bytes_received segments)\<close>
    \<open>es_fixed_body_invariant config state1 r\<close> by blast
  from es_c2_fixed_body_complete[OF head(2) assms(12,13), where trace = \<open>map Client_bytes_received segments\<close>]
  obtain state2 where body: \<open>es_machine_run_from config state1 (map Client_bytes_received segments) (map Es_machine_client_bytes body_reads) =
      Some (state2, map Client_bytes_received segments @ map Client_bytes_received body_reads)\<close>
    \<open>es_ps_channel_open (es_ms_pipeline state2)\<close> \<open>netty_ds_state (es_ms_decoder state2) = Netty_skip_initial_line_chars\<close> by blast
  have run: \<open>es_machine_run config (map Es_machine_client_bytes (segments @ body_reads)) = Some (state2, map Client_bytes_received (segments @ body_reads))\<close>
    using head(1) body(1)
    by (simp add: es_machine_run_def es_machine_run_from_append)
  have sent: \<open>sent_bytes (map Client_bytes_received (segments @ body_reads)) = []\<close> by (rule es_sent_bytes_of_client_reads)
  from es_silent_run_is_c2(1)[OF run sent] es_silent_run_is_c2(2)[OF run sent] run body(2,3)
  show ?thesis by blast
qed

section \<open>3. A complete request with a chunked body\<close>

text \<open>
  \<^bold>\<open>Named premise @{text head_run}.\<close> The machine reads the head segments silently and reaches @{text state1}, in which @{const es_chunked_inv} holds for the body bytes: the decoder
  is at the start of the chunked body with nothing buffered (@{const es_chunked_start}) and the pipeline holds the request (@{const es_chunk_held}), whose release is the contract of
  CONTRACTS.md (@{const es_transport_lets_request_through}, and no parse failure for the request or its variant without chunked Transfer-Encoding). With it the body, in any segmentation into
  non-empty reads, is read silently (@{text es_c2_chunked_body_machine}).
\<close>

theorem es_c2_chunked_request_trace:
  assumes head_run: \<open>es_machine_run config (map Es_machine_client_bytes head_segments) = Some (state1, map Client_bytes_received head_segments)\<close>
    and invariant: \<open>es_chunked_inv config state1 p (es_segments_bytes body_reads)\<close>
    and body_reads: \<open>body_reads \<noteq> []\<close> \<open>\<forall>read_bytes \<in> set body_reads. read_bytes \<noteq> []\<close>
  shows \<open>\<exists>state2. es_machine_run config (map Es_machine_client_bytes (head_segments @ body_reads)) = Some (state2, map Client_bytes_received (head_segments @ body_reads)) \<and>
    es_ps_channel_open (es_ms_pipeline state2) \<and> netty_ds_state (es_ms_decoder state2) = Netty_skip_initial_line_chars \<and>
    map Client_bytes_received (head_segments @ body_reads) \<in> behaviour_traces (es_machine_behaviour config) \<and>
    well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel (map Client_bytes_received (head_segments @ body_reads))\<close>
proof -
  from es_c2_chunked_body_machine[OF invariant body_reads, where trace = \<open>map Client_bytes_received head_segments\<close>]
  obtain state2 where body: \<open>es_machine_run_from config state1 (map Client_bytes_received head_segments) (map Es_machine_client_bytes body_reads) =
      Some (state2, map Client_bytes_received head_segments @ map Client_bytes_received body_reads)\<close>
    \<open>es_ps_channel_open (es_ms_pipeline state2)\<close> \<open>netty_ds_state (es_ms_decoder state2) = Netty_skip_initial_line_chars\<close> by blast
  have run: \<open>es_machine_run config (map Es_machine_client_bytes (head_segments @ body_reads)) = Some (state2, map Client_bytes_received (head_segments @ body_reads))\<close>
    using head_run body(1) by (simp add: es_machine_run_def es_machine_run_from_append)
  have sent: \<open>sent_bytes (map Client_bytes_received (head_segments @ body_reads)) = []\<close> by (rule es_sent_bytes_of_client_reads)
  from es_silent_run_is_c2(1)[OF run sent] es_silent_run_is_c2(2)[OF run sent] run body(2,3)
  show ?thesis by blast
qed

end
