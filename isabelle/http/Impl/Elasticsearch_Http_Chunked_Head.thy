theory Elasticsearch_Http_Chunked_Head
  imports Elasticsearch_Http_Conformance_C2_Trace
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>The chunked head link.\<close> @{text Elasticsearch_Http_Conformance_C2_Trace} leaves the head of a chunked request as the named premise @{text head_run}. This theory discharges it, in the way
  that @{text es_c2_content_length_request_from_bytes} does for Content-Length:

  \<^enum> Section 1, the decoder after the head: when the header block ends in @{const Netty_read_chunk_size}, the decoder emits the request and is at the start of the chunked body
    (@{text es_chunked_head_decoder}, a transcription of @{text \<open>nextState == State.READ_CHUNK_SIZE\<close>} in @{const netty_decode_read_header}).
  \<^enum> Section 2, the machine: the head, in any segmentation, leaves the machine in a state that satisfies @{const es_chunked_inv} for the body, with an empty trace of the syntax layer
    (@{text es_c2_chunked_head_machine}); and the whole request (head, then the body in any segmentation) is read silently (@{text es_c2_chunked_request_from_bytes}).

  \<^bold>\<open>Named premises\<close> (all stated for every header block that the decoder reads, like @{text framing} for Content-Length; they are properties of the decoder state after the header block
  and not derived from the field lines): the next state is @{const Netty_read_chunk_size}; nothing is buffered after the empty line; there is no trailer; the line parser and the footer
  parser have room for the chunk-size lines and the trailer line (@{const es_pos_lines_ok}, @{const es_footer_parser_ok}); and the payload is within the limit of the content size handler.
  The request is the first of the connection and its body is the wire form of the chunks @{text cs} with last-chunk line @{text last_line} and an empty trailer.
\<close>

section \<open>1. The decoder after the head\<close>

lemma es_chunked_head_decoder:
  assumes \<open>netty_read_headers variant config st = (st1, Netty_headers_next Netty_read_chunk_size)\<close> \<open>netty_config_chunked_supported config\<close> \<open>es_message_ok st1\<close>
  shows \<open>\<exists>st3 request. netty_decode_read_header variant config st = (st3, [Netty_http_request_object request]) \<and> netty_req_result request = Netty_decoder_success \<and>
    st3 = st1\<lparr> netty_ds_state := Netty_read_chunk_size, netty_ds_message := None \<rparr>\<close>
proof -
  obtain m where message: \<open>netty_ds_message st1 = Some m\<close> and ok: \<open>netty_req_result m = Netty_decoder_success\<close>
    using assms(3) by (cases \<open>netty_ds_message st1\<close>) (auto simp add: es_message_ok_def es_message_head_def)
  show ?thesis
    using assms(1,2) message ok by (simp add: netty_decode_read_header_def Let_def netty_add_current_message_def)
qed

section \<open>2. The machine\<close>

theorem es_c2_chunked_head_decoder_state:
  fixes config :: es_machine_config
  assumes \<open>netty_read_headers (es_mc_decoder_variant config) (es_mc_decoder_config config) st = (st1, Netty_headers_next Netty_read_chunk_size)\<close>
    \<open>netty_config_chunked_supported (es_mc_decoder_config config)\<close> \<open>es_message_ok st1\<close> \<open>netty_ds_buffer st1 = []\<close> \<open>netty_ds_trailer st1 = None\<close>
    \<open>es_pos_lines_ok (es_mc_decoder_variant config) (netty_ds_line_parser st1) (es_chunk_start_position cs last_line)\<close>
    \<open>es_footer_parser_ok (netty_ds_header_parser st1)\<close>
    \<open>0 < netty_config_max_chunk_size (es_mc_decoder_config config)\<close> \<open>netty_config_allow_partial_chunks (es_mc_decoder_config config)\<close>
    \<open>int (es_payload cs) \<le> es_max_content_length (es_mc_pipeline_settings config)\<close>
    \<open>\<And>request. netty_req_result request = Netty_decoder_success \<Longrightarrow>
      es_transport_lets_request_through (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) request \<and>
      netty_is_transfer_encoding_chunked (netty_req_headers request) \<and> \<not> netty_req_full request \<and>
      \<not> es_rest_request_parse_fails (es_mc_pipeline_settings config) request \<and>
      \<not> es_rest_request_parse_fails (es_mc_pipeline_settings config) (es_http_util_set_transfer_encoding_not_chunked request)\<close>
  shows \<open>\<exists>st3 request state1.
    netty_decode_read_header (es_mc_decoder_variant config) (es_mc_decoder_config config) st = (st3, [Netty_http_request_object request]) \<and>
    es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, []) \<and>
    es_chunked_inv config \<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr> (es_chunk_start_position cs last_line) (es_wire cs last_line)\<close>
proof -
  from es_chunked_head_decoder[OF assms(1-3)]
  obtain st3 request where decoded: \<open>netty_decode_read_header (es_mc_decoder_variant config) (es_mc_decoder_config config) st = (st3, [Netty_http_request_object request])\<close>
    and ok: \<open>netty_req_result request = Netty_decoder_success\<close> and st3: \<open>st3 = st1\<lparr> netty_ds_state := Netty_read_chunk_size, netty_ds_message := None \<rparr>\<close> by blast
  from assms(11)[OF ok] have through: \<open>es_transport_lets_request_through (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) request\<close>
    and chunked: \<open>netty_is_transfer_encoding_chunked (netty_req_headers request)\<close> and not_full: \<open>\<not> netty_req_full request\<close>
    and parse: \<open>\<not> es_rest_request_parse_fails (es_mc_pipeline_settings config) request\<close>
    \<open>\<not> es_rest_request_parse_fails (es_mc_pipeline_settings config) (es_http_util_set_transfer_encoding_not_chunked request)\<close> by blast+
  have step: \<open>es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (es_held_pipeline request, [])\<close>
    by (rule es_pipeline_step_holds_chunked_request[OF ok through chunked])
  have held: \<open>es_chunk_held (es_mc_pipeline_settings config) request (es_held_pipeline request)\<close>
    using ok not_full parse by (simp add: es_chunk_held_def)
  have inv: \<open>es_inv (es_mc_decoder_variant config) st3 (es_chunk_start_position cs last_line) (es_wire cs last_line)\<close>
    using st3 assms(4-7) by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_chunk_start_position_def es_position.defs)
  have \<open>es_chunked_inv config \<lparr> es_ms_decoder = st3, es_ms_pipeline = es_held_pipeline request \<rparr> (es_chunk_start_position cs last_line) (es_wire cs last_line)\<close>
    using inv held assms(8-10) by (auto simp add: es_chunked_inv_def es_held_pipeline_fields es_pos_payload_def es_chunk_start_position_def es_position.defs)
  then show ?thesis using decoded step by blast
qed

lemma es_wire_not_empty: \<open>es_wire cs last_line \<noteq> []\<close>
  by (simp add: es_wire_def es_crlf_def)

subsection \<open>From the client's bytes\<close>

text \<open>
  The client's bytes are an acceptable head (in any segmentation) followed by the wire form of a chunked body (in any segmentation into non-empty reads). The head premises are those of
  @{text es_c2_content_length_request_from_bytes}; @{text head_state} replaces its @{text framing} premise (see the overview).
\<close>

theorem es_c2_chunked_request_from_bytes:
  fixes config :: es_machine_config
  assumes \<open>netty_bytes_of_string (concat segments) = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # [])\<close>
    \<open>\<forall>segment \<in> set segments. segment \<noteq> []\<close>
    \<open>es_ok_request_line (es_mc_decoder_variant config) (netty_ds_line_parser (es_ms_decoder (es_machine_initial_state config))) line\<close>
    \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>es_ok_stage_block (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder (es_machine_initial_state config)) line block\<close>
    \<open>netty_default_strict_crlf_check (es_mc_decoder_config config) = Some strict_exception\<close> \<open>netty_config_chunked_supported (es_mc_decoder_config config)\<close>
    \<open>\<And>st_pre st1 next_state. netty_read_headers (es_mc_decoder_variant config) (es_mc_decoder_config config) st_pre = (st1, Netty_headers_next next_state) \<Longrightarrow> es_message_ok st1 \<Longrightarrow>
      next_state = Netty_read_chunk_size \<and> netty_ds_trailer st1 = None \<and>
      es_pos_lines_ok (es_mc_decoder_variant config) (netty_ds_line_parser st1) (es_chunk_start_position cs last_line) \<and> es_footer_parser_ok (netty_ds_header_parser st1)\<close>
    \<open>0 < netty_config_max_chunk_size (es_mc_decoder_config config)\<close> \<open>netty_config_allow_partial_chunks (es_mc_decoder_config config)\<close>
    \<open>int (es_payload cs) \<le> es_max_content_length (es_mc_pipeline_settings config)\<close>
    \<open>\<And>request. netty_req_result request = Netty_decoder_success \<Longrightarrow>
      es_transport_lets_request_through (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) request \<and>
      netty_is_transfer_encoding_chunked (netty_req_headers request) \<and> \<not> netty_req_full request \<and>
      \<not> es_rest_request_parse_fails (es_mc_pipeline_settings config) request \<and>
      \<not> es_rest_request_parse_fails (es_mc_pipeline_settings config) (es_http_util_set_transfer_encoding_not_chunked request)\<close>
    \<open>es_segments_bytes body_reads = es_wire cs last_line\<close> \<open>\<forall>read_bytes \<in> set body_reads. read_bytes \<noteq> []\<close>
  shows \<open>\<exists>state2. es_machine_run config (map Es_machine_client_bytes (segments @ body_reads)) = Some (state2, map Client_bytes_received (segments @ body_reads)) \<and>
    es_ps_channel_open (es_ms_pipeline state2) \<and> netty_ds_state (es_ms_decoder state2) = Netty_skip_initial_line_chars \<and>
    map Client_bytes_received (segments @ body_reads) \<in> behaviour_traces (es_machine_behaviour config) \<and>
    well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel (map Client_bytes_received (segments @ body_reads))\<close>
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
  from assms(8)[OF headers(1,2)] have head_state: \<open>next_state = Netty_read_chunk_size\<close> \<open>netty_ds_trailer st1 = None\<close>
    \<open>es_pos_lines_ok ?variant (netty_ds_line_parser st1) (es_chunk_start_position cs last_line)\<close> \<open>es_footer_parser_ok (netty_ds_header_parser st1)\<close> by simp_all
  have headers_chunked: \<open>netty_read_headers ?variant ?config st_pre = (st1, Netty_headers_next Netty_read_chunk_size)\<close> using headers(1) head_state(1) by simp
  have head_decoded: \<open>\<exists>st3 request state1. netty_decode_read_header ?variant ?config st_pre = (st3, [Netty_http_request_object request]) \<and>
      es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, []) \<and>
      es_chunked_inv config \<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr> (es_chunk_start_position cs last_line) (es_wire cs last_line)\<close>
    using headers_chunked assms(7) headers(2,3) head_state(2,3,4) assms(9,10,11,12) by (rule es_c2_chunked_head_decoder_state)
  then obtain st3 request state1 where
    decoded: \<open>netty_decode_read_header ?variant ?config st_pre = (st3, [Netty_http_request_object request])\<close>
    and step: \<open>es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, [])\<close>
    and invariant: \<open>es_chunked_inv config \<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr> (es_chunk_start_position cs last_line) (es_wire cs last_line)\<close> by blast
  let ?state_b = \<open>\<lparr> es_ms_decoder = read_state, es_ms_pipeline = es_pipeline_initial_state \<rparr> :: es_machine_state\<close>
  have run_before: \<open>es_machine_run_from config (es_machine_initial_state config) [] (map Es_machine_client_bytes before) = Some (?state_b, map Client_bytes_received before)\<close>
    using es_machine_run_segments_without_objects[of config before \<open>es_machine_initial_state config\<close> read_state \<open>[]\<close>] before nonempty
    by (simp add: initial_decoder initial_pipeline es_machine_initial_state_def es_pipeline_initial_state_def)
  have enabled: \<open>es_machine_enabled ?state_b (Es_machine_client_bytes segment)\<close>
    using segment_nonempty by (simp add: es_machine_enabled_def es_pipeline_initial_state_def es_pipelining_initial_state_def)
  have last: \<open>es_machine_step config ?state_b (Es_machine_client_bytes segment) = (\<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr>, [Client_bytes_received segment])\<close>
    using read decoded step by (simp add: es_machine_step_def es_machine_step_client_bytes_def es_outputs_to_trace_def)
  have head_run: \<open>es_machine_run config (map Es_machine_client_bytes segments) = Some (\<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr>, map Client_bytes_received segments)\<close>
    using split after_empty run_before enabled last unfolding es_machine_run_def by (simp add: es_machine_run_from_append)
  have invariant': \<open>es_chunked_inv config \<lparr> es_ms_decoder = st3, es_ms_pipeline = state1 \<rparr> (es_chunk_start_position cs last_line) (es_segments_bytes body_reads)\<close>
    using invariant assms(13) by simp
  have body_ne: \<open>body_reads \<noteq> []\<close> using assms(13) es_wire_not_empty[of cs last_line] by (cases body_reads) (auto simp add: es_segments_bytes_def)
  from es_c2_chunked_request_trace[OF head_run invariant' body_ne assms(14)]
  show ?thesis by blast
qed

end
