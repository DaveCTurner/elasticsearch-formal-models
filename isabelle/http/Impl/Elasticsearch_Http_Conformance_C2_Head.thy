theory Elasticsearch_Http_Conformance_C2_Head
  imports Elasticsearch_Http_Head_Completeness Elasticsearch_Http_Connection_Machine
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>C2 for the head, end to end.\<close> @{text Elasticsearch_Http_Head_Completeness} shows that, for every segmentation of the client's bytes, the first object that the decoder emits
  for an acceptable head is the request with result success. This theory carries that result through the pipeline and the machine
  (@{text Elasticsearch_Http_Connection_Machine}): the machine does not answer or close before the request is handed over, and the request is then dispatched to the REST layer
  (or, for a chunked request, held by @{text Netty4EmptyChunkHandler} until its first content, which is the behaviour of the Java).

  \<^enum> Section 1: where in the segmentation the first object appears (a property of @{const netty_channel_read_all}). The segments before it produce no object.
  \<^enum> Section 2: the pipeline. A request that the transport lets through (@{text es_transport_lets_request_through}) produces no response and no close and leaves the channel open
    (@{text es_pipeline_step_lets_request_through}).
  \<^enum> Section 3: the machine. The segments before the first object produce exactly the trace @{const Client_bytes_received} for each of them
    (@{text es_machine_run_segments_without_objects}).
  \<^enum> Section 4: the theorem @{text es_c2_head_machine}: for an acceptable head, in every segmentation, the machine's run over the segments up to and including the one that completes the
    head has no server event, and the request that the decoder emits is the first thing that the pipeline sees.

  \<^bold>\<open>What this is not.\<close> It is not the trace statement @{const well_formed_input_not_rejected_by_syntax}, which speaks about a \<^emph>\<open>complete\<close> request. That needs the body phase
  (the acceptance of a well-formed chunked or Content-Length body for all segmentations), which is not proved. It is also not conditional on the REST layer: nothing in this section
  involves a REST response, so no contract is assumed. The statement is about the machine \<^emph>\<open>before\<close> any answer of the REST layer is possible.

  \<^bold>\<open>Premises of the transport.\<close> The pipeline itself may answer a request that the decoder accepted, and rightly so: with 417 (an @{verbatim \<open>Expect\<close>} other than 100-continue),
  with 413 (a declared @{verbatim \<open>Content-Length\<close>} over @{verbatim \<open>http.max_content_length\<close>}), and with the interim @{verbatim \<open>100 Continue\<close>}. These are policy, not syntax. The head theorem
  excludes them with the named premise @{text es_transport_lets_request_through}. (An accepted @{verbatim \<open>Expect: 100-continue\<close>} is an interim response outside the REST contract,
  CONTRACTS.md; it is excluded here because the machine renders it as @{const Server_bytes_sent}.)
\<close>

section \<open>1. The segmentation: where the first object appears\<close>

text \<open>
  If the decoder emits an object at all, the segments split into the segments before the one that produced the first object (they produced none, and left the decoder in the state
  @{text st1}), the segment that produced it, and the rest.
\<close>

lemma netty_channel_read_all_first_object:
  assumes \<open>snd (netty_channel_read_all variant config segments st) = object # objects\<close>
  shows \<open>\<exists>before segment after st1 objects1.
    segments = before @ segment # after \<and> netty_channel_read_all variant config before st = (st1, []) \<and>
    snd (netty_channel_read variant config st1 segment) = object # objects1\<close>
  using assms
proof (induction segments arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons segment segments)
  obtain st1 out1 where read: \<open>netty_channel_read variant config st segment = (st1, out1)\<close> by (cases \<open>netty_channel_read variant config st segment\<close>) blast
  obtain st2 out2 where all: \<open>netty_channel_read_all variant config segments st1 = (st2, out2)\<close> by (cases \<open>netty_channel_read_all variant config segments st1\<close>) blast
  have total: \<open>out1 @ out2 = object # objects\<close> using Cons.prems read all by simp
  show ?case
  proof (cases out1)
    case Nil
    with total all have \<open>snd (netty_channel_read_all variant config segments st1) = object # objects\<close> by simp
    from Cons.IH[OF this] obtain before segment' after st1' objects1 where
      \<open>segments = before @ segment' # after\<close> \<open>netty_channel_read_all variant config before st1 = (st1', [])\<close>
      \<open>snd (netty_channel_read variant config st1' segment') = object # objects1\<close> by blast
    then show ?thesis using read Nil by (intro exI[of _ \<open>segment # before\<close>]) auto
  next
    case (Cons first_out rest_out)
    with total have \<open>first_out = object\<close> by simp
    with Cons read show ?thesis by (intro exI[of _ \<open>[]\<close>] exI[of _ segment] exI[of _ segments] exI[of _ st] exI[of _ rest_out]) simp
  qed
qed

section \<open>2. The pipeline lets an accepted request through\<close>

text \<open>
  The pipeline's own decisions about an accepted request, which are not about syntax: the content size handler answers 417 for an @{verbatim \<open>Expect\<close>} that is not 100-continue
  and 413 for a declared length over the limit (@{const es_content_size_handle_request}, Java @{verbatim \<open>Netty4HttpContentSizeHandler.handleRequest\<close>}), it writes 100 Continue for an
  accepted expectation, and the transport answers 400 when it cannot build the REST request (@{const es_rest_request_parse_fails}, an environment predicate; false in the default
  settings). A request that the transport lets through is one for which none of that happens.
\<close>

definition es_transport_lets_request_through ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> netty_http_request \<Rightarrow> bool\<close> where
  \<open>es_transport_lets_request_through variant settings request =
    (es_content_size_expect_value variant request = None \<and>
     (\<exists>content_length. es_http_util_get_content_length request (- 1) = Netty_returns content_length \<and> content_length \<le> es_max_content_length settings) \<and>
     \<not> es_rest_request_parse_fails settings request)\<close>

text \<open>
  A request with result success that the transport lets through, from the initial state of the pipeline: no response is written, the channel stays open, and the only output is the
  hand-over to the REST layer (none if the request is chunked, which @{text Netty4EmptyChunkHandler} holds until the first content).
\<close>

lemma es_pipeline_step_lets_request_through:
  assumes \<open>netty_req_result request = Netty_decoder_success\<close> \<open>es_transport_lets_request_through variant settings request\<close>
  shows \<open>\<exists>state1 outputs.
    es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, outputs) \<and>
    es_ps_channel_open state1 \<and> es_outputs_to_trace outputs = [] \<and> (outputs = [] \<or> (\<exists>sequence request'. outputs = [Es_request_dispatched_to_rest sequence request']))\<close>
proof -
  from assms(2) obtain content_length where
    expect: \<open>es_content_size_expect_value variant request = None\<close>
    and length: \<open>es_http_util_get_content_length request (- 1) = Netty_returns content_length\<close> \<open>content_length \<le> es_max_content_length settings\<close>
    and parse: \<open>\<not> es_rest_request_parse_fails settings request\<close>
    unfolding es_transport_lets_request_through_def by blast
  have within_limit: \<open>\<not> es_max_content_length settings < content_length\<close> using length(2) by simp
  show ?thesis
    by (cases \<open>netty_is_transfer_encoding_chunked (netty_req_headers request)\<close>; cases \<open>netty_req_full request\<close>)
      (simp_all add: Let_def es_pipeline_step_def es_pipeline_initial_state_def es_content_size_receive_def es_content_size_channel_read_def
        es_content_size_handle_request_def es_content_size_accept_request_def es_content_size_initial_state_def assms(1) expect length(1) within_limit parse
        es_run_content_size_effects_def es_empty_chunk_receive_def es_empty_chunk_channel_read_def es_pipelining_receive_def
        es_pipelining_channel_read_def es_pipelining_read_request_def es_pipelining_initial_state_def es_pipelining_finish_read_def
        es_content_is_last_def es_run_empty_chunk_effects_def es_run_pipelining_effect_def es_incoming_request_def es_handle_incoming_request_def
        es_dispatch_request_def es_transport_initial_state_def es_outputs_until_close_def es_output_to_trace_def es_outputs_to_trace_def
        es_empty_chunk_initial_state_def es_run_pipelining_effects_def es_run_transport_effects_def es_run_transport_effect_def)
qed

section \<open>3. The machine: segments that produce no object\<close>

text \<open>
  The segments before the first object produce no event but the client's bytes, and leave the pipeline untouched.
\<close>

lemma es_machine_run_segments_without_objects:
  assumes \<open>netty_channel_read_all (es_mc_decoder_variant config) (es_mc_decoder_config config) before (es_ms_decoder state) = (decoder1, [])\<close>
    \<open>\<forall>segment \<in> set before. segment \<noteq> []\<close> \<open>es_ps_channel_open (es_ms_pipeline state)\<close>
  shows \<open>es_machine_run_from config state trace (map Es_machine_client_bytes before)
    = Some (state\<lparr> es_ms_decoder := decoder1 \<rparr>, trace @ map Client_bytes_received before)\<close>
  using assms
proof (induction before arbitrary: state trace decoder1)
  case Nil
  then show ?case by simp
next
  case (Cons segment before)
  obtain decoder2 out where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) segment = (decoder2, out)\<close>
    by (cases \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) segment\<close>) blast
  obtain decoder3 out3 where all: \<open>netty_channel_read_all (es_mc_decoder_variant config) (es_mc_decoder_config config) before decoder2 = (decoder3, out3)\<close>
    by (cases \<open>netty_channel_read_all (es_mc_decoder_variant config) (es_mc_decoder_config config) before decoder2\<close>) blast
  from Cons.prems(1) read all have no_out: \<open>out = []\<close> \<open>out3 = []\<close> \<open>decoder3 = decoder1\<close> by simp_all
  let ?state2 = \<open>state\<lparr> es_ms_decoder := decoder2 \<rparr>\<close>
  have step: \<open>es_machine_step config state (Es_machine_client_bytes segment) = (?state2, [Client_bytes_received segment])\<close>
    using read no_out by (simp add: es_machine_step_def es_machine_step_client_bytes_def es_outputs_to_trace_def)
  have enabled: \<open>es_machine_enabled state (Es_machine_client_bytes segment)\<close>
    using Cons.prems(2,3) by (simp add: es_machine_enabled_def)
  have \<open>es_machine_run_from config ?state2 (trace @ [Client_bytes_received segment]) (map Es_machine_client_bytes before)
    = Some (?state2\<lparr> es_ms_decoder := decoder1 \<rparr>, (trace @ [Client_bytes_received segment]) @ map Client_bytes_received before)\<close>
    using Cons.IH[of ?state2 decoder1] all no_out Cons.prems(2,3) by simp
  then show ?case using enabled step by simp
qed

section \<open>4. C2 for the head at machine level\<close>

text \<open>
  \<^bold>\<open>Statement.\<close> The client's bytes are an acceptable head and anything else, in any segmentation into reads, and the transport lets the request through. Then the segments split
  into the segments @{text before} that the decoder consumes without emitting anything, the segment that completes the head, and the rest, and:

  \<^enum> the machine's run over @{text before} is exactly the trace of the client's segments, with no response and no close, and leaves the pipeline in its initial state;
  \<^enum> the decoder, reading the next segment, emits the request with result success as its first object;
  \<^enum> the pipeline, receiving that request first, writes nothing and does not close, and either dispatches the request to the REST layer or holds it (chunked).

  What follows the request in the same read (the body, or a defective tail) is the business of the body phase.
\<close>

theorem es_c2_head_machine:
  fixes config :: es_machine_config
  assumes \<open>netty_bytes_of_string (concat segments) = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail)\<close>
    \<open>\<forall>segment \<in> set segments. segment \<noteq> []\<close>
    \<open>es_ok_request_line (es_mc_decoder_variant config) (netty_ds_line_parser (es_ms_decoder (es_machine_initial_state config))) line\<close>
    \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>es_ok_stage_block (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder (es_machine_initial_state config)) line block\<close>
    \<open>netty_default_strict_crlf_check (es_mc_decoder_config config) = Some strict_exception\<close> \<open>netty_config_chunked_supported (es_mc_decoder_config config)\<close>
    \<open>\<And>request. netty_req_result request = Netty_decoder_success \<Longrightarrow> es_transport_lets_request_through (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) request\<close>
  shows \<open>\<exists>before segment after decoder1 request objects1 state1 outputs.
    segments = before @ segment # after \<and>
    es_machine_run config (map Es_machine_client_bytes before)
      = Some (\<lparr> es_ms_decoder = decoder1, es_ms_pipeline = es_pipeline_initial_state \<rparr>, map Client_bytes_received before) \<and>
    snd (netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) decoder1 (segment)) = Netty_http_request_object request # objects1 \<and>
    netty_req_result request = Netty_decoder_success \<and>
    es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (state1, outputs) \<and>
    es_ps_channel_open state1 \<and> es_outputs_to_trace outputs = [] \<and>
    (outputs = [] \<or> (\<exists>sequence request'. outputs = [Es_request_dispatched_to_rest sequence request']))\<close>
proof -
  let ?variant = \<open>es_mc_decoder_variant config\<close> and ?config = \<open>es_mc_decoder_config config\<close>
  have initial_decoder: \<open>es_ms_decoder (es_machine_initial_state config) = netty_initial_decoder_state ?variant ?config\<close>
    by (simp add: es_machine_initial_state_def)
  have initial_pipeline: \<open>es_ms_pipeline (es_machine_initial_state config) = es_pipeline_initial_state\<close>
    by (simp add: es_machine_initial_state_def)
  have request_line: \<open>es_ok_request_line ?variant (netty_ds_line_parser (netty_initial_decoder_state ?variant ?config)) line\<close>
    using assms(3) initial_decoder by simp
  have stage: \<open>es_ok_stage_block ?variant ?config (netty_initial_decoder_state ?variant ?config) line block\<close>
    using assms(5) initial_decoder by simp
  note all = es_head_accepted_for_all_segmentations[OF assms(1) request_line assms(4) stage assms(6,7)]
  obtain request rest where first:
    \<open>snd (netty_channel_read_all ?variant ?config segments (netty_initial_decoder_state ?variant ?config)) = Netty_http_request_object request # rest\<close>
    and success: \<open>netty_req_result request = Netty_decoder_success\<close> using all by blast
  from netty_channel_read_all_first_object[OF first]
  obtain before segment after st1 objects1 where
    split: \<open>segments = before @ segment # after\<close> and before: \<open>netty_channel_read_all ?variant ?config before (netty_initial_decoder_state ?variant ?config) = (st1, [])\<close>
    and read: \<open>snd (netty_channel_read ?variant ?config st1 segment) = Netty_http_request_object request # objects1\<close> by blast
  have nonempty: \<open>\<forall>segment \<in> set before. segment \<noteq> []\<close> using assms(2) split by auto
  have run: \<open>es_machine_run config (map Es_machine_client_bytes before)
      = Some (\<lparr> es_ms_decoder = st1, es_ms_pipeline = es_pipeline_initial_state \<rparr>, map Client_bytes_received before)\<close>
    unfolding es_machine_run_def
    using es_machine_run_segments_without_objects[of config before \<open>es_machine_initial_state config\<close> st1 \<open>[]\<close>] before nonempty
    by (simp add: initial_decoder initial_pipeline es_machine_initial_state_def es_pipeline_initial_state_def)
  note lets = es_pipeline_step_lets_request_through[OF success assms(8)[OF success]]
  show ?thesis
    using split run read success lets by blast
qed

end
