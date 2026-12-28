theory Elasticsearch_Http_Conformance_C1
  imports "../Requirements/Connection_Trace" Netty_Segmentation_Independence Elasticsearch_Http_Connection_Machine
begin

section \<open>Overview\<close>

text \<open>
  Step E2 of @{verbatim \<open>conformance/PLAN.md\<close>}, first cut: the claim C1 (malformed input is rejected with the prescribed status and the connection is closed,
  @{text malformed_input_rejected} of @{text Connection_Trace}) for the machine @{text es_machine_behaviour}. The claim is proved in layers, from the response
  back to the bytes, and the layers that are not proved yet are stated as hypotheses or as explicit exceptions. Nothing is hidden: every assumption is a named
  definition below.

  \<^bold>\<open>Hypotheses of the claim.\<close>
  \<^enum> (a) @{text es_variant_assumed_fixes}, in the pipeline (@{text es_mc_pipeline_variant}) and in the decoder (@{text es_mc_decoder_variant} is
    @{text netty_variant_assumed_fixes}): the fixes AF-01 to AF-16 of @{verbatim \<open>conformance/ASSUMED_FIXES.md\<close>}. Without them the claim is false, for the reasons of
    AF-01 and AF-02 (see the examples of @{text Elasticsearch_Http_Connection_Machine} and Section 6 below).
  \<^enum> (b) The contract of the REST layer: not an assumption of this theory but a part of the machine, whose environment event @{text Es_machine_rest_response_ready}
    is only enabled for a request that is pending and with a response that satisfies @{text es_rest_response_contract} (@{verbatim \<open>conformance/CONTRACTS.md\<close>}).
    The head-phase scope of this first cut does not need more: while the decoder has not produced the first request there is nothing pending.
  \<^enum> (c) The decoder's limits do not bind: @{text netty_limits_ok} for the client's bytes, and the resumability of the decoder under it
    (@{text "netty_resumable variant config netty_limits_ok"}, the unproved hypothesis of @{text Netty_Segmentation_Independence}, Section 4), which makes the
    verdict independent of how the bytes are cut into reads. Both are combined in @{text es_limits_hypothesis} (Section 4).
  \<^enum> (d) The client's side stays open until the bytes are delivered: a FIN is an event of @{text es_machine_behaviour} that closes the connection without a response
    (the trace cannot say that the client closed first), so the full behaviour is too weak for C1 and this theory uses @{text es_machine_behaviour_open_client}
    (Section 2). This is a finding about the machine of step D2/D3, see Section 6.

  \<^bold>\<open>Layers.\<close>
  \<^enum> Section 1, \<^emph>\<open>pipeline\<close>: a failed request head that is the first object that the decoder emits is answered with a 400 that carries @{verbatim \<open>Connection: close\<close>} and
    the channel is closed. One lemma per stage: @{text Netty4HttpContentSizeHandler}, @{text Netty4EmptyChunkHandler}, @{text Netty4HttpPipeliningHandler},
    @{text AbstractHttpServerTransport}/@{text DefaultRestChannel}, the write. All proved.
  \<^enum> Section 2, \<^emph>\<open>machine\<close>: the pipeline lemma lifted to the traces of the machine (@{text es_decoder_fails_first_head}, the decoder-level premise, becomes a
    first response with status 400 and a close in every complete trace). Proved, given the premise.
  \<^enum> Section 2 also contains the machine without FIN (@{text es_machine_behaviour_open_client}, a sub-behaviour of the full one), with the phase invariant of its executions.
  \<^enum> Section 3, \<^emph>\<open>behaviour\<close>: the statement for C1 as a theorem about complete traces (@{text es_c1_of_covered_streams}): if every malformed stream is covered by a
    requirement row and the decoder-level premise, the open-client behaviour conforms to C1.
  \<^enum> Section 4, \<^emph>\<open>segmentation\<close>: from the whole-buffer decoder to every segmentation (the premise for all reads), under hypothesis (c).
  \<^enum> Section 5, \<^emph>\<open>decoder, rows\<close>: ``the stream is malformed in the row's sense implies that the decoder rejects the head'', row by row. Proved so far: R9112-5.1-01 and
    R9112-2.2-09, at the level of the header lines (@{const netty_read_headers_loop}); the bridge from bytes to lines is an explicit exception, as is every other row
    (@{text es_c1_row_exceptions}, each with its reason).
  \<^enum> Section 6, \<^emph>\<open>examples\<close>: executable cases (the AF-01 and AF-02 examples are in @{text Elasticsearch_Http_Connection_Machine}), and the FIN finding.
\<close>

section \<open>1. Pipeline: a failed request head is answered with 400 and a close\<close>

text \<open>
  A \<^emph>\<open>failed head\<close> is a request object that carries a decoder failure: the decoder's way to report a malformed request line or header section
  (@{verbatim \<open>HttpObjectDecoder.invalidMessage\<close>}). The first-request case is the one of the head phase: nothing is pending, the pipelining handler's read and write
  sequences are both 0, so the response has no earlier response to wait for.
\<close>

definition es_is_failed_head :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>es_is_failed_head obj =
    (case obj of
       Netty_http_request_object request \<Rightarrow> netty_req_result request \<noteq> Netty_decoder_success
     | _ \<Rightarrow> False)\<close>

text \<open>The response that the transport writes for a failed head: status 400, the version of the request (@{verbatim \<open>createResponse\<close>}), the close header (AF-11, AF-01).\<close>

definition es_bad_request_close_response :: \<open>netty_http_request \<Rightarrow> es_response\<close> where
  \<open>es_bad_request_close_response request =
    \<lparr> es_resp_status = 400, es_resp_version = netty_rl_version (netty_req_line request),
      es_resp_connection_close_header = True, es_resp_body = Es_body_error_json \<rparr>\<close>

subsection \<open>Stage 1: Netty4HttpContentSizeHandler passes the failed head on\<close>

text \<open>
  [N4/Netty4HttpContentSizeHandler.java]
  @{verbatim \<open>if (request.decoderResult().isFailure()) { ctx.fireChannelRead(request); return; }\<close>}

  (in the model, @{text es_content_size_handle_request}: the failed request is passed on, whatever the handler's state, and the handler ignores its content.)
\<close>

lemma es_stage_content_size_passes_failed_head:
  assumes \<open>netty_req_result request = Netty_decoder_failure cause\<close>
  shows \<open>snd (es_content_size_channel_read variant settings state (Netty_http_request_object request)) =
    [Es_fire_channel_read (Es_decoded_object (Netty_http_request_object request))]\<close>
  using assms by (simp add: es_content_size_channel_read_def es_content_size_handle_request_def)

subsection \<open>Stage 2: Netty4EmptyChunkHandler passes the failed head on\<close>

text \<open>
  A request is held back only if it was decoded successfully and is chunked (@{text es_empty_chunk_channel_read}); a failed head is fired unchanged.
\<close>

lemma es_stage_empty_chunk_passes_failed_head:
  assumes \<open>netty_req_result request = Netty_decoder_failure cause\<close>
  shows \<open>snd (es_empty_chunk_channel_read state (Es_decoded_object (Netty_http_request_object request))) =
    [Es_fire_channel_read (Es_decoded_object (Netty_http_request_object request))]\<close>
  using assms by (simp add: es_empty_chunk_channel_read_def)

subsection \<open>Stage 3: Netty4HttpPipeliningHandler numbers the request and hands it to the transport\<close>

text \<open>
  [N4/Netty4HttpPipeliningHandler.java:120-160] The request gets the next sequence number, and goes to the transport with its decoder failure as the inbound
  exception (@{verbatim \<open>Netty4HttpRequest.getInboundException\<close>}). In the initial state the number is 0.
\<close>

lemma es_stage_pipelining_numbers_failed_head:
  assumes \<open>netty_req_result request = Netty_decoder_failure cause\<close>
  shows \<open>snd (es_pipelining_channel_read variant es_pipelining_initial_state (Es_decoded_object (Netty_http_request_object request))) =
    [Es_incoming_request 0 request (Some cause)]\<close>
  using assms
  by (simp add: es_pipelining_channel_read_def es_pipelining_read_request_def es_pipelining_initial_state_def)

subsection \<open>Stage 4: the transport answers a request with an inbound exception as a bad request\<close>

text \<open>
  [H/AbstractHttpServerTransport.java:521-542] @{verbatim \<open>if (badRequestCause != null) { dispatcher.dispatchBadRequest(channel, threadContext, badRequestCause);\<close>}
  and [R/RestController.java:442-470] @{verbatim \<open>channel.sendResponse(new RestResponse(channel, BAD_REQUEST, e));\<close>}; the channel
  (@{verbatim \<open>H/DefaultRestChannel.java:95-103\<close>}) closes after the response when the request is bad (AF-01) and writes @{verbatim \<open>Connection: close\<close>} (AF-11).
\<close>

lemma es_stage_transport_answers_failed_head:
  assumes \<open>variant = es_variant_assumed_fixes\<close>
  shows \<open>es_incoming_request variant settings transport sequence request (Some cause) =
    (transport, [Es_send_response \<lparr> es_n4_sequence = sequence, es_n4_response = es_bad_request_close_response request, es_n4_close_after_write = True \<rparr>])\<close>
  using assms
  by (simp add: es_incoming_request_def es_handle_incoming_request_def es_dispatch_request_def es_rest_controller_dispatch_bad_request_def
      es_default_rest_channel_send_response_def es_default_rest_channel_closes_after_response_def es_default_rest_channel_connection_close_header_def
      es_variant_assumed_fixes_def es_bad_request_close_response_def)

subsection \<open>Stage 5: the write releases the response and the close follows it\<close>

text \<open>
  [N4/Netty4HttpPipeliningHandler.java:178-191] With write sequence 0, nothing held, and the response of sequence 0 nothing is held back: it is written and, since it was registered
  with a close, the channel is closed after it.
\<close>

lemma es_stage_write_releases_first_response:
  assumes \<open>es_pp_write_sequence state = 0\<close> \<open>es_pp_holding_queue state = []\<close>
  shows \<open>es_pipelining_write settings state \<lparr> es_n4_sequence = 0, es_n4_response = response, es_n4_close_after_write = True \<rparr> =
    (state\<lparr> es_pp_write_sequence := 1 \<rparr>, [Es_response_written response, Es_channel_closed])\<close>
  using assms by (simp add: es_pipelining_write_def es_pipelining_do_write_full_response_def)

subsection \<open>The pipeline lemma\<close>

text \<open>
  The five stages in sequence. The settings are arbitrary, the first event is a failed head, and whatever follows is ignored: the channel is closed.
\<close>

lemma es_pipeline_failed_head_first:
  assumes \<open>es_is_failed_head obj\<close> \<open>variant = es_variant_assumed_fixes\<close>
  obtains request where \<open>obj = Netty_http_request_object request\<close>
    \<open>snd (es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted obj)) =
       [Es_response_written (es_bad_request_close_response request), Es_channel_closed]\<close>
    \<open>\<not> es_ps_channel_open (fst (es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted obj)))\<close>
proof -
  from assms(1) obtain request where obj: \<open>obj = Netty_http_request_object request\<close> and not_success: \<open>netty_req_result request \<noteq> Netty_decoder_success\<close>
    by (cases obj) (auto simp: es_is_failed_head_def)
  from not_success obtain cause where fail: \<open>netty_req_result request = Netty_decoder_failure cause\<close>
    by (cases \<open>netty_req_result request\<close>) auto
  have run: \<open>es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted obj) \<in>
      {(state, [Es_response_written (es_bad_request_close_response request), Es_channel_closed]) | state. \<not> es_ps_channel_open state}\<close>
    using fail obj assms(2)
    by (simp add: es_pipeline_step_def es_pipeline_initial_state_def es_content_size_receive_def es_empty_chunk_receive_def es_pipelining_receive_def
        es_content_size_channel_read_def es_content_size_handle_request_def es_run_content_size_effects.simps es_empty_chunk_channel_read_def
        es_run_empty_chunk_effects.simps es_pipelining_channel_read_def es_pipelining_read_request_def es_pipelining_initial_state_def
        es_pipelining_finish_read_def es_run_pipelining_effects.simps es_run_pipelining_effect_def es_stage_transport_answers_failed_head
        es_run_transport_effects.simps es_run_transport_effect_def es_apply_send_response_def es_stage_write_releases_first_response
        es_outputs_until_close_def Let_def)
  show ?thesis
    using obj run by (intro that) auto
qed


section \<open>2. Machine: a failed first head gives status 400 and a close in every trace\<close>

text \<open>
  \<^bold>\<open>The decoder-level premise.\<close> The machine feeds the pipeline with what the decoder emits for the reads of the client. @{text es_decoder_fails_first_head}
  says what the decoder must do for the bytes @{text raw} that the client has sent: for every cutting of @{text raw} into reads, the first object that the decoder
  emits is a failed head. It is the interface to Sections 4 and 5, where it is derived from the requirement rows; here it is an assumption.

  A failed head is @{text es_is_failed_head}; it must also be one whose response can be rendered (@{text es_object_answerable_failed_head}): the version of the
  request (the one of the request line when that was parsed, otherwise HTTP/1.0, @{verbatim \<open>HttpObjectDecoder.java:createInvalidMessage\<close>}) is HTTP/1.0 or
  HTTP/1.1. This is a decoder invariant that is not proved; the examples of Section 6 are the evidence.
\<close>

definition es_object_answerable_failed_head :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>es_object_answerable_failed_head obj =
    (es_is_failed_head obj \<and>
     (case obj of
        Netty_http_request_object request \<Rightarrow> netty_hv_text (netty_rl_version (netty_req_line request)) \<in> {''HTTP/1.0'', ''HTTP/1.1''}
      | _ \<Rightarrow> False))\<close>

definition es_decoder_reads :: \<open>es_machine_config \<Rightarrow> string list \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>es_decoder_reads config pieces =
    netty_channel_read_all (es_mc_decoder_variant config) (es_mc_decoder_config config) pieces (netty_initial_decoder_state (es_mc_decoder_config config))\<close>

definition es_decoder_fails_first_head :: \<open>es_machine_config \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>es_decoder_fails_first_head config raw =
    (raw \<noteq> [] \<and>
     (\<forall>pieces. concat pieces = raw \<longrightarrow>
        (\<exists>obj rest. snd (es_decoder_reads config pieces) = obj # rest \<and> es_object_answerable_failed_head obj)))\<close>

subsection \<open>Lemmas on the parts\<close>

lemma es_pipeline_run_closed:
  assumes \<open>\<not> es_ps_channel_open state\<close>
  shows \<open>es_pipeline_run variant settings state events = (state, [])\<close>
  using assms by (induction events) (simp_all add: es_pipeline_step_def)

lemma es_pipeline_run_failed_head_first:
  assumes \<open>es_is_failed_head obj\<close> \<open>variant = es_variant_assumed_fixes\<close>
  obtains request state where \<open>obj = Netty_http_request_object request\<close>
    \<open>es_pipeline_run variant settings es_pipeline_initial_state (map Es_decoder_emitted (obj # rest)) =
       (state, [Es_response_written (es_bad_request_close_response request), Es_channel_closed])\<close>
    \<open>\<not> es_ps_channel_open state\<close>
proof -
  obtain request where obj: \<open>obj = Netty_http_request_object request\<close>
    and step: \<open>snd (es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted obj)) =
       [Es_response_written (es_bad_request_close_response request), Es_channel_closed]\<close>
    and closed: \<open>\<not> es_ps_channel_open (fst (es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted obj)))\<close>
    using es_pipeline_failed_head_first[OF assms] by blast
  obtain state1 outputs1 where step_eq: \<open>es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted obj) = (state1, outputs1)\<close>
    by fastforce
  from step closed step_eq have \<open>outputs1 = [Es_response_written (es_bad_request_close_response request), Es_channel_closed]\<close> \<open>\<not> es_ps_channel_open state1\<close>
    by simp_all
  then show ?thesis
    using obj step_eq es_pipeline_run_closed[of state1 variant settings] by (intro that) simp_all
qed

lemma es_pipeline_run_failed_head_first_ex:
  assumes \<open>es_is_failed_head obj\<close> \<open>variant = es_variant_assumed_fixes\<close>
  shows \<open>\<exists>request state. obj = Netty_http_request_object request \<and>
    es_pipeline_run variant settings es_pipeline_initial_state (map Es_decoder_emitted (obj # rest)) =
      (state, [Es_response_written (es_bad_request_close_response request), Es_channel_closed]) \<and> \<not> es_ps_channel_open state\<close>
  using es_pipeline_run_failed_head_first[OF assms] by metis

lemma es_received_bytes_cons: \<open>received_bytes (event # rest) = event_received_bytes event @ received_bytes rest\<close>
  by (simp add: received_bytes_def)

lemma es_decoder_reads_append:
  \<open>netty_channel_read_all variant config (pieces @ [piece]) state =
    (let (state1, objects1) = netty_channel_read_all variant config pieces state;
         (state2, objects2) = netty_channel_read variant config state1 piece
     in (state2, objects1 @ objects2))\<close>
  by (induction pieces arbitrary: state) (auto split: prod.splits)

lemma es_received_bytes_client_pieces: \<open>received_bytes (map Client_bytes_received pieces) = concat pieces\<close>
  by (induction pieces) (simp_all add: received_bytes_def)

lemma es_sent_bytes_client_pieces: \<open>sent_bytes (map Client_bytes_received pieces) = []\<close>
  by (simp add: sent_bytes_def)

lemma es_outputs_to_trace_received: \<open>received_bytes (es_outputs_to_trace outputs) = []\<close>
proof (induction outputs)
  case Nil
  then show ?case by (simp add: received_bytes_def es_outputs_to_trace_def)
next
  case (Cons first_output rest)
  then show ?case by (cases first_output) (simp_all add: received_bytes_def es_outputs_to_trace_def)
qed

text \<open>
  The rendering of the response to a failed head is a status line with status 400, followed by the close header. This is the part of the rendering that C1 reads.
\<close>

lemma es_first_response_has_status_of_line:
  assumes \<open>line \<in> lang status_line\<close> \<open>status_code_value (take 3 (drop 9 line)) = status\<close>
  shows \<open>first_response_has_status status (line @ crlf_octets @ rest)\<close>
  using assms unfolding first_response_has_status_def by blast

lemma es_bad_request_response_has_status_400:
  assumes \<open>netty_hv_text (netty_rl_version (netty_req_line request)) \<in> {''HTTP/1.0'', ''HTTP/1.1''}\<close>
  shows \<open>first_response_has_status 400 (es_render_response (es_bad_request_close_response request))\<close>
proof -
  have digits: \<open>es_status_code_digits 400 = ''400''\<close> and phrase: \<open>es_reason_phrase 400 = ''Bad Request''\<close>
    by eval+
  have line_10: \<open>''HTTP/1.0 400 Bad Request'' \<in> lang status_line\<close> and line_11: \<open>''HTTP/1.1 400 Bad Request'' \<in> lang status_line\<close>
    by (subst lang_iff_rm, eval)+
  have code_10: \<open>status_code_value (take 3 (drop 9 ''HTTP/1.0 400 Bad Request'')) = 400\<close>
    and code_11: \<open>status_code_value (take 3 (drop 9 ''HTTP/1.1 400 Bad Request'')) = 400\<close>
    by eval+
  from assms show ?thesis
    unfolding es_render_response_def es_bad_request_close_response_def
    using es_first_response_has_status_of_line[OF line_10 code_10] es_first_response_has_status_of_line[OF line_11 code_11]
    by (auto simp: digits phrase es_render_connection_close_header_def)
qed

subsection \<open>The machine without FIN\<close>

text \<open>
  \<^bold>\<open>Finding about the machine of D2/D3.\<close> In @{text es_machine_behaviour} the client's end of input is an event whose trace is @{const Connection_closed_by_server}
  (@{text es_machine_step_client_input_closed}). @{text Connection_trace} does not have the client's FIN as an event (the modelling choice in its section on complete
  traces), so in the trace @{text "[Client_bytes_received partial_head, Connection_closed_by_server]"} the server's close at the FIN is indistinguishable from a
  close of a connection whose request was rejected silently: the trace is a complete trace of case 2 of @{text client_input_delivered} (the server closed, the rest
  was not delivered) without any response. The full behaviour therefore does \<^emph>\<open>not\<close> satisfy @{text conforms_C1}: it is too weak, not because of a bug in the server
  (closing at the FIN is right, RFC 9112 \<section>8) but because the trace language cannot tell the two closes apart. This theory restricts the machine to executions
  in which the client does not send a FIN (hypothesis (d)); the decision whether to add a FIN event to @{text Connection_trace} is open (see the reply).
\<close>

inductive es_machine_execution_open_client :: \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> connection_trace \<Rightarrow> bool\<close> for config where
  es_machine_execution_open_client_initial: \<open>es_machine_execution_open_client config (es_machine_initial_state config) []\<close>
| es_machine_execution_open_client_step:
    \<open>es_machine_execution_open_client config state trace \<Longrightarrow> es_machine_enabled state event \<Longrightarrow> event \<noteq> Es_machine_client_input_closed \<Longrightarrow>
      es_machine_step config state event = (state', new_events) \<Longrightarrow> es_machine_execution_open_client config state' (trace @ new_events)\<close>

lemma es_machine_execution_open_client_is_execution:
  assumes \<open>es_machine_execution_open_client config state trace\<close>
  shows \<open>es_machine_execution config state trace\<close>
  using assms by induction (auto intro: es_machine_execution.intros)

definition es_machine_behaviour_open_client :: \<open>es_machine_config \<Rightarrow> connection_behaviour\<close> where
  \<open>es_machine_behaviour_open_client config =
    \<lparr> behaviour_traces = {trace. \<exists>state. es_machine_execution_open_client config state trace},
      behaviour_quiescent = (\<lambda>trace. \<exists>state. es_machine_execution_open_client config state trace \<and> es_machine_quiescent_state state) \<rparr>\<close>

lemma es_machine_behaviour_open_client_traces:
  \<open>behaviour_traces (es_machine_behaviour_open_client config) \<subseteq> behaviour_traces (es_machine_behaviour config)\<close>
  unfolding es_machine_behaviour_open_client_def es_machine_behaviour_def using es_machine_execution_open_client_is_execution by auto

subsection \<open>The shape of the steps\<close>

lemma es_machine_step_client_bytes_shape:
  assumes \<open>es_machine_step config state (Es_machine_client_bytes bytes) = (state', new_events)\<close>
  obtains decoder objects pipeline outputs where
    \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) bytes = (decoder, objects)\<close>
    \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted objects) = (pipeline, outputs)\<close>
    \<open>es_ms_decoder state' = decoder\<close> \<open>es_ms_pipeline state' = pipeline\<close> \<open>new_events = Client_bytes_received bytes # es_outputs_to_trace outputs\<close>
proof -
  obtain decoder objects where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) bytes = (decoder, objects)\<close>
    by fastforce
  obtain pipeline outputs where run:
    \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted objects) = (pipeline, outputs)\<close>
    by fastforce
  from assms read run have \<open>state' = \<lparr> es_ms_decoder = decoder, es_ms_pipeline = pipeline \<rparr>\<close> \<open>new_events = Client_bytes_received bytes # es_outputs_to_trace outputs\<close>
    by (simp_all add: es_machine_step_def es_machine_step_client_bytes_def)
  with read run show ?thesis by (intro that) simp_all
qed

lemma es_machine_step_rest_response_shape:
  assumes \<open>es_machine_step config state (Es_machine_rest_response_ready sequence response) = (state', new_events)\<close>
  obtains outputs where \<open>new_events = es_outputs_to_trace outputs\<close>
  using assms by (auto simp: es_machine_step_def es_machine_step_rest_response_def split: prod.splits)

lemma es_pending_sequences_initial_pipeline:
  assumes \<open>es_ms_pipeline state = es_pipeline_initial_state\<close>
  shows \<open>es_machine_pending_sequences state = []\<close>
  using assms by (simp add: es_machine_pending_sequences_def es_pipeline_initial_state_def es_transport_initial_state_def)

subsection \<open>The invariant\<close>

text \<open>
  Every trace of the machine without FIN is in one of three phases, where @{text es_decoder_reads} are the decoder's reads of the pieces received so far:
  \<^enum> (A) nothing has been emitted by the decoder yet: the trace is the received pieces, and the pipeline has not changed;
  \<^enum> (B) the first emitted object is an answerable failed head and the read that emitted it is the last event: the trace ends with the 400 for it and the close, and the
    channel is closed;
  \<^enum> (C) the first emitted object is something else (the case that the decoder premise rules out for the bytes it speaks about).
\<close>

lemma es_machine_execution_open_client_phases:
  assumes \<open>es_machine_execution_open_client config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close>
  shows
    \<open>(\<exists>pieces. trace = map Client_bytes_received pieces \<and> es_ms_decoder state = fst (es_decoder_reads config pieces) \<and>
        es_ms_pipeline state = es_pipeline_initial_state \<and> snd (es_decoder_reads config pieces) = [])
     \<or> (\<exists>pieces piece obj rest request.
          trace = map Client_bytes_received pieces @ [Client_bytes_received piece, Server_bytes_sent (es_render_response (es_bad_request_close_response request)),
            Connection_closed_by_server] \<and>
          snd (es_decoder_reads config (pieces @ [piece])) = obj # rest \<and> obj = Netty_http_request_object request \<and> es_object_answerable_failed_head obj \<and>
          \<not> es_ps_channel_open (es_ms_pipeline state))
     \<or> (\<exists>pieces obj rest. received_bytes trace = concat pieces \<and> snd (es_decoder_reads config pieces) = obj # rest \<and> \<not> es_object_answerable_failed_head obj)\<close>
  using assms(1)
proof induction
  case es_machine_execution_open_client_initial
  show ?case by (rule disjI1, rule exI[of _ \<open>[]\<close>]) (simp add: es_machine_initial_state_def es_decoder_reads_def)
next
  case (es_machine_execution_open_client_step state trace event state' new_events)
  from es_machine_execution_open_client_step.hyps(2)
  have channel_open: \<open>es_ps_channel_open (es_ms_pipeline state)\<close> by (simp add: es_machine_enabled_def)
  from es_machine_execution_open_client_step.IH consider (phase_a) \<open>\<exists>pieces. trace = map Client_bytes_received pieces \<and> es_ms_decoder state = fst (es_decoder_reads config pieces) \<and>
        es_ms_pipeline state = es_pipeline_initial_state \<and> snd (es_decoder_reads config pieces) = []\<close>
    | (phase_b) \<open>\<exists>pieces piece obj rest request.
          trace = map Client_bytes_received pieces @ [Client_bytes_received piece, Server_bytes_sent (es_render_response (es_bad_request_close_response request)),
            Connection_closed_by_server] \<and>
          snd (es_decoder_reads config (pieces @ [piece])) = obj # rest \<and> obj = Netty_http_request_object request \<and> es_object_answerable_failed_head obj \<and>
          \<not> es_ps_channel_open (es_ms_pipeline state)\<close>
    | (phase_c) \<open>\<exists>pieces obj rest. received_bytes trace = concat pieces \<and> snd (es_decoder_reads config pieces) = obj # rest \<and> \<not> es_object_answerable_failed_head obj\<close>
    by blast
  then show ?case
  proof cases
    case phase_a
    then obtain pieces where trace: \<open>trace = map Client_bytes_received pieces\<close> and decoder: \<open>es_ms_decoder state = fst (es_decoder_reads config pieces)\<close>
      and pipeline: \<open>es_ms_pipeline state = es_pipeline_initial_state\<close> and no_objects: \<open>snd (es_decoder_reads config pieces) = []\<close> by blast
    show ?thesis
    proof (cases event)
      case (Es_machine_client_bytes piece)
      from es_machine_step_client_bytes_shape[OF es_machine_execution_open_client_step.hyps(4)[unfolded Es_machine_client_bytes]]
      obtain decoder1 objects pipeline1 outputs where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) piece = (decoder1, objects)\<close>
        and run: \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted objects) = (pipeline1, outputs)\<close>
        and state_decoder: \<open>es_ms_decoder state' = decoder1\<close> and state_pipeline: \<open>es_ms_pipeline state' = pipeline1\<close>
        and events: \<open>new_events = Client_bytes_received piece # es_outputs_to_trace outputs\<close> .
      obtain decoder0 objects0 where reads0: \<open>es_decoder_reads config pieces = (decoder0, objects0)\<close> by fastforce
      have reads1: \<open>es_decoder_reads config (pieces @ [piece]) = (decoder1, objects)\<close>
        using reads0 decoder no_objects read by (simp add: es_decoder_reads_def es_decoder_reads_append[of _ _ pieces piece] Let_def)
      show ?thesis
      proof (cases objects)
        case Nil
        with run have \<open>pipeline1 = es_ms_pipeline state\<close> \<open>outputs = []\<close> by simp_all
        then show ?thesis
          using trace Nil reads1 state_decoder state_pipeline pipeline events
          by (intro disjI1 exI[of _ \<open>pieces @ [piece]\<close>]) (simp add: es_outputs_to_trace_def)
      next
        case (Cons obj rest)
        show ?thesis
        proof (cases \<open>es_object_answerable_failed_head obj\<close>)
          case True
          then have failed: \<open>es_is_failed_head obj\<close> by (simp add: es_object_answerable_failed_head_def)
          from es_pipeline_run_failed_head_first_ex[OF failed assms(2), where settings = \<open>es_mc_pipeline_settings config\<close> and rest = rest]
          obtain request pipeline2 where obj: \<open>obj = Netty_http_request_object request\<close>
            and run2: \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) es_pipeline_initial_state (map Es_decoder_emitted (obj # rest)) =
              (pipeline2, [Es_response_written (es_bad_request_close_response request), Es_channel_closed])\<close>
            and closed: \<open>\<not> es_ps_channel_open pipeline2\<close>
            by blast
          from run2 run pipeline Cons have \<open>pipeline1 = pipeline2\<close> \<open>outputs = [Es_response_written (es_bad_request_close_response request), Es_channel_closed]\<close> by simp_all
          then show ?thesis
            using trace Cons reads1 state_pipeline closed events obj True
            by (intro disjI2 disjI1 exI[of _ pieces] exI[of _ piece] exI[of _ obj] exI[of _ rest] exI[of _ request])
               (simp add: es_outputs_to_trace_def)
        next
          case False
          have \<open>received_bytes new_events_trace = concat (pieces @ [piece])\<close> if \<open>new_events_trace = trace @ new_events\<close> for new_events_trace
            using that trace events by (simp add: received_bytes_append es_received_bytes_client_pieces es_received_bytes_cons es_outputs_to_trace_received)
          then show ?thesis using reads1 Cons False by (intro disjI2 exI[of _ \<open>pieces @ [piece]\<close>] exI[of _ obj] exI[of _ rest]) simp
        qed
      qed
    next
      case Es_machine_client_input_closed
      with es_machine_execution_open_client_step.hyps(3)
      show ?thesis by simp
    next
      case (Es_machine_rest_response_ready sequence response)
      with es_machine_execution_open_client_step.hyps(2) pipeline es_pending_sequences_initial_pipeline
      have False
        by (simp add: es_machine_enabled_def)
      then show ?thesis ..
    qed
  next
    case phase_b
    with channel_open show ?thesis by auto
  next
    case phase_c
    then obtain pieces obj rest where received: \<open>received_bytes trace = concat pieces\<close> and reads: \<open>snd (es_decoder_reads config pieces) = obj # rest\<close>
      and not_answerable: \<open>\<not> es_object_answerable_failed_head obj\<close> by blast
    show ?thesis
    proof (cases event)
      case (Es_machine_client_bytes piece)
      from es_machine_step_client_bytes_shape[OF es_machine_execution_open_client_step.hyps(4)[unfolded Es_machine_client_bytes]]
      obtain decoder1 objects outputs where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) piece = (decoder1, objects)\<close>
        and events: \<open>new_events = Client_bytes_received piece # es_outputs_to_trace outputs\<close> by blast
      obtain decoder0 where reads0: \<open>es_decoder_reads config pieces = (decoder0, obj # rest)\<close>
        using reads by (metis surjective_pairing)
      obtain decoder2 objects2 where read2: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) decoder0 piece = (decoder2, objects2)\<close>
        by fastforce
      have reads2: \<open>es_decoder_reads config (pieces @ [piece]) = (decoder2, obj # rest @ objects2)\<close>
        using reads0[unfolded es_decoder_reads_def] read2 by (simp add: es_decoder_reads_def es_decoder_reads_append)
      then show ?thesis
        using received events not_answerable
        by (intro disjI2 exI[of _ \<open>pieces @ [piece]\<close>] exI[of _ obj])
           (simp add: received_bytes_append es_outputs_to_trace_received es_received_bytes_cons)
    next
      case Es_machine_client_input_closed
      with es_machine_execution_open_client_step.hyps(3)
      show ?thesis by simp
    next
      case (Es_machine_rest_response_ready sequence response)
      from es_machine_step_rest_response_shape[OF es_machine_execution_open_client_step.hyps(4)[unfolded Es_machine_rest_response_ready]]
      obtain outputs where \<open>new_events = es_outputs_to_trace outputs\<close> .
      then show ?thesis
        using received reads not_answerable by (intro disjI2 exI[of _ pieces] exI[of _ obj]) (simp add: received_bytes_append es_outputs_to_trace_received)
    qed
  qed
qed


subsection \<open>The machine lemma\<close>

text \<open>
  Every trace of the machine without FIN whose received bytes are the ones of the decoder premise starts its response with status 400 and ends with the server's close.
  The proof excludes phases (A) and (C) with the premise; phase (B) is the pipeline lemma.
\<close>

lemma es_machine_failed_head_answered_and_closed:
  assumes \<open>es_machine_execution_open_client config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close>
    \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
  shows \<open>first_response_has_status 400 (sent_bytes trace)\<close> \<open>server_closed_connection trace\<close>
proof -
  from es_machine_execution_open_client_phases[OF assms(1,2)]
  have \<open>first_response_has_status 400 (sent_bytes trace) \<and> server_closed_connection trace\<close>
  proof (elim disjE exE conjE)
    fix pieces
    assume \<open>trace = map Client_bytes_received pieces\<close> \<open>snd (es_decoder_reads config pieces) = []\<close>
    then show ?thesis
      using assms(3) unfolding es_decoder_fails_first_head_def by (auto simp: es_received_bytes_client_pieces)
  next
    fix pieces piece obj rest request
    assume trace: \<open>trace = map Client_bytes_received pieces @ [Client_bytes_received piece, Server_bytes_sent (es_render_response (es_bad_request_close_response request)),
        Connection_closed_by_server]\<close>
      and \<open>obj = Netty_http_request_object request\<close> \<open>es_object_answerable_failed_head obj\<close>
    then have version: \<open>netty_hv_text (netty_rl_version (netty_req_line request)) \<in> {''HTTP/1.0'', ''HTTP/1.1''}\<close>
      by (simp add: es_object_answerable_failed_head_def)
    have \<open>sent_bytes trace = es_render_response (es_bad_request_close_response request)\<close>
      by (simp add: trace sent_bytes_def)
    then show ?thesis using es_bad_request_response_has_status_400[OF version] by (simp add: trace server_closed_connection_def)
  next
    fix pieces obj rest
    assume \<open>received_bytes trace = concat pieces\<close> \<open>snd (es_decoder_reads config pieces) = obj # rest\<close> \<open>\<not> es_object_answerable_failed_head obj\<close>
    then show ?thesis
      using assms(3) unfolding es_decoder_fails_first_head_def by auto
  qed
  then show \<open>first_response_has_status 400 (sent_bytes trace)\<close> \<open>server_closed_connection trace\<close> by simp_all
qed

section \<open>3. Behaviour: C1 for the streams that the decoder premise covers\<close>

text \<open>
  C1 is a statement about complete traces and about every malformed stream. What is proved for a single trace is @{text es_c1_trace_of_violated_row}: if the delivered bytes
  violate an enabled row of @{const requirement_table} that prescribes status 400 with a closing origin that counts, and the decoder emits a failed head first for these
  bytes, then the trace is @{text malformed_input_rejected}. The statement for the whole behaviour, @{text es_c1_of_covered_streams}, is conditional on the streams being
  \<^emph>\<open>covered\<close>: every malformed stream has such a row and satisfies the decoder premise. Discharging the cover is the work of Sections 4 and 5 and of the later steps of E2;
  what is missing is listed in @{text es_c1_row_exceptions}.
\<close>

definition es_row_prescribes_rejection ::
  \<open>close_origin set \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>es_row_prescribes_rejection closing_origins cfg sel raw =
    (\<exists>row check. (row, check) \<in> set requirement_table \<and> sel row \<and> fires cfg raw check \<and> rq_status row = 400 \<and> rq_close row \<in> closing_origins)\<close>

theorem es_c1_trace_of_violated_row:
  assumes \<open>es_machine_execution_open_client config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close>
    \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close> \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof (rule malformed_input_rejected_I)
  from assms(3) obtain row check where row: \<open>(row, check) \<in> set requirement_table\<close> \<open>sel row\<close> \<open>fires cfg (received_bytes trace) check\<close>
    and status: \<open>rq_status row = 400\<close> and origin: \<open>rq_close row \<in> closing_origins\<close>
    unfolding es_row_prescribes_rejection_def by blast
  assume \<open>stream_malformed cfg sel (received_bytes trace)\<close>
  show \<open>\<exists>status \<in> prescribed_statuses cfg sel (received_bytes trace). first_response_has_status status (sent_bytes trace)\<close>
    using violated_row_status_is_prescribed[of row check sel cfg \<open>received_bytes trace\<close>, OF row(1) row(2) row(3)] status es_machine_failed_head_answered_and_closed(1)[OF assms(1,2,4)] by auto
  show \<open>close_obligation closing_origins cfg sel (received_bytes trace) \<Longrightarrow> server_closed_connection trace\<close>
    using es_machine_failed_head_answered_and_closed(2)[OF assms(1,2,4)] .
qed

theorem es_c1_of_covered_streams:
  assumes \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close>
    \<open>\<And>raw. stream_malformed cfg sel raw \<Longrightarrow> es_row_prescribes_rejection closing_origins cfg sel raw \<and> es_decoder_fails_first_head config raw\<close>
  shows \<open>conforms_C1 (es_machine_behaviour_open_client config) closing_origins cfg sel\<close>
  unfolding conforms_C1_def
proof (intro allI impI)
  fix client_bytes trace
  assume complete: \<open>complete_trace (es_machine_behaviour_open_client config) client_bytes trace\<close>
  then obtain state where execution: \<open>es_machine_execution_open_client config state trace\<close>
    unfolding complete_trace_def es_machine_behaviour_open_client_def by auto
  show \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  proof (rule malformed_input_rejected_I)
    assume malformed: \<open>stream_malformed cfg sel (received_bytes trace)\<close>
    from assms(2)[OF malformed] have covered: \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close> \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
      by simp_all
    have rejected: \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
      using es_c1_trace_of_violated_row[OF execution assms(1) covered] .
    then show \<open>\<exists>status \<in> prescribed_statuses cfg sel (received_bytes trace). first_response_has_status status (sent_bytes trace)\<close>
      using malformed unfolding malformed_input_rejected_def malformed_input_gets_prescribed_status_def by blast
    assume \<open>close_obligation closing_origins cfg sel (received_bytes trace)\<close>
    then show \<open>server_closed_connection trace\<close>
      using rejected malformed unfolding malformed_input_rejected_def malformed_input_closes_connection_def by blast
  qed
qed


section \<open>4. Segmentation: from the whole buffer to every cutting into reads\<close>

text \<open>
  The decoder premise speaks about every cutting of the bytes into reads, since the client controls the segmentation. Netty's decoder gives the same objects for every cutting
  of the bytes when no limit binds and the decoder is resumable (@{text netty_decode_segments_whole_buffer}), but only modulo coalescing of the content objects.
  So the premise is transferred in two steps from the whole-buffer read:

  \<^enum> hypothesis (c), @{text es_limits_hypothesis}: @{text netty_limits_ok} holds for the bytes in the initial decoder state (they are shorter than the maximum initial line
    and the maximum header size), and the decoder is resumable under @{text netty_limits_ok} (the instance @{text "P = netty_limits_ok config"} with the arguments exchanged;
    unproved in @{text Netty_Segmentation_Independence});
  \<^enum> the exception @{text es_no_leading_empty_content}: coalescing drops empty content objects, so from the coalesced list one cannot tell that the decoder did not emit an
    empty content object \<^emph>\<open>before\<close> the head. The decoder emits content only after the head of a message (@{verbatim \<open>HttpObjectDecoder.decode\<close>}, states
    @{verbatim \<open>READ_FIXED_LENGTH_CONTENT\<close>} and following), so this holds, but it is an invariant of the decoder that is not proved here.
\<close>

definition es_limits_hypothesis :: \<open>es_machine_config \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>es_limits_hypothesis config raw =
    (netty_limits_ok (es_mc_decoder_config config) (netty_initial_decoder_state (es_mc_decoder_config config)) raw \<and>
     netty_resumable (es_mc_decoder_variant config) (es_mc_decoder_config config) (\<lambda>rest state. netty_limits_ok (es_mc_decoder_config config) state rest))\<close>

definition es_no_leading_empty_content :: \<open>es_machine_config \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>es_no_leading_empty_content config raw =
    (\<forall>pieces. concat pieces = raw \<longrightarrow> (case snd (es_decoder_reads config pieces) of Netty_http_content_object [] # _ \<Rightarrow> False | _ \<Rightarrow> True))\<close>

lemma es_coalesce_head_is_request:
  assumes \<open>netty_coalesce (first # rest) = Netty_http_request_object request # coalesced\<close> \<open>first \<noteq> Netty_http_content_object []\<close>
  shows \<open>first = Netty_http_request_object request\<close>
  using assms
  by (cases first) (auto simp: netty_coalesce_def netty_coalesce_expand_def netty_coalesce_cons_def split: list.splits netty_http_object.splits if_splits)

theorem es_decoder_fails_first_head_of_whole_buffer:
  assumes \<open>es_limits_hypothesis config raw\<close> \<open>es_no_leading_empty_content config raw\<close> \<open>raw \<noteq> []\<close>
    \<open>snd (es_decoder_reads config [raw]) = request_object # rest\<close> \<open>es_object_answerable_failed_head request_object\<close>
  shows \<open>es_decoder_fails_first_head config raw\<close>
  unfolding es_decoder_fails_first_head_def
proof (intro conjI allI impI)
  show \<open>raw \<noteq> []\<close> by (rule assms(3))
next
  fix pieces
  assume concatenated: \<open>concat pieces = raw\<close>
  from assms(3) concatenated have pieces_nonempty: \<open>pieces \<noteq> []\<close> by auto
  from assms(5) obtain request where request: \<open>request_object = Netty_http_request_object request\<close>
    by (cases request_object) (auto simp: es_object_answerable_failed_head_def es_is_failed_head_def)
  have whole: \<open>netty_decode_whole_buffer (es_mc_decoder_variant config) (es_mc_decoder_config config) raw False = request_object # rest\<close>
    using assms(4) by (simp add: netty_decode_whole_buffer_def netty_decode_segments_def es_decoder_reads_def split: prod.splits) (metis snd_conv)
  have same: \<open>netty_coalesce (netty_decode_segments (es_mc_decoder_variant config) (es_mc_decoder_config config) pieces False) =
      netty_coalesce (netty_decode_whole_buffer (es_mc_decoder_variant config) (es_mc_decoder_config config) raw False)\<close>
    using netty_decode_segments_whole_buffer[OF _ pieces_nonempty concatenated, of \<open>es_mc_decoder_variant config\<close> \<open>es_mc_decoder_config config\<close>] assms(1)
    unfolding es_limits_hypothesis_def by blast
  have segments_objects: \<open>netty_decode_segments (es_mc_decoder_variant config) (es_mc_decoder_config config) pieces False = snd (es_decoder_reads config pieces)\<close>
    by (simp add: netty_decode_segments_def es_decoder_reads_def split: prod.splits)
  have coalesced_whole: \<open>netty_coalesce (request_object # rest) = request_object # netty_coalesce rest\<close>
    using request by (simp add: netty_coalesce_def netty_coalesce_expand_def netty_coalesce_cons_def)
  show \<open>\<exists>obj rest. snd (es_decoder_reads config pieces) = obj # rest \<and> es_object_answerable_failed_head obj\<close>
  proof (cases \<open>snd (es_decoder_reads config pieces)\<close>)
    case Nil
    then show ?thesis using same segments_objects whole coalesced_whole by (simp add: netty_coalesce_def)
  next
    case (Cons first others)
    have \<open>first \<noteq> Netty_http_content_object []\<close>
      using assms(2) concatenated Cons unfolding es_no_leading_empty_content_def by (auto split: list.splits netty_http_object.splits)
    moreover have \<open>netty_coalesce (first # others) = request_object # netty_coalesce rest\<close>
      using same segments_objects whole coalesced_whole Cons by simp
    ultimately have \<open>first = request_object\<close> using es_coalesce_head_is_request request by blast
    then show ?thesis using Cons assms(5) by auto
  qed
qed

section \<open>5. The decoder-level rows: header names with whitespace (R9112-5.1-01, R9112-2.2-09)\<close>

text \<open>
  The decoder-level statement for a requirement row is: if the stream is malformed in that row's sense, the decoder emits a failed head.
  Only the two header-name rows are proved here, and only at the level of the header loop (@{const netty_read_headers_loop}): a header
  line whose name contains SP or HTAB never lets the loop finish with @{const Netty_headers_next}. The bridge from the raw bytes to the lines
  seen by the loop is not proved (see @{text es_c1_row_exceptions}).

  [Netty leniency] Netty's behaviour as a @{type leniency} setting of the requirement table, used by every row theorem as the premise
  @{text \<open>lenient cfg = es_leniency\<close>} (under the default configuration row R9112-2.2-04 would fire while Netty accepts the bare CR in the request line).
\<close>

definition es_leniency :: leniency where
  \<open>es_leniency = \<lparr>bare_LF_terminator = False, skip_leading_CRLF = True, bare_CR_to_SP = True, NUL_to_SP = False,
    ignore_ws_lines_after_start_line = False, lenient_request_line_ws = True, obs_fold_to_SP = True\<rparr>\<close>

subsection \<open>Line level: @{text splitHeader} and the name validator\<close>

text \<open>
  When decoding a request, @{verbatim \<open>splitHeader\<close>} stops the name at the first colon only
  (@{text netty_split_header_name_end}, @{text is_decoding_request} true), so whitespace before the colon stays in the name.
\<close>

lemma es_split_header_name_end_before_colon:
  assumes \<open>58 \<notin> set before\<close> \<open>offset \<le> length before\<close>
  shows \<open>netty_split_header_name_end True (before @ 58 # after) offset (length (before @ 58 # after)) = length before\<close>
proof -
  obtain remaining where remaining: \<open>remaining = length before - offset\<close> by blast
  from assms(2) remaining show ?thesis
  proof (induction remaining arbitrary: offset)
    case 0
    then show ?case by (simp add: netty_split_header_name_end.simps nth_append)
  next
    case (Suc remaining)
    then have in_before: \<open>offset < length before\<close> by simp
    with assms(1) have \<open>before ! offset \<noteq> 58\<close> by (metis nth_mem)
    moreover have \<open>netty_split_header_name_end True (before @ 58 # after) (Suc offset) (length (before @ 58 # after)) = length before\<close>
      using Suc.IH[of \<open>Suc offset\<close>] Suc.prems in_before by (simp only: Suc_leI)
    ultimately show ?case
      using in_before by (simp add: netty_split_header_name_end.simps nth_append)
  qed
qed

lemma es_split_header_request_name:
  assumes \<open>58 \<notin> set before\<close> \<open>netty_split_header True (before @ 58 # after) = Netty_returns (name_part, value_part)\<close>
  shows \<open>name_part = before\<close>
proof -
  have name_end: \<open>netty_split_header_name_end True (before @ 58 # after) 0 (0 + length (before @ 58 # after)) = length before\<close>
    using es_split_header_name_end_before_colon[OF assms(1), of 0 after] by simp
  have not_limit: \<open>(length before = 0 + length (before @ 58 # after)) = False\<close> by simp
  have take_before: \<open>take (length before - 0) (drop 0 (before @ 58 # after)) = before\<close> by simp
  show ?thesis
    apply (rule rev_mp[OF assms(2)])
    apply (unfold netty_split_header_def Let_def netty_split_header_name_def netty_bind_def)
    apply (simp only: name_end not_limit take_before if_False)
    apply (cases \<open>netty_find_non_whitespace (before @ 58 # after) (netty_split_header_colon_end (before @ 58 # after) (length before) (0 + length (before @ 58 # after))) (0 + length (before @ 58 # after))\<close>)
    apply (simp_all only: netty_result.case)
     apply (split if_split)
     apply (simp only: netty_result.inject prod.inject)
     apply blast
    by (simp only: netty_result.distinct simp_thms)
qed

lemma es_default_name_validator_rejects_whitespace:
  assumes \<open>32 \<in> set name \<or> 9 \<in> set name\<close>
  shows \<open>netty_default_name_validator name \<noteq> None\<close>
proof -
  have not_token: \<open>\<not> netty_is_valid_token_char 32\<close> \<open>\<not> netty_is_valid_token_char 9\<close> by eval+
  from assms have \<open>\<exists>x \<in> set name. \<not> netty_is_valid_token_char x\<close> using not_token by auto
  then show ?thesis
    by (auto simp: netty_default_name_validator_def netty_validate_ascii_string_token_def netty_first_index_def)
qed

lemma es_headers_add_rejects_whitespace_name:
  assumes \<open>32 \<in> set name \<or> 9 \<in> set name\<close>
  shows \<open>\<exists>exception. netty_headers_add headers name value = Netty_throws exception\<close>
  using es_default_name_validator_rejects_whitespace[OF assms]
  by (auto simp: netty_headers_add_def netty_headers_add_with_def split: option.splits)

subsection \<open>Loop level: a pending header with a bad name is never accepted\<close>

text \<open>
  [HttpObjectDecoder.java:791-806] adds the pending header before starting the next one, and [HttpObjectDecoder.java:815-822] adds the
  last one after the empty line; a rejected name therefore makes @{const netty_read_headers_loop} throw, unless the input ends first.
\<close>

definition es_pending_name_rejected :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>es_pending_name_rejected st =
    (\<exists>name. netty_ds_name st = Some name \<and> (32 \<in> set name \<or> 9 \<in> set name))\<close>

lemma es_add_pending_header_fails:
  assumes \<open>es_pending_name_rejected st\<close>
  shows \<open>\<exists>st1 exception. netty_add_pending_header st = Netty_st_fails st1 exception\<close>
proof -
  from assms obtain name where name: \<open>netty_ds_name st = Some name\<close> \<open>32 \<in> set name \<or> 9 \<in> set name\<close>
    unfolding es_pending_name_rejected_def by blast
  from es_headers_add_rejects_whitespace_name[OF name(2), of \<open>netty_ds_headers st\<close> \<open>netty_ds_value st\<close>]
  obtain exception where \<open>netty_headers_add (netty_ds_headers st) name (netty_ds_value st) = Netty_throws exception\<close> by blast
  then show ?thesis by (simp add: netty_add_pending_header_def name(1))
qed

lemma es_handle_line_keeps_rejected_name:
  assumes \<open>es_pending_name_rejected st\<close> \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close>
  shows \<open>es_pending_name_rejected st1\<close>
proof -
  have continuation: \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>
  proof (rule ccontr)
    assume \<open>\<not> ?thesis\<close>
    then show False
      using assms es_add_pending_header_fails[OF assms(1)]
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def)
  qed
  then have \<open>st1 = st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) line \<rparr>\<close>
    using assms(2) by (simp add: netty_read_headers_handle_line_def)
  with assms(1) show ?thesis
    by (simp add: es_pending_name_rejected_def)
qed

lemma es_header_parser_step_keeps_name:
  \<open>netty_header_parser_step config st = (st1, outcome) \<Longrightarrow> netty_ds_name st1 = netty_ds_name st\<close>
  by (auto simp: netty_header_parser_step_def Let_def)

lemma es_read_headers_loop_rejected_name_never_next:
  assumes \<open>es_pending_name_rejected st\<close> \<open>netty_read_headers_loop variant config fuel st line = (st1, outcome)\<close>
  shows \<open>outcome \<noteq> Netty_headers_next state\<close>
  using assms
proof (induction fuel arbitrary: st line st1 outcome)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>line = []\<close>)
    case True
    with Suc.prems(2) es_add_pending_header_fails[OF Suc.prems(1)]
    show ?thesis
      by (auto simp: netty_read_headers_finish_def netty_st_bind_def split: netty_st_result.splits)
  next
    case False
    show ?thesis
    proof (cases \<open>netty_read_headers_handle_line st line\<close>)
      case (Netty_st_fails st2 exception)
      with False Suc.prems(2) show ?thesis by auto
    next
      case (Netty_st_ok st2)
      have rejected2: \<open>es_pending_name_rejected (fst (netty_header_parser_step config st2))\<close>
        using es_handle_line_keeps_rejected_name[OF Suc.prems(1) Netty_st_ok]
          es_header_parser_step_keeps_name[of config st2 \<open>fst (netty_header_parser_step config st2)\<close> \<open>snd (netty_header_parser_step config st2)\<close>]
        by (simp add: es_pending_name_rejected_def)
      show ?thesis
        using Suc.prems(2) False Netty_st_ok
      proof (cases \<open>netty_header_parser_step config st2\<close>)
        case (Pair st3 parse_outcome)
        with rejected2 show ?thesis
          using Suc.prems(2) False Netty_st_ok Suc.IH
          by (cases parse_outcome) auto
      qed
    qed
  qed
qed

text \<open>
  Row R9112-5.1-01 (whitespace between the field name and the colon): a line @{text \<open>before @ 58 # after\<close>} whose name part ends in SP or HTAB
  and does not contain a colon gives a rejected pending name or a throwing @{text splitHeader}. Row R9112-2.2-09 (whitespace between the
  start-line and the first field) is the case that the first header line starts with SP or HTAB: no header is pending, so the line is not a
  continuation, and the name part (which starts with the whitespace) is rejected in the same way.
\<close>

lemma es_header_line_with_whitespace_name_rejected:
  assumes \<open>58 \<notin> set before\<close> \<open>32 \<in> set before \<or> 9 \<in> set before\<close>
    \<open>netty_read_headers_handle_line st (before @ 58 # after) = Netty_st_ok st1\<close>
    \<open>netty_ds_name st = None \<or> \<not> netty_is_continuation_line True (hd (before @ 58 # after))\<close>
  shows \<open>es_pending_name_rejected st1\<close>
proof -
  have not_continuation: \<open>\<not> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd (before @ 58 # after))\<close>
    using assms(4) by (auto simp: netty_is_continuation_line_def)
  have name_is_before: \<open>netty_split_header netty_is_decoding_request (before @ 58 # after) = Netty_returns (name_part, value_part) \<Longrightarrow> name_part = before\<close>
    for name_part value_part
    using es_split_header_request_name[OF assms(1)] by (simp add: netty_is_decoding_request_def)
  from assms(3) not_continuation show ?thesis
    unfolding netty_read_headers_handle_line_def netty_st_bind_def es_pending_name_rejected_def
    using assms(2) name_is_before
    by (auto split: netty_st_result.splits netty_result.splits prod.splits)
qed

subsection \<open>The exception list\<close>

text \<open>
  Each requirement row of the table that the C1 theorem needs, with the status of its decoder-level lemma
  ("stream malformed in this row's sense @{text \<Longrightarrow>} the decoder emits a failed head").
\<close>

datatype es_row_status = Es_row_proved_at_loop_level | Es_row_excepted

definition es_c1_row_exceptions :: \<open>(string \<times> es_row_status \<times> string) list\<close> where
  \<open>es_c1_row_exceptions =
    [(''R9112-5.1-01'', Es_row_proved_at_loop_level,
      ''es_header_line_with_whitespace_name_rejected, es_read_headers_loop_rejected_name_never_next; the bytes-to-lines bridge is not proved''),
     (''R9112-2.2-09'', Es_row_proved_at_loop_level,
      ''first-line case of es_header_line_with_whitespace_name_rejected; the bytes-to-lines bridge is not proved''),
     (''R9112-2.2-04'', Es_row_excepted, ''the row fires under default leniency but Netty has bare_CR_to_SP in the request line; needs the stricter reading of the row for header lines and a loop-level lemma''),
     (''R9112-5.2-02'', Es_row_excepted, ''obs_fold_to_SP: Netty replaces the fold, so the row only fires without that leniency; not attempted''),
     (''R9110-5.5-04'', Es_row_excepted, ''value validator (netty_default_value_validator) lemma not attempted''),
     (''body-phase rows, e.g. AF-02 invalid chunk'', Es_row_excepted,
      ''out of scope: K-EARLY lets the REST layer answer before the body is parsed, so no 4xx is guaranteed first''),
     (''rows needing AF-03, AF-04, AF-06 ...'', Es_row_excepted, ''not attempted in this cut'')]\<close>

text \<open>
  Unproved hypotheses that the layered statement @{text es_c1_of_covered_streams} still relies on (through its cover premise):
  the bytes-to-lines bridge from @{const head_lines} to the lines the loop sees, @{text es_limits_hypothesis} (its @{const netty_resumable}
  conjunct), @{text es_no_leading_empty_content}, and that the version text of a failed head is HTTP/1.0 or HTTP/1.1
  (@{text es_object_answerable_failed_head}).
\<close>

section \<open>6. Examples\<close>

text \<open>
  AF-01 (a header-phase failure of an HTTP/1.1 request answered by 400 without closing) and AF-02 (an invalid chunk) are demonstrated for both variants by
  @{text es_machine_as_shipped} and @{text es_machine_assumed_fixes} in theory @{text Elasticsearch_Http_Connection_Machine}. Here is the
  C1-specific example: the missing FIN event makes the full behaviour too weak.
\<close>

definition es_c1_ex_ws_before_colon :: string where
  \<open>es_c1_ex_ws_before_colon = ''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host : a'' @ netty_ex_crlf @ netty_ex_crlf\<close>

text \<open>
  Row R9112-5.1-01 on the machine: whitespace before the colon is answered by 400; as shipped (AF-01) the connection stays open, with the
  assumed fixes it is closed.
\<close>

lemma \<open>es_machine_ex_trace es_machine_as_shipped [Es_machine_client_bytes es_c1_ex_ws_before_colon]
    = Some [Client_bytes_received es_c1_ex_ws_before_colon,
      Server_bytes_sent (es_machine_ex_response_line 400 ''Bad Request'' @ crlf_octets)]\<close>
  by eval

lemma \<open>map_option (filter (\<lambda>event. event = Connection_closed_by_server))
    (es_machine_ex_trace es_machine_assumed_fixes [Es_machine_client_bytes es_c1_ex_ws_before_colon]) = Some [Connection_closed_by_server]\<close>
  by eval

text \<open>
  The finding about the FIN: the machine emits @{const Connection_closed_by_server} when the client's input closes, and the trace model has no FIN
  event. The trace below is then a complete trace without any response, so the full behaviour is too weak for C1 and the theorem uses
  @{text es_machine_behaviour_open_client}.
\<close>

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes
    [Es_machine_client_bytes ''GET / HTTP/1.1'', Es_machine_client_input_closed]
    = Some [Client_bytes_received ''GET / HTTP/1.1'', Connection_closed_by_server]\<close>
  by eval

end
