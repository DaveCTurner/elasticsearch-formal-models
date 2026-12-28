theory Elasticsearch_Http_Body_Phase_Rejection
  imports Elasticsearch_Http_Trailer_Agreement
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>DECISION (confirmed by the user).\<close> A defect in the body of a request (invalid chunk size, chunk extension, chunk terminator or trailer) is noticed
  after the request has been handed to the REST layer, which may already have answered it (contract K-EARLY, @{verbatim \<open>conformance/CONTRACTS.md\<close>}). The strong C1
  (@{const malformed_input_rejected}: \<^emph>\<open>the first response\<close> has the prescribed 4xx status) cannot then hold. The candidate T2 of CONTRACTS.md is adopted, because streaming APIs (streaming bulk) must answer before the body ends,
  and stated as a distinct, weaker property, @{text es_body_defect_closed}:

  \<^item> the connection is closed by the server (the close obligation of C1 is kept in full), and
  \<^item> a 4xx is guaranteed only when no response had been sent for the request (@{text es_pipelining_reject_failed_content_assumed_fix_af_02}: the 400 is the response of
    the request; otherwise only the close remains).

  The strong C1 for defects in the head is unchanged (@{text Conformance_C1}).

  \<^bold>\<open>What this theory proves (pipeline level, assumed fixes AF-01, AF-02, AF-11).\<close>
  \<^enum> Section 1, the pipelining handler: a failed content of a streamed request is turned into @{const Es_reject_inflight_request}
    (@{text es_pipelining_failed_content_rejects_request}) or, when the request's response has been written, into the close (@{text es_pipelining_failed_content_closes_after_response}).
  \<^enum> Section 2, the transport: the rejection becomes the response of the request, status 400, @{verbatim \<open>Connection: close\<close>} and close after write
    (@{text es_reject_inflight_request_sends_400_close}).
  \<^enum> Section 3, the write: that response, when it is next in order, is written and the channel closed (@{text es_pipelining_write_close_response}); the whole chain for
    the pipelining handler is @{text es_pipelining_receive_failed_content_writes_400_and_closes}.
  \<^enum> Section 4, the trace predicate @{text es_body_defect_closed} and its relation to the strong C1 conclusion (@{text es_strong_c1_conclusion_implies_body_defect_closed}).
  \<^enum> Section 5, examples by evaluation: as shipped the invalid chunk is forwarded and nothing is answered or closed; with the fixes the 400 is written and the channel closed
    if no response was sent, and only the close if the response was already written.

  \<^bold>\<open>What is not proved.\<close> The decoder-to-trace lift for all segmentations of a body defect. It needs (a) that every valid head is accepted (completeness of head
  acceptance), so that the decoder reaches the chunk phase, (b) a body-phase doom invariant like @{text Head_Doom} for the chunk-size state, (c) an execution-phases argument for
  the machine like @{text es_machine_execution_phases}, and (d) the spec side: a body with a defective chunk is @{const stream_malformed} (through
  @{text Chunked_Prefix_Freeness}). Also open: the liveness of the close when the 400 is queued behind earlier pipelined responses (K-LIVENESS): the chain here assumes that
  the 400 is next in order; if not, it is held (@{const es_pipelining_enqueue_response}) until the earlier responses are written, or the channel is closed if the queue is full.
  The decoder side for the chunk-size line is @{text es_chunk_size_line_iff}, @{text es_chunk_size_line_with_extensions_iff} and @{text es_read_trailing_headers_throws_on_line_outside_grammar}.
\<close>

section \<open>1. The pipelining handler: a failed content of a streamed request\<close>

text \<open>
  @{verbatim \<open>Netty4HttpPipeliningHandler.channelRead\<close>} (AF-02): the content is a failure when its @{verbatim \<open>decoderResult\<close>} is. The state of the handler holds the request
  whose body is being streamed, with its sequence number.
\<close>

lemma es_pipelining_failed_content_rejects_request:
  assumes \<open>es_pp_current_request_stream state = Some (sequence, request)\<close> \<open>es_decoder_failure_cause (es_content_decoder_result content) = Some cause\<close>
    \<open>es_pp_write_sequence state \<le> sequence\<close> \<open>es_fix_failed_chunk_rejected variant\<close>
  shows \<open>snd (es_pipelining_read_content variant state content) = [Es_reject_inflight_request sequence request cause]\<close>
  using assms by (simp add: es_pipelining_read_content_def es_pipelining_reject_failed_content_assumed_fix_af_02_def)

lemma es_pipelining_failed_content_closes_after_response:
  assumes \<open>es_pp_current_request_stream state = Some (sequence, request)\<close> \<open>es_decoder_failure_cause (es_content_decoder_result content) = Some cause\<close>
    \<open>sequence < es_pp_write_sequence state\<close> \<open>es_fix_failed_chunk_rejected variant\<close>
  shows \<open>snd (es_pipelining_read_content variant state content) = [Es_output Es_channel_closed]\<close>
  using assms by (simp add: es_pipelining_read_content_def es_pipelining_reject_failed_content_assumed_fix_af_02_def)

lemma es_pipelining_failed_content_forwarded_as_shipped:
  assumes \<open>es_pp_current_request_stream state = Some (sequence, request)\<close> \<open>\<not> es_fix_failed_chunk_rejected variant\<close>
  shows \<open>snd (es_pipelining_read_content variant state content) = [Es_output (Es_request_content_to_rest sequence content)]\<close>
  using assms by (auto simp: es_pipelining_read_content_def split: option.splits)

section \<open>2. The transport: the rejection is a 400 with close\<close>

text \<open>
  @{text es_reject_inflight_request_assumed_fix_af_02} answers the request as a bad request: the REST controller's @{verbatim \<open>dispatchBadRequest\<close>} (400, JSON body)
  through the channel's @{verbatim \<open>sendResponse\<close>}, which closes after the response because a failed request closes (AF-01) and adds @{verbatim \<open>Connection: close\<close>} (AF-11).
\<close>

definition es_bad_request_close_netty4_response :: \<open>nat \<Rightarrow> netty_http_request \<Rightarrow> es_netty4_http_response\<close> where
  \<open>es_bad_request_close_netty4_response sequence request =
    \<lparr> es_n4_sequence = sequence,
      es_n4_response = \<lparr> es_resp_status = 400, es_resp_version = netty_rl_version (netty_req_line request),
                         es_resp_connection_close_header = True, es_resp_body = Es_body_error_json \<rparr>,
      es_n4_close_after_write = True \<rparr>\<close>

lemma es_reject_inflight_request_sends_400_close:
  shows \<open>snd (es_reject_inflight_request_assumed_fix_af_02 es_variant_assumed_fixes settings transport sequence request cause)
    = [Es_send_response (es_bad_request_close_netty4_response sequence request)]\<close>
  by (simp add: es_reject_inflight_request_assumed_fix_af_02_def es_handle_incoming_request_def es_dispatch_request_def
      es_rest_controller_dispatch_bad_request_def es_default_rest_channel_send_response_def es_default_rest_channel_closes_after_response_def
      es_default_rest_channel_connection_close_header_def es_variant_assumed_fixes_def es_bad_request_close_netty4_response_def)

section \<open>3. The write: the 400 is written and the channel closed\<close>

lemma es_pipelining_write_close_response:
  assumes \<open>es_n4_sequence response = es_pp_write_sequence state\<close> \<open>es_n4_close_after_write response\<close>
  shows \<open>hd (snd (es_pipelining_write settings state response)) = Es_response_written (es_n4_response response)\<close>
    \<open>Es_channel_closed \<in> set (snd (es_pipelining_write settings state response))\<close>
  using assms by (simp_all add: es_pipelining_write_def Let_def split: prod.splits)

lemma es_pipelining_write_close_response_when_nothing_is_held:
  assumes \<open>es_n4_sequence response = es_pp_write_sequence state\<close> \<open>es_n4_close_after_write response\<close> \<open>es_pp_holding_queue state = []\<close>
  shows \<open>snd (es_pipelining_write settings state response) = [Es_response_written (es_n4_response response), Es_channel_closed]\<close>
  using assms by (simp add: es_pipelining_write_def es_pipelining_do_write_queued_def es_pipelining_do_write_full_response_def)

text \<open>
  The chain for a failed content that reaches the pipelining handler when the request's response has not been written and nothing is held: the 400 is written, then the
  channel is closed. (If the response of the request was written, @{text es_pipelining_failed_content_closes_after_response} gives the close alone.)
\<close>

lemma es_assumed_fixes_reject_failed_chunk: \<open>es_fix_failed_chunk_rejected es_variant_assumed_fixes\<close>
  by (simp add: es_variant_assumed_fixes_def)

lemma es_pipelining_channel_read_failed_content:
  assumes \<open>es_pp_current_request_stream state = Some (sequence, request)\<close> \<open>es_decoder_failure_cause (es_content_decoder_result content) = Some cause\<close>
    \<open>es_pp_write_sequence state \<le> sequence\<close> \<open>\<not> es_pp_close_decided state\<close> \<open>\<And>request. content \<noteq> Netty_http_request_object request\<close>
  shows \<open>es_pipelining_channel_read es_variant_assumed_fixes state (Es_decoded_object content)
    = (es_pipelining_finish_read (state\<lparr> es_pp_holding_queue := filter (\<lambda>held. es_n4_sequence held \<noteq> sequence) (es_pp_holding_queue state) \<rparr>) content,
       [Es_reject_inflight_request sequence request cause])\<close>
proof (cases content)
  case (Netty_http_request_object request)
  with assms(5) show ?thesis by blast
next
  case (Netty_http_content_object c)
  with assms show ?thesis
    by (simp add: es_pipelining_channel_read_def es_pipelining_read_content_def es_assumed_fixes_reject_failed_chunk
        es_pipelining_reject_failed_content_assumed_fix_af_02_def)
next
  case (Netty_last_http_content_object c t r)
  with assms show ?thesis
    by (simp add: es_pipelining_channel_read_def es_pipelining_read_content_def es_assumed_fixes_reject_failed_chunk
        es_pipelining_reject_failed_content_assumed_fix_af_02_def)
qed

lemma es_run_transport_effect_send_response:
  \<open>es_run_transport_effect settings state (Es_send_response response) = es_apply_send_response settings state response\<close>
  by (simp add: es_run_transport_effect_def)

lemma es_apply_send_response_outputs:
  \<open>snd (es_apply_send_response settings state response) = snd (es_pipelining_write settings (es_ps_pipelining state) response)\<close>
  by (simp add: es_apply_send_response_def Let_def split: prod.splits)

lemma es_pipelining_receive_failed_content_writes_400_and_closes:
  assumes \<open>es_pp_current_request_stream (es_ps_pipelining state) = Some (sequence, request)\<close>
    \<open>es_decoder_failure_cause (es_content_decoder_result content) = Some cause\<close>
    \<open>sequence = es_pp_write_sequence (es_ps_pipelining state)\<close> \<open>es_pp_holding_queue (es_ps_pipelining state) = []\<close>
    \<open>\<not> es_pp_close_decided (es_ps_pipelining state)\<close> \<open>\<And>request. content \<noteq> Netty_http_request_object request\<close>
  shows \<open>snd (es_pipelining_receive es_variant_assumed_fixes settings state (Es_decoded_object content))
    = [Es_response_written (es_n4_response (es_bad_request_close_netty4_response sequence request)), Es_channel_closed]\<close>
proof -
  note read = es_pipelining_channel_read_failed_content[OF assms(1,2) order_eq_refl[OF assms(3)[symmetric]] assms(5,6)]
  show ?thesis
    using assms(3,4)
    by (cases \<open>es_content_is_last content\<close>)
      (simp_all add: es_pipelining_receive_def read es_run_pipelining_effect_def es_reject_inflight_request_sends_400_close
        es_run_transport_effect_send_response es_apply_send_response_outputs es_pipelining_finish_read_def
        es_pipelining_write_close_response_when_nothing_is_held es_bad_request_close_netty4_response_def split_def)
qed

section \<open>4. The weaker trace property under T2\<close>

text \<open>
  \<^bold>\<open>T2.\<close> In Connection_Trace terms: the server closed the connection and sent a response before closing. The first response having a 4xx status is
  deliberately not required, because the REST layer may have sent a final response before the body defect was found. What the machine adds beyond the trace property is
  stated in Section 3: if no response was sent, the response is the 400.
\<close>

definition es_body_defect_closed :: \<open>connection_trace \<Rightarrow> bool\<close> where
  \<open>es_body_defect_closed trace = (server_closed_connection trace \<and> sent_bytes trace \<noteq> [])\<close>

lemma es_strong_c1_conclusion_implies_body_defect_closed:
  assumes \<open>\<exists>status. first_response_has_status status (sent_bytes trace)\<close> \<open>server_closed_connection trace\<close>
  shows \<open>es_body_defect_closed trace\<close>
  using assms unfolding es_body_defect_closed_def by (auto dest: first_response_has_status_nonempty)

section \<open>5. Examples\<close>

text \<open>
  An invalid chunk terminator after the head of a chunked request (@{const es_ex_invalid_chunk}). As shipped (the examples of the handlers theory) the failed chunk is passed to
  the REST layer and nothing is written or closed. With the fixes, when the REST layer has not answered, the client sees the 400 with @{verbatim \<open>Connection: close\<close>} and the close;
  when it has answered (200) before the body defect, the client sees that response and the close. This is T2: the 4xx only when no response had been sent.
\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped es_ex_invalid_chunk [])) = []\<close>
  by eval

lemma \<open>es_ex_client_view (snd (es_ex_fixed es_ex_invalid_chunk []))
    = [Es_response_written (es_ex_response 400 netty_http_1_1 True Es_body_error_json), Es_channel_closed]\<close>
  by eval

lemma \<open>es_ex_client_view
      (snd (es_pipeline_run es_variant_assumed_fixes es_default_settings es_pipeline_initial_state
         (take 2 (es_ex_decoder_objects netty_variant_assumed_fixes es_ex_invalid_chunk) @ [Es_rest_response_ready 0 es_ex_rest_ok]
          @ drop 2 (es_ex_decoder_objects netty_variant_assumed_fixes es_ex_invalid_chunk))))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 False Es_body_rest_content), Es_channel_closed]\<close>
  by eval

end
