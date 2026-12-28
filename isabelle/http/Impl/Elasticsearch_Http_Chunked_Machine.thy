theory Elasticsearch_Http_Chunked_Machine
  imports Elasticsearch_Http_Chunked_Acceptance
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>The chunked body in the machine.\<close> @{text Elasticsearch_Http_Chunked_Acceptance} shows what the decoder does with a chunked body. This theory lifts that to the machine:
  the decoder's objects enter the pipeline, in which @{text Netty4EmptyChunkHandler} holds the request of a chunked body until the first content arrives.

  \<^enum> Section 1, the held request: after a successful chunked request the pipeline holds it in the empty chunk handler (@{text es_held_pipeline}, @{text es_pipeline_step_holds_chunked_request}).
  \<^enum> Section 2, the first content: it releases the request, which goes to the REST layer, and the content follows it (@{text es_pipeline_step_releases_chunked_request}). The request is
    streaming afterwards unless the content was the last.
  \<^enum> Section 3, one read and all segmentations: the machine invariant @{text es_chunked_inv} (the decoder at a position of the body, the pipeline held or streaming, the declared
    payload within the limit of the content size handler), a read (@{text es_machine_step_chunked_read}) and every segmentation (@{text es_machine_run_chunked_body}).
  \<^enum> Section 4, C2 and C3 for the chunked body in the machine (@{text es_c2_chunked_body_machine}, @{text es_c3_chunked_body_prefix_machine}).

  \<^bold>\<open>Limits.\<close> The request is the first of the connection (the pipeline is in its initial state before the head), the trailer section is empty, nothing follows the body in the same read,
  and the budget is on the payload of the chunks (the size lines and the trailer are not counted by the content size handler either).
\<close>

section \<open>1. The request is held\<close>

text \<open>
  The pipeline after the first request, if the request is chunked: the content size handler has accepted it (count zero), the empty chunk handler holds it, the pipelining handler has
  not seen it. Nothing has been written.
\<close>

definition es_held_pipeline :: \<open>netty_http_request \<Rightarrow> es_pipeline_state\<close> where
  \<open>es_held_pipeline request = es_pipeline_initial_state\<lparr> es_ps_empty_chunk := \<lparr> es_ec_current_request = Some request \<rparr> \<rparr>\<close>

lemma es_pipeline_step_holds_chunked_request:
  assumes \<open>netty_req_result request = Netty_decoder_success\<close> \<open>es_transport_lets_request_through variant settings request\<close>
    \<open>netty_is_transfer_encoding_chunked (netty_req_headers request)\<close>
  shows \<open>es_pipeline_step variant settings es_pipeline_initial_state (Es_decoder_emitted (Netty_http_request_object request)) = (es_held_pipeline request, [])\<close>
proof -
  from assms(2) obtain content_length where
    expect: \<open>es_content_size_expect_value variant request = None\<close>
    and length: \<open>es_http_util_get_content_length request (- 1) = Netty_returns content_length\<close> \<open>content_length \<le> es_max_content_length settings\<close>
    unfolding es_transport_lets_request_through_def by blast
  have within_limit: \<open>\<not> es_max_content_length settings < content_length\<close> using length(2) by simp
  show ?thesis
    using assms(1,3) expect length(1) within_limit
    by (simp add: Let_def es_pipeline_step_def es_pipeline_initial_state_def es_content_size_receive_def es_content_size_channel_read_def
        es_content_size_handle_request_def es_content_size_accept_request_def es_content_size_initial_state_def
        es_run_content_size_effects_def es_empty_chunk_receive_def es_empty_chunk_channel_read_def es_held_pipeline_def
        es_run_empty_chunk_effects_def es_outputs_until_close_def)
qed

section \<open>2. The first content releases the request\<close>

text \<open>
  The request that the empty chunk handler passes on with the first content: the request itself, except that the transfer coding @{verbatim \<open>chunked\<close>} is removed if the content is an
  empty last chunk (the body is empty). The transport has to be able to build a REST request from it (@{const es_rest_request_parse_fails}, an environment predicate).
\<close>

definition es_released_request :: \<open>netty_http_request \<Rightarrow> netty_http_object \<Rightarrow> netty_http_request\<close> where
  \<open>es_released_request request obj =
    (if es_content_is_last obj \<and> es_content_readable_bytes obj = 0 then es_http_util_set_transfer_encoding_not_chunked request else request)\<close>

lemma es_set_transfer_encoding_not_chunked_keeps_result:
  \<open>netty_req_result (es_http_util_set_transfer_encoding_not_chunked request) = netty_req_result request\<close>
  \<open>netty_req_full (es_http_util_set_transfer_encoding_not_chunked request) = netty_req_full request\<close>
  by (simp_all add: es_http_util_set_transfer_encoding_not_chunked_def Let_def)

text \<open>
  The first successful content, from the held state: it passes the content size handler (within the limit), the empty chunk handler fires the request and then the content, the pipelining
  handler numbers the request and hands it to the transport (which dispatches it to the REST layer, invisible on the connection) and then passes the content to the request's stream.
  Nothing is written and the channel stays open; the request is streaming unless the content ended it.
\<close>

lemma es_pipeline_step_releases_chunked_request:
  assumes \<open>netty_req_result request = Netty_decoder_success\<close> \<open>\<not> netty_req_full request\<close> \<open>es_successful_content obj\<close> \<open>int (es_content_readable_bytes obj) \<le> es_max_content_length settings\<close>
    \<open>\<not> es_rest_request_parse_fails settings (es_released_request request obj)\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_step variant settings (es_held_pipeline request) (Es_decoder_emitted obj) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_ps_channel_open p1 \<and>
    (\<not> es_content_is_last obj \<longrightarrow> es_body_streaming p1 \<and> es_cs_current_content_length (es_ps_content_size p1) = int (es_content_readable_bytes obj))\<close>
proof -
  from assms(3) consider (plain) bytes where \<open>obj = Netty_http_content_object bytes\<close> | (last) bytes where \<open>obj = Netty_last_http_content_object bytes [] Netty_decoder_success\<close>
    by (auto simp add: es_successful_content_def es_plain_content_def)
  then show ?thesis
  proof cases
    case plain
    show ?thesis
      using assms(1,2,4,5) plain
      by (simp add: Let_def es_pipeline_step_def es_held_pipeline_def es_pipeline_initial_state_def es_content_size_receive_def es_content_size_channel_read_def
          es_content_size_handle_content_def es_run_content_size_effects_def es_empty_chunk_receive_def es_empty_chunk_channel_read_def
          es_run_empty_chunk_effects_def es_pipelining_receive_def es_pipelining_channel_read_def es_pipelining_read_request_def
          es_pipelining_read_content_def es_pipelining_finish_read_def es_pipelining_initial_state_def es_content_size_initial_state_def
          es_released_request_def es_set_transfer_encoding_not_chunked_keeps_result es_content_is_last_def es_content_readable_bytes_def es_run_pipelining_effects_def es_run_pipelining_effect_def
          es_incoming_request_def es_handle_incoming_request_def es_dispatch_request_def es_transport_initial_state_def es_run_transport_effects_def
          es_run_transport_effect_def es_outputs_until_close_def es_output_to_trace_def es_outputs_to_trace_def es_body_streaming_def
          es_decoder_failure_cause_def es_content_decoder_result_def es_empty_chunk_initial_state_def)
  next
    case last
    have release: \<open>es_released_request request obj = (if bytes = [] then es_http_util_set_transfer_encoding_not_chunked request else request)\<close>
      by (simp add: last es_released_request_def es_content_is_last_def es_content_readable_bytes_def)
    show ?thesis
    proof (cases \<open>bytes = []\<close>)
      case True
      then have parse: \<open>\<not> es_rest_request_parse_fails settings (es_http_util_set_transfer_encoding_not_chunked request)\<close> using assms(5) release by simp
      show ?thesis
        using assms(1,2,4) last True parse
        by (simp add: Let_def es_pipeline_step_def es_held_pipeline_def es_pipeline_initial_state_def es_content_size_receive_def es_content_size_channel_read_def
          es_content_size_handle_content_def es_run_content_size_effects_def es_empty_chunk_receive_def es_empty_chunk_channel_read_def
          es_run_empty_chunk_effects_def es_pipelining_receive_def es_pipelining_channel_read_def es_pipelining_read_request_def
          es_pipelining_read_content_def es_pipelining_finish_read_def es_pipelining_initial_state_def es_content_size_initial_state_def
          es_released_request_def es_set_transfer_encoding_not_chunked_keeps_result es_content_is_last_def es_content_readable_bytes_def es_run_pipelining_effects_def es_run_pipelining_effect_def
          es_incoming_request_def es_handle_incoming_request_def es_dispatch_request_def es_transport_initial_state_def es_run_transport_effects_def
          es_run_transport_effect_def es_outputs_until_close_def es_output_to_trace_def es_outputs_to_trace_def es_body_streaming_def
          es_decoder_failure_cause_def es_content_decoder_result_def es_empty_chunk_initial_state_def)
    next
      case False
      then have parse: \<open>\<not> es_rest_request_parse_fails settings request\<close> using assms(5) release by simp
      show ?thesis
        using assms(1,2,4) last False parse
        by (simp add: Let_def es_pipeline_step_def es_held_pipeline_def es_pipeline_initial_state_def es_content_size_receive_def es_content_size_channel_read_def
          es_content_size_handle_content_def es_run_content_size_effects_def es_empty_chunk_receive_def es_empty_chunk_channel_read_def
          es_run_empty_chunk_effects_def es_pipelining_receive_def es_pipelining_channel_read_def es_pipelining_read_request_def
          es_pipelining_read_content_def es_pipelining_finish_read_def es_pipelining_initial_state_def es_content_size_initial_state_def
          es_released_request_def es_set_transfer_encoding_not_chunked_keeps_result es_content_is_last_def es_content_readable_bytes_def es_run_pipelining_effects_def es_run_pipelining_effect_def
          es_incoming_request_def es_handle_incoming_request_def es_dispatch_request_def es_transport_initial_state_def es_run_transport_effects_def
          es_run_transport_effect_def es_outputs_until_close_def es_output_to_trace_def es_outputs_to_trace_def es_body_streaming_def
          es_decoder_failure_cause_def es_content_decoder_result_def es_empty_chunk_initial_state_def)
    qed
  qed
qed

text \<open>
  The request and what the transport can do with it: the request is successful and not complete (its body follows), and the transport can build a REST request from it, also after the
  empty chunk handler has removed the chunked coding.
\<close>

definition es_chunk_held :: \<open>es_pipeline_settings \<Rightarrow> netty_http_request \<Rightarrow> es_pipeline_state \<Rightarrow> bool\<close> where
  \<open>es_chunk_held settings request p =
    (p = es_held_pipeline request \<and> netty_req_result request = Netty_decoder_success \<and> \<not> netty_req_full request \<and>
     \<not> es_rest_request_parse_fails settings request \<and> \<not> es_rest_request_parse_fails settings (es_http_util_set_transfer_encoding_not_chunked request))\<close>

lemma es_held_releases:
  assumes \<open>es_chunk_held settings request p\<close> \<open>es_successful_content obj\<close> \<open>int (es_content_readable_bytes obj) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_step variant settings p (Es_decoder_emitted obj) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_ps_channel_open p1 \<and>
    (\<not> es_content_is_last obj \<longrightarrow> es_body_streaming p1 \<and> es_cs_current_content_length (es_ps_content_size p1) = int (es_content_readable_bytes obj))\<close>
proof -
  note held = assms(1)[unfolded es_chunk_held_def]
  have \<open>\<not> es_rest_request_parse_fails settings (es_released_request request obj)\<close> using held by (simp add: es_released_request_def)
  from es_pipeline_step_releases_chunked_request[OF _ _ assms(2,3) this, of variant] held
  show ?thesis by blast
qed

lemma es_pipeline_run_cons:
  \<open>es_pipeline_run variant settings p (event # events) =
    (case es_pipeline_step variant settings p event of (p1, outs1) \<Rightarrow> case es_pipeline_run variant settings p1 events of (p2, outs2) \<Rightarrow> (p2, outs1 @ outs2))\<close>
  by (simp add: Let_def split: prod.splits)

text \<open>
  Plain contents from the held state: the first releases the request, the rest are streamed. The request is streaming afterwards and the count is the bytes so far.
\<close>

lemma es_pipeline_run_held_plain:
  assumes \<open>es_chunk_held settings request p\<close> \<open>\<forall>item \<in> set objs. es_plain_content item\<close> \<open>objs \<noteq> []\<close>
    \<open>int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_run variant settings p (map Es_decoder_emitted objs) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_body_streaming p1 \<and>
    es_cs_current_content_length (es_ps_content_size p1) = int (sum_list (map es_content_readable_bytes objs))\<close>
proof -
  obtain o1 os where objs: \<open>objs = o1 # os\<close> using assms(3) by (cases objs) simp_all
  have plain1: \<open>es_plain_content o1\<close> and plain_os: \<open>\<forall>item \<in> set os. es_plain_content item\<close> using assms(2) objs by simp_all
  have succ1: \<open>es_successful_content o1\<close> using plain1 by (simp add: es_successful_content_def)
  have not_last: \<open>\<not> es_content_is_last o1\<close> using plain1 by (auto simp add: es_plain_content_def es_content_is_last_def)
  have budget: \<open>int (es_content_readable_bytes o1) + int (sum_list (map es_content_readable_bytes os)) \<le> es_max_content_length settings\<close> using assms(4) objs by simp
  have first_budget: \<open>int (es_content_readable_bytes o1) \<le> es_max_content_length settings\<close> using budget by simp
  from es_held_releases[OF assms(1) succ1 first_budget, of variant] not_last
  obtain p2 outs1 where step: \<open>es_pipeline_step variant settings p (Es_decoder_emitted o1) = (p2, outs1)\<close> \<open>es_outputs_to_trace outs1 = []\<close>
    \<open>es_body_streaming p2\<close> \<open>es_cs_current_content_length (es_ps_content_size p2) = int (es_content_readable_bytes o1)\<close> by blast
  have budget2: \<open>es_cs_current_content_length (es_ps_content_size p2) + int (sum_list (map es_content_readable_bytes os)) \<le> es_max_content_length settings\<close>
    using step(4) budget by simp
  from es_pipeline_run_plain_contents[OF step(3) plain_os budget2, of variant]
  obtain p3 outs2 where run: \<open>es_pipeline_run variant settings p2 (map Es_decoder_emitted os) = (p3, outs2)\<close> \<open>es_outputs_to_trace outs2 = []\<close> \<open>es_body_streaming p3\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p3) = es_cs_current_content_length (es_ps_content_size p2) + int (sum_list (map es_content_readable_bytes os))\<close> by blast
  show ?thesis using objs step run by (auto simp add: es_pipeline_run_cons es_outputs_to_trace_def)
qed

text \<open>
  The finished body from the held state: plain contents and then a successful last content. Nothing is written and the channel is open. (If the last content is the only one, it releases
  the request itself, with the chunked coding removed.)
\<close>

lemma es_pipeline_run_held_finished:
  assumes \<open>es_chunk_held settings request p\<close> \<open>es_fixed_finished_outputs objs\<close> \<open>int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_run variant settings p (map Es_decoder_emitted objs) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_ps_channel_open p1\<close>
proof -
  obtain init lst where split: \<open>objs = init @ [lst]\<close> and plain_init: \<open>\<forall>item \<in> set init. es_plain_content item\<close> and succ_lst: \<open>es_successful_content lst\<close>
  proof -
    have \<open>objs = butlast objs @ [last objs]\<close> using assms(2) by (simp add: es_fixed_finished_outputs_def)
    moreover have \<open>\<forall>item \<in> set (butlast objs). es_plain_content item\<close> \<open>es_successful_content (last objs)\<close>
      using assms(2) by (auto simp add: es_fixed_finished_outputs_def es_successful_content_def)
    ultimately show ?thesis using that by blast
  qed
  have total: \<open>sum_list (map es_content_readable_bytes objs) = sum_list (map es_content_readable_bytes init) + es_content_readable_bytes lst\<close> using split by simp
  show ?thesis
  proof (cases init)
    case Nil
    have budget: \<open>int (es_content_readable_bytes lst) \<le> es_max_content_length settings\<close> using assms(3) total Nil by simp
    from es_held_releases[OF assms(1) succ_lst budget, of variant]
    obtain p1 outs where \<open>es_pipeline_step variant settings p (Es_decoder_emitted lst) = (p1, outs)\<close> \<open>es_outputs_to_trace outs = []\<close> \<open>es_ps_channel_open p1\<close> by blast
    then show ?thesis using split Nil by (auto simp add: es_pipeline_run_cons)
  next
    case (Cons o1 os)
    have plain_o1: \<open>es_plain_content o1\<close> and plain_os: \<open>\<forall>item \<in> set os. es_plain_content item\<close> using plain_init Cons by simp_all
    have succ1: \<open>es_successful_content o1\<close> using plain_o1 by (simp add: es_successful_content_def)
    have not_last: \<open>\<not> es_content_is_last o1\<close> using plain_o1 by (auto simp add: es_plain_content_def es_content_is_last_def)
    have budget: \<open>int (es_content_readable_bytes o1) + int (sum_list (map es_content_readable_bytes (os @ [lst]))) \<le> es_max_content_length settings\<close>
      using assms(3) total Cons by simp
    have first_budget: \<open>int (es_content_readable_bytes o1) \<le> es_max_content_length settings\<close> using budget by simp
    from es_held_releases[OF assms(1) succ1 first_budget, of variant] not_last
    obtain p2 outs1 where step: \<open>es_pipeline_step variant settings p (Es_decoder_emitted o1) = (p2, outs1)\<close> \<open>es_outputs_to_trace outs1 = []\<close>
      \<open>es_body_streaming p2\<close> \<open>es_cs_current_content_length (es_ps_content_size p2) = int (es_content_readable_bytes o1)\<close> by blast
    have budget2: \<open>es_cs_current_content_length (es_ps_content_size p2) + int (sum_list (map es_content_readable_bytes (os @ [lst]))) \<le> es_max_content_length settings\<close>
      using step(4) budget by simp
    from es_pipeline_run_body[OF step(3) plain_os succ_lst budget2, of variant]
    obtain p3 outs2 where run: \<open>es_pipeline_run variant settings p2 (map Es_decoder_emitted (os @ [lst])) = (p3, outs2)\<close> \<open>es_outputs_to_trace outs2 = []\<close> \<open>es_ps_channel_open p3\<close> by blast
    show ?thesis using split Cons step run by (auto simp add: es_pipeline_run_cons es_outputs_to_trace_def)
  qed
qed

lemma es_finished_split:
  assumes \<open>es_fixed_finished_outputs objs\<close>
  obtains init lst where \<open>objs = init @ [lst]\<close> \<open>\<forall>item \<in> set init. es_plain_content item\<close> \<open>es_successful_content lst\<close>
proof -
  have \<open>objs = butlast objs @ [last objs]\<close> using assms by (simp add: es_fixed_finished_outputs_def)
  moreover have \<open>\<forall>item \<in> set (butlast objs). es_plain_content item\<close> \<open>es_successful_content (last objs)\<close>
    using assms by (auto simp add: es_fixed_finished_outputs_def es_successful_content_def)
  ultimately show ?thesis using that by blast
qed

lemma es_pipeline_run_streaming_finished:
  assumes \<open>es_body_streaming p\<close> \<open>es_fixed_finished_outputs objs\<close>
    \<open>es_cs_current_content_length (es_ps_content_size p) + int (sum_list (map es_content_readable_bytes objs)) \<le> es_max_content_length settings\<close>
  shows \<open>\<exists>p1 outs. es_pipeline_run variant settings p (map Es_decoder_emitted objs) = (p1, outs) \<and> es_outputs_to_trace outs = [] \<and> es_ps_channel_open p1\<close>
proof -
  from es_finished_split[OF assms(2)] obtain init lst where split: \<open>objs = init @ [lst]\<close> \<open>\<forall>item \<in> set init. es_plain_content item\<close> \<open>es_successful_content lst\<close> .
  from es_pipeline_run_body[OF assms(1) split(2,3)] assms(3) split(1)
  show ?thesis by simp
qed

section \<open>3. The machine: one read, and every segmentation\<close>

text \<open>
  The invariant of a chunked body that is in progress: the decoder is at a position of the body (@{const es_inv}, with @{text future} the bytes the client has not sent yet), the
  pipeline either still holds the request (no content has been emitted) or is streaming it, and the payload that has been counted plus the payload still to come is within
  the limit of the content size handler.
\<close>

definition es_chunked_inv :: \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> es_position \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_chunked_inv config state p future =
    (es_inv (es_mc_decoder_variant config) (es_ms_decoder state) p future \<and>
     0 < netty_config_max_chunk_size (es_mc_decoder_config config) \<and> netty_config_allow_partial_chunks (es_mc_decoder_config config) \<and>
     ((\<exists>request. es_chunk_held (es_mc_pipeline_settings config) request (es_ms_pipeline state)) \<or> es_body_streaming (es_ms_pipeline state)) \<and>
     es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (es_pos_payload p) \<le> es_max_content_length (es_mc_pipeline_settings config))\<close>

lemma es_held_pipeline_fields:
  \<open>es_ps_channel_open (es_held_pipeline request)\<close> \<open>es_cs_current_content_length (es_ps_content_size (es_held_pipeline request)) = 0\<close>
  by (simp_all add: es_held_pipeline_def es_pipeline_initial_state_def es_content_size_initial_state_def)

lemma es_chunked_inv_channel_open: \<open>es_chunked_inv config state p future \<Longrightarrow> es_ps_channel_open (es_ms_pipeline state)\<close>
  by (auto simp add: es_chunked_inv_def es_chunk_held_def es_held_pipeline_fields es_body_streaming_def)

text \<open>
  One read of a non-empty piece of the body: the machine's trace is the client's bytes and nothing else. If bytes of the body are still to come, the invariant holds again; if the
  read ends the body, the decoder is reset with an empty buffer and the channel is open.
\<close>

lemma es_machine_step_chunked_read:
  assumes \<open>es_chunked_inv config state p (netty_bytes_of_string read_bytes @ rest)\<close> \<open>read_bytes \<noteq> []\<close>
  shows \<open>\<exists>state1. es_machine_enabled state (Es_machine_client_bytes read_bytes) \<and>
    es_machine_step config state (Es_machine_client_bytes read_bytes) = (state1, [Client_bytes_received read_bytes]) \<and> es_ps_channel_open (es_ms_pipeline state1) \<and>
    (rest \<noteq> [] \<longrightarrow> (\<exists>p1. es_chunked_inv config state1 p1 rest)) \<and>
    (rest = [] \<longrightarrow> netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars \<and> netty_ds_buffer (es_ms_decoder state1) = [])\<close>
proof -
  note inv = assms(1)[unfolded es_chunked_inv_def]
  let ?settings = \<open>es_mc_pipeline_settings config\<close>
  have enabled: \<open>es_machine_enabled state (Es_machine_client_bytes read_bytes)\<close>
    using es_chunked_inv_channel_open[OF assms(1)] assms(2) by (simp add: es_machine_enabled_def)
  from es_chunk_channel_read[OF inv[THEN conjunct1] inv[THEN conjunct2, THEN conjunct1] inv[THEN conjunct2, THEN conjunct2, THEN conjunct1]]
  obtain st1 outs where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) read_bytes = (st1, outs)\<close>
    and partial: \<open>rest \<noteq> [] \<longrightarrow> (\<exists>p1. es_inv (es_mc_decoder_variant config) st1 p1 rest \<and> es_plain_objects outs \<and> es_objects_size outs + es_pos_payload p1 = es_pos_payload p)\<close>
    and finished: \<open>rest = [] \<longrightarrow> netty_ds_state st1 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st1 = [] \<and> es_fixed_finished_outputs outs \<and> es_objects_size outs = es_pos_payload p\<close>
    by blast
  have budget: \<open>es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes outs)) \<le> es_max_content_length ?settings\<close>
  proof (cases \<open>rest = []\<close>)
    case True
    then show ?thesis using finished inv by (simp add: es_objects_size_def)
  next
    case False
    then obtain p1 where \<open>es_objects_size outs + es_pos_payload p1 = es_pos_payload p\<close> using partial by blast
    then show ?thesis using inv by (simp add: es_objects_size_def)
  qed
  have pipeline: \<open>\<exists>pl1 outs1. es_pipeline_run (es_mc_pipeline_variant config) ?settings (es_ms_pipeline state) (map Es_decoder_emitted outs) = (pl1, outs1) \<and>
      es_outputs_to_trace outs1 = [] \<and> es_ps_channel_open pl1 \<and>
      (rest \<noteq> [] \<longrightarrow> ((\<exists>request. es_chunk_held ?settings request pl1) \<or> es_body_streaming pl1) \<and>
         es_cs_current_content_length (es_ps_content_size pl1) = es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes outs)))\<close>
  proof (cases \<open>rest = []\<close>)
    case True
    then have fin: \<open>es_fixed_finished_outputs outs\<close> using finished by simp
    from inv[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
    show ?thesis
    proof
      assume \<open>\<exists>request. es_chunk_held ?settings request (es_ms_pipeline state)\<close>
      then obtain request where \<open>es_chunk_held ?settings request (es_ms_pipeline state)\<close> ..
      with es_pipeline_run_held_finished[OF this fin, of \<open>es_mc_pipeline_variant config\<close>] budget
      show ?thesis using True by (auto simp add: es_chunk_held_def es_held_pipeline_fields)
    next
      assume \<open>es_body_streaming (es_ms_pipeline state)\<close>
      from es_pipeline_run_streaming_finished[OF this fin budget, of \<open>es_mc_pipeline_variant config\<close>] True
      show ?thesis by blast
    qed
  next
    case False
    then have plain: \<open>es_plain_objects outs\<close> using partial by blast
    have plain': \<open>\<forall>item \<in> set outs. es_plain_content item\<close> using plain by (simp add: es_plain_objects_def)
    from inv[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
    show ?thesis
    proof
      assume \<open>\<exists>request. es_chunk_held ?settings request (es_ms_pipeline state)\<close>
      then obtain request where held: \<open>es_chunk_held ?settings request (es_ms_pipeline state)\<close> ..
      have count0: \<open>es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) = 0\<close> using held by (simp add: es_chunk_held_def es_held_pipeline_fields)
      show ?thesis
      proof (cases outs)
        case Nil
        then show ?thesis using held False by (auto simp add: es_chunk_held_def es_held_pipeline_fields es_outputs_to_trace_def)
      next
        case (Cons first more)
        with budget count0 have budget1: \<open>int (sum_list (map es_content_readable_bytes outs)) \<le> es_max_content_length ?settings\<close> by simp
        from es_pipeline_run_held_plain[OF held plain' _ budget1, of \<open>es_mc_pipeline_variant config\<close>] Cons
        show ?thesis using False count0 by (auto simp add: es_body_streaming_def)
      qed
    next
      assume streaming: \<open>es_body_streaming (es_ms_pipeline state)\<close>
      from es_pipeline_run_plain_contents[OF streaming plain' budget, of \<open>es_mc_pipeline_variant config\<close>] False
      show ?thesis by (auto simp add: es_body_streaming_def)
    qed
  qed
  from pipeline obtain pl1 outs1 where run: \<open>es_pipeline_run (es_mc_pipeline_variant config) ?settings (es_ms_pipeline state) (map Es_decoder_emitted outs) = (pl1, outs1)\<close>
    \<open>es_outputs_to_trace outs1 = []\<close> \<open>es_ps_channel_open pl1\<close>
    \<open>rest \<noteq> [] \<longrightarrow> ((\<exists>request. es_chunk_held ?settings request pl1) \<or> es_body_streaming pl1) \<and>
       es_cs_current_content_length (es_ps_content_size pl1) = es_cs_current_content_length (es_ps_content_size (es_ms_pipeline state)) + int (sum_list (map es_content_readable_bytes outs))\<close> by blast
  have step: \<open>es_machine_step config state (Es_machine_client_bytes read_bytes) = (\<lparr> es_ms_decoder = st1, es_ms_pipeline = pl1 \<rparr>, [Client_bytes_received read_bytes])\<close>
    using read run(1,2) by (simp add: es_machine_step_def es_machine_step_client_bytes_def)
  show ?thesis
  proof (cases \<open>rest = []\<close>)
    case True
    then show ?thesis using enabled step run(3) finished by simp
  next
    case False
    then obtain p1 where p1: \<open>es_inv (es_mc_decoder_variant config) st1 p1 rest\<close> \<open>es_objects_size outs + es_pos_payload p1 = es_pos_payload p\<close> using partial by blast
    have \<open>es_chunked_inv config \<lparr> es_ms_decoder = st1, es_ms_pipeline = pl1 \<rparr> p1 rest\<close>
      using p1 run(4) False inv by (auto simp add: es_chunked_inv_def es_objects_size_def)
    then show ?thesis using enabled step run(3) False by auto
  qed
qed

lemma es_segments_bytes_nonempty:
  assumes \<open>reads \<noteq> []\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close>
  shows \<open>es_segments_bytes reads \<noteq> []\<close>
  using assms by (cases reads) (simp_all add: es_segments_bytes_def netty_bytes_of_string_def)

lemma es_machine_run_chunked_body:
  assumes \<open>es_chunked_inv config state p (es_segments_bytes reads @ future)\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close> \<open>reads \<noteq> [] \<or> future \<noteq> []\<close>
  shows \<open>\<exists>state1. es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads) \<and>
    es_ps_channel_open (es_ms_pipeline state1) \<and>
    (future \<noteq> [] \<longrightarrow> (\<exists>p1. es_chunked_inv config state1 p1 future)) \<and>
    (future = [] \<longrightarrow> netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars \<and> netty_ds_buffer (es_ms_decoder state1) = [])\<close>
  using assms
proof (induction reads arbitrary: state p trace)
  case Nil
  then show ?case using es_chunked_inv_channel_open[of config state p future] by (auto simp add: es_segments_bytes_def)
next
  case (Cons read_bytes reads)
  have nonempty: \<open>read_bytes \<noteq> []\<close> using Cons.prems(2) by simp
  define rest where \<open>rest = es_segments_bytes reads @ future\<close>
  have inv: \<open>es_chunked_inv config state p (netty_bytes_of_string read_bytes @ rest)\<close> using Cons.prems(1) by (simp add: es_segments_bytes_def rest_def)
  have rest_ne_iff: \<open>(rest \<noteq> []) = (reads \<noteq> [] \<or> future \<noteq> [])\<close>
  proof (cases reads)
    case Nil
    then show ?thesis by (simp add: rest_def es_segments_bytes_def)
  next
    case (Cons r rs)
    then have \<open>es_segments_bytes reads \<noteq> []\<close> using es_segments_bytes_nonempty Cons.prems(2) by simp
    then show ?thesis using Cons by (simp add: rest_def)
  qed
  from es_machine_step_chunked_read[OF inv nonempty]
  obtain state2 where step: \<open>es_machine_enabled state (Es_machine_client_bytes read_bytes)\<close>
    \<open>es_machine_step config state (Es_machine_client_bytes read_bytes) = (state2, [Client_bytes_received read_bytes])\<close> \<open>es_ps_channel_open (es_ms_pipeline state2)\<close>
    \<open>rest \<noteq> [] \<longrightarrow> (\<exists>p1. es_chunked_inv config state2 p1 rest)\<close>
    \<open>rest = [] \<longrightarrow> netty_ds_state (es_ms_decoder state2) = Netty_skip_initial_line_chars \<and> netty_ds_buffer (es_ms_decoder state2) = []\<close> by blast
  show ?case
  proof (cases \<open>rest = []\<close>)
    case True
    with rest_ne_iff have \<open>reads = []\<close> \<open>future = []\<close> by simp_all
    then show ?thesis using step True by simp
  next
    case False
    with step(4) obtain p1 where p1: \<open>es_chunked_inv config state2 p1 (es_segments_bytes reads @ future)\<close> by (auto simp add: rest_def)
    from Cons.IH[OF p1 _ _, of \<open>trace @ [Client_bytes_received read_bytes]\<close>] Cons.prems(2) False rest_ne_iff
    obtain state1 where \<open>es_machine_run_from config state2 (trace @ [Client_bytes_received read_bytes]) (map Es_machine_client_bytes reads) =
        Some (state1, (trace @ [Client_bytes_received read_bytes]) @ map Client_bytes_received reads)\<close>
      \<open>es_ps_channel_open (es_ms_pipeline state1)\<close> \<open>future \<noteq> [] \<longrightarrow> (\<exists>p2. es_chunked_inv config state1 p2 future)\<close>
      \<open>future = [] \<longrightarrow> netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars \<and> netty_ds_buffer (es_ms_decoder state1) = []\<close> by auto
    then show ?thesis using step by auto
  qed
qed

section \<open>4. C2 and C3 for a chunked body at the machine\<close>

text \<open>
  \<^bold>\<open>C2.\<close> From the start of the body (decoder in @{const Netty_read_chunk_size}-position, request held or streaming) the whole body in any segmentation into non-empty reads leaves
  the machine with a trace that is only the client's reads, the channel open and the decoder ready for the next request. \<^bold>\<open>C3.\<close> A proper prefix leaves the invariant, so the machine keeps
  waiting without an output of the syntax layer.
\<close>

theorem es_c2_chunked_body_machine:
  assumes \<open>es_chunked_inv config state p (es_segments_bytes reads)\<close> \<open>reads \<noteq> []\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close>
  shows \<open>\<exists>state1. es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads) \<and>
    es_ps_channel_open (es_ms_pipeline state1) \<and> netty_ds_state (es_ms_decoder state1) = Netty_skip_initial_line_chars \<and> netty_ds_buffer (es_ms_decoder state1) = []\<close>
  using es_machine_run_chunked_body[of config state p reads \<open>[]\<close> trace] assms by simp

theorem es_c3_chunked_body_prefix_machine:
  assumes \<open>es_chunked_inv config state p (es_segments_bytes reads @ future)\<close> \<open>future \<noteq> []\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close>
  shows \<open>\<exists>state1 p1. es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads) \<and>
    es_ps_channel_open (es_ms_pipeline state1) \<and> es_chunked_inv config state1 p1 future\<close>
  using es_machine_run_chunked_body[OF assms(1,3), of trace] assms(2) by blast

end
