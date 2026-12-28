theory Elasticsearch_Http_Connection_Induction
  imports Elasticsearch_Http_Chunked_Head
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>(d) Several requests on one connection.\<close> The request theorems of the earlier theories start from the initial state of the machine. This theory lifts them to a sequence of complete
  requests by induction, with the step from one request to the next as an explicit, named premise.

  \<^enum> @{text es_ready_step}: the predicate @{text ready} describes the machine states in which the decoder and the pipeline are ready for a new request, and @{text reads} is the
    list of the client's reads of one complete acceptable request. The step is silent and ends in a ready state, from every ready state.
  \<^enum> @{text es_silent_requests}: a sequence of such requests is read silently (induction over the list, composing the runs with @{text es_machine_run_from_append}).
  \<^enum> @{text es_c2_connection_prefix}: the trace-level statement for the whole connection prefix, in @{text Connection_Trace} terms.

  \<^bold>\<open>What is proved and what is not.\<close> The induction and the trace statement are proved. The premise @{text es_ready_step} is \<^emph>\<open>not\<close> derived here for a general ready state: the lemmas of the
  earlier theories for the head and for the body are stated from the initial pipeline state (@{const es_pipeline_initial_state}) and for a decoder state whose conclusion is only
  \<open>skip\<close> with an empty buffer after the last byte of a request. To discharge it one needs (i) the pipeline step lemmas for an arbitrary ready pipeline (sequence number, holding queue and
  pending channels are inert for silent runs, but the lemmas are not yet stated for them) and (ii) that the decoder after a request is @{const netty_reset_now} of its state, with
  unchanged parser limits and chunk size. For the first request @{text ready} can be taken to be the initial state, where the premise is the existing theorem
  (@{text es_c2_content_length_request_trace}, @{text es_c2_chunked_request_trace}) with its ready-state conclusion strengthened. This remains a documented gap.
\<close>

section \<open>1. The step premise\<close>

definition es_ready_step :: \<open>es_machine_config \<Rightarrow> (es_machine_state \<Rightarrow> bool) \<Rightarrow> string list \<Rightarrow> bool\<close> where
  \<open>es_ready_step config ready reads =
    (\<forall>state trace. ready state \<longrightarrow>
      (\<exists>state1. es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads) \<and> ready state1))\<close>

section \<open>2. A sequence of requests is read silently\<close>

lemma es_silent_requests:
  assumes \<open>\<forall>reads \<in> set requests. es_ready_step config ready reads\<close> \<open>ready state\<close>
  shows \<open>\<exists>state1. es_machine_run_from config state trace (map Es_machine_client_bytes (concat requests)) =
    Some (state1, trace @ map Client_bytes_received (concat requests)) \<and> ready state1\<close>
  using assms
proof (induction requests arbitrary: state trace)
  case Nil
  then show ?case by simp
next
  case (Cons reads requests)
  from Cons.prems(1) have step: \<open>es_ready_step config ready reads\<close> and rest: \<open>\<forall>reads \<in> set requests. es_ready_step config ready reads\<close> by simp_all
  from step Cons.prems(2) obtain state1 where one: \<open>es_machine_run_from config state trace (map Es_machine_client_bytes reads) = Some (state1, trace @ map Client_bytes_received reads)\<close>
    \<open>ready state1\<close> by (auto simp add: es_ready_step_def)
  from Cons.IH[OF rest \<open>ready state1\<close>, of \<open>trace @ map Client_bytes_received reads\<close>]
  obtain state2 where \<open>es_machine_run_from config state1 (trace @ map Client_bytes_received reads) (map Es_machine_client_bytes (concat requests)) =
    Some (state2, trace @ map Client_bytes_received reads @ map Client_bytes_received (concat requests))\<close> \<open>ready state2\<close> by auto
  then show ?case using one by (auto simp add: es_machine_run_from_append)
qed

section \<open>3. C2 for a connection prefix\<close>

text \<open>
  Under the step premise for every request, the machine run from the initial state (when it is ready) on the reads of all the requests is silent, a trace of
  @{const es_machine_behaviour}, and satisfies @{const well_formed_input_not_rejected_by_syntax} for every REST-layer contract.
\<close>

theorem es_c2_connection_prefix:
  assumes \<open>\<forall>reads \<in> set requests. es_ready_step config ready reads\<close> \<open>ready (es_machine_initial_state config)\<close>
  shows \<open>\<exists>state1. es_machine_run config (map Es_machine_client_bytes (concat requests)) = Some (state1, map Client_bytes_received (concat requests)) \<and> ready state1 \<and>
    map Client_bytes_received (concat requests) \<in> behaviour_traces (es_machine_behaviour config) \<and>
    well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel (map Client_bytes_received (concat requests))\<close>
proof -
  from es_silent_requests[OF assms, of \<open>[]\<close>] obtain state1 where run: \<open>es_machine_run config (map Es_machine_client_bytes (concat requests)) =
    Some (state1, map Client_bytes_received (concat requests))\<close> \<open>ready state1\<close> by (auto simp add: es_machine_run_def)
  have sent: \<open>sent_bytes (map Client_bytes_received (concat requests)) = []\<close> by (rule es_sent_bytes_of_client_reads)
  from es_silent_run_is_c2[OF run(1) sent] run show ?thesis by blast
qed

end
