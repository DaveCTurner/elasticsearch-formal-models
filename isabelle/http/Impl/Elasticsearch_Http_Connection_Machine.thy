theory Elasticsearch_Http_Connection_Machine
  imports "../Requirements/Connection_Trace" Netty_Http_Object_Decoder Elasticsearch_Http_Pipeline_Handlers
begin

section \<open>Overview\<close>

text \<open>
  This theory is step D2 and D3 of @{verbatim \<open>conformance/PLAN.md\<close>}. It composes the Netty decoder model (@{text Netty_Http_Object_Decoder}) with the model of the Elasticsearch
  pipeline handlers (@{text Elasticsearch_Http_Pipeline_Handlers}) into one reactive machine for a single server-side connection, and presents the machine in the
  terms of @{text Connection_Trace}, so that the conformance claims C1 to C3 can be stated about it (the proofs are later steps).

  \<^enum> @{text es_machine_event}: what happens to the connection. The client's bytes arrive in arbitrary segments (the machine does not care how the stream is cut), the client
    may close its side, and the REST layer, which is a black box, may produce the response of a request that was dispatched to it (the environment event
    @{text Es_machine_rest_response_ready}, constrained by @{text es_rest_response_contract}; see @{verbatim \<open>conformance/CONTRACTS.md\<close>}).
  \<^enum> @{text es_machine_step}: the state-transition function. Bytes go through @{text netty_channel_read} and the decoder's objects through @{text es_pipeline_run}; the
    outputs of the pipeline (responses written, channel closed) are mapped to trace events. A response is rendered to bytes by @{text es_render_response}, which is
    an abstraction of @{verbatim \<open>HttpResponseEncoder\<close>} that keeps the status line and the @{verbatim \<open>Connection: close\<close>} header only.
  \<^enum> @{text es_machine_execution}: the inductive set of reachable (state, trace) pairs, where only enabled events (@{text es_machine_enabled}) happen.
  \<^enum> @{text es_machine_behaviour}: the machine as a @{text connection_behaviour}: its traces and its quiescent traces (@{text es_machine_quiescent_state}).
  \<^enum> @{text es_machine_trace_closes_only_last_is_final}, @{text es_machine_behaviour_well_formed}: the traces of the machine are well-formed, in particular
    @{text closed_connection_is_final}.

  Two configurations are provided: @{text es_machine_as_shipped} (Netty and Elasticsearch as they are) and @{text es_machine_assumed_fixes} (the fixes tagged AF-nn in
  @{verbatim \<open>conformance/ASSUMED_FIXES.md\<close>}). The examples at the end show AF-01 and AF-02 with both.
\<close>

section \<open>Rendering a response to bytes\<close>

text \<open>
  A response of the pipeline model is a status, a version, whether a @{verbatim \<open>Connection: close\<close>} header is present, and a body kind. The client sees bytes. This is
  the abstraction of @{verbatim \<open>HttpResponseEncoder\<close>} used by the machine; the registration in Elasticsearch is
  @{verbatim \<open>N4/Netty4HttpServerTransport.java:451\<close>}: @{verbatim \<open>.addLast("encoder", new HttpResponseEncoder() {\<close>}, and the encoder writes the initial line, the headers and an empty line
  (@{verbatim \<open>netty/codec-http/.../HttpObjectEncoder.java:531-536\<close>}):

  @{verbatim \<open>encodeInitialLine(buf, m);\<close>}

  @{verbatim \<open>encodeHeaders(m.headers(), buf);\<close>}

  @{verbatim \<open>ByteBufUtil.writeShortBE(buf, CRLF_SHORT);\<close>}

  The initial line (@{verbatim \<open>netty/codec-http/.../HttpResponseEncoder.java:45-50\<close>}):

  @{verbatim \<open>response.protocolVersion().encode(buf);\<close>}

  @{verbatim \<open>buf.writeByte(SP);\<close>}

  @{verbatim \<open>response.status().encode(buf);\<close>}

  @{verbatim \<open>ByteBufUtil.writeShortBE(buf, CRLF_SHORT);\<close>}

  and the status encodes as the code, a space and the reason phrase (@{verbatim \<open>netty/codec-http/.../HttpResponseStatus.java:642-650\<close>}):

  @{verbatim \<open>ByteBufUtil.copy(codeAsText, buf);\<close>}

  @{verbatim \<open>buf.writeByte(SP);\<close>}

  @{verbatim \<open>buf.writeCharSequence(reasonPhrase, CharsetUtil.US_ASCII);\<close>}

  Each header is name, a colon and a space, value, CRLF (@{verbatim \<open>netty/codec-http/.../HttpHeadersEncoder.java:33-46\<close>}, @{verbatim \<open>COLON_AND_SPACE_SHORT\<close>}, @{verbatim \<open>CRLF_SHORT\<close>}). The
  names are lowercase in Netty's constants: @{verbatim \<open>HttpHeaderNames.java:124\<close>}: @{verbatim \<open>CONNECTION = AsciiString.cached("connection")\<close>}, and
  @{verbatim \<open>HttpHeaderValues.java:130\<close>}: @{verbatim \<open>CLOSE = AsciiString.cached("close")\<close>}. The reason phrase of a code without a constant is the default phrase of its class
  (@{verbatim \<open>HttpResponseStatus.java:538-540\<close>}): @{verbatim \<open>this(code, HttpStatusClass.valueOf(code).defaultReasonPhrase() + " (" + code + ')', false);\<close>}.

  \<^bold>\<open>Approximations.\<close> No other header is rendered (Elasticsearch adds @{verbatim \<open>content-type\<close>}, @{verbatim \<open>content-length\<close>}, @{verbatim \<open>X-elastic-product\<close>}, \<dots>), and no body is rendered. So
  the rendering says nothing about the framing of responses and the bytes after the first response cannot be used to read off later responses. The reason phrases
  are a table of those used by Elasticsearch and the constants that the model can produce; other codes get the class default phrase.
\<close>

definition es_decimal_digit :: \<open>nat \<Rightarrow> char\<close> where
  \<open>es_decimal_digit digit = char_of (48 + digit)\<close>

definition es_status_code_digits :: \<open>nat \<Rightarrow> string\<close> where
  \<open>es_status_code_digits code = [es_decimal_digit (code div 100), es_decimal_digit ((code div 10) mod 10), es_decimal_digit (code mod 10)]\<close>

definition es_status_class_default_phrase :: \<open>nat \<Rightarrow> string\<close> where
  \<open>es_status_class_default_phrase code =
    (if code < 200 then ''Informational''
     else if code < 300 then ''Success''
     else if code < 400 then ''Redirection''
     else if code < 500 then ''Client Error''
     else ''Server Error'')\<close>

definition es_known_reason_phrases :: \<open>(nat \<times> string) list\<close> where
  \<open>es_known_reason_phrases =
    [(100, ''Continue''), (200, ''OK''), (201, ''Created''), (400, ''Bad Request''), (404, ''Not Found''), (405, ''Method Not Allowed''),
     (413, ''Request Entity Too Large''), (417, ''Expectation Failed''), (500, ''Internal Server Error''), (503, ''Service Unavailable'')]\<close>

definition es_reason_phrase :: \<open>nat \<Rightarrow> string\<close> where
  \<open>es_reason_phrase code =
    (case map_of es_known_reason_phrases code of
       Some phrase \<Rightarrow> phrase
     | None \<Rightarrow> es_status_class_default_phrase code @ '' ('' @ es_status_code_digits code @ '')'')\<close>

definition es_render_connection_close_header :: \<open>string\<close> where
  \<open>es_render_connection_close_header = ''connection: close'' @ crlf_octets\<close>

definition es_render_response :: \<open>es_response \<Rightarrow> octet list\<close> where
  \<open>es_render_response response =
    netty_hv_text (es_resp_version response) @ '' '' @ es_status_code_digits (es_resp_status response) @ '' '' @ es_reason_phrase (es_resp_status response)
    @ crlf_octets
    @ (if es_resp_connection_close_header response then es_render_connection_close_header else [])
    @ crlf_octets\<close>

section \<open>The machine\<close>

text \<open>
  The configuration: the decoder's variant and configuration and the pipeline's variant and settings. The two variants are always chosen together.
\<close>

record es_machine_config =
  es_mc_decoder_variant :: netty_decoder_variant
  es_mc_decoder_config :: netty_decoder_config
  es_mc_pipeline_variant :: es_pipeline_variant
  es_mc_pipeline_settings :: es_pipeline_settings

definition es_machine_as_shipped :: es_machine_config where
  \<open>es_machine_as_shipped =
    \<lparr> es_mc_decoder_variant = netty_variant_as_shipped, es_mc_decoder_config = netty_elasticsearch_decoder_config,
      es_mc_pipeline_variant = es_variant_as_shipped, es_mc_pipeline_settings = es_default_settings \<rparr>\<close>

definition es_machine_assumed_fixes :: es_machine_config where
  \<open>es_machine_assumed_fixes =
    \<lparr> es_mc_decoder_variant = netty_variant_assumed_fixes, es_mc_decoder_config = netty_elasticsearch_decoder_config,
      es_mc_pipeline_variant = es_variant_assumed_fixes, es_mc_pipeline_settings = es_default_settings \<rparr>\<close>

record es_machine_state =
  es_ms_decoder :: netty_decoder_state
  es_ms_pipeline :: es_pipeline_state

definition es_machine_initial_state :: \<open>es_machine_config \<Rightarrow> es_machine_state\<close> where
  \<open>es_machine_initial_state config =
    \<lparr> es_ms_decoder = netty_initial_decoder_state (es_mc_decoder_variant config) (es_mc_decoder_config config), es_ms_pipeline = es_pipeline_initial_state \<rparr>\<close>

datatype es_machine_event =
  Es_machine_client_bytes \<open>octet list\<close>
| Es_machine_client_input_closed
| Es_machine_rest_response_ready nat es_rest_response

text \<open>
  The mapping of the pipeline's outputs to trace events. Dispatching a request (or its content) to the REST layer is internal to the server and produces no event.
\<close>

primrec es_output_to_trace :: \<open>es_output \<Rightarrow> connection_event list\<close> where
  \<open>es_output_to_trace (Es_response_written response) = [Server_bytes_sent (es_render_response response)]\<close>
| \<open>es_output_to_trace Es_channel_closed = [Connection_closed_by_server]\<close>
| \<open>es_output_to_trace (Es_request_dispatched_to_rest sequence request) = []\<close>
| \<open>es_output_to_trace (Es_request_content_to_rest sequence object) = []\<close>

definition es_outputs_to_trace :: \<open>es_output list \<Rightarrow> connection_trace\<close> where
  \<open>es_outputs_to_trace outputs = concat (map es_output_to_trace outputs)\<close>

text \<open>
  Which events can happen: only while the channel is open; the client's segments are nonempty (an empty new_events is not an event); and the REST layer answers only a
  request that is pending, with a response that satisfies the contract. A request is answered at most once because answering removes it from the pending ones
  (@{text es_rest_response_ready}).
\<close>

definition es_machine_pending_sequences :: \<open>es_machine_state \<Rightarrow> nat list\<close> where
  \<open>es_machine_pending_sequences state = map fst (es_ts_pending_channels (es_ps_transport (es_ms_pipeline state)))\<close>

definition es_machine_enabled :: \<open>es_machine_state \<Rightarrow> es_machine_event \<Rightarrow> bool\<close> where
  \<open>es_machine_enabled state event =
    (es_ps_channel_open (es_ms_pipeline state) \<and>
     (case event of
        Es_machine_client_bytes bytes \<Rightarrow> bytes \<noteq> []
      | Es_machine_client_input_closed \<Rightarrow> True
      | Es_machine_rest_response_ready sequence response \<Rightarrow>
          sequence \<in> set (es_machine_pending_sequences state) \<and> es_rest_response_contract response))\<close>

text \<open>
  The step for client bytes: @{text netty_channel_read} gives the decoder's objects, which enter the pipeline one after the other.
\<close>

definition es_machine_step_client_bytes ::
  \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> octet list \<Rightarrow> es_machine_state \<times> connection_trace\<close> where
  \<open>es_machine_step_client_bytes config state bytes =
    (let (decoder, objects) = netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) bytes;
         (pipeline, outputs) =
           es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted objects)
     in (\<lparr> es_ms_decoder = decoder, es_ms_pipeline = pipeline \<rparr>, Client_bytes_received bytes # es_outputs_to_trace outputs))\<close>

text \<open>
  The step for a response of the REST layer: it enters at the transport and goes through the pipelining handler.
\<close>

definition es_machine_step_rest_response ::
  \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> nat \<Rightarrow> es_rest_response \<Rightarrow> es_machine_state \<times> connection_trace\<close> where
  \<open>es_machine_step_rest_response config state sequence response =
    (let (pipeline, outputs) =
           es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (Es_rest_response_ready sequence response)
     in (state\<lparr> es_ms_pipeline := pipeline \<rparr>, es_outputs_to_trace outputs))\<close>

text \<open>
  The step for the client closing its side of the connection (the FIN). Elasticsearch does not enable @{verbatim \<open>ALLOW_HALF_CLOSURE\<close>} (there is no such option in
  @{verbatim \<open>N4/Netty4HttpServerTransport.java\<close>} or in the server module), so Netty closes the channel when the read returns @{verbatim \<open>-1\<close>}
  (@{verbatim \<open>netty/transport/.../AbstractNioByteChannel.java:105-107\<close>}):

  @{verbatim \<open>} else {\<close>}

  @{verbatim \<open>    close(voidPromise());\<close>}

  The decoder's @{text netty_channel_input_closed} (@{verbatim \<open>decodeLast\<close>}) runs on the way, but the channel is already closed when its objects reach the handlers,
  so their writes fail and they are dropped here. The state keeps the decoder's final state. The trace shows the client's end of input
  (@{const Client_input_closed}) followed by the server's close.
\<close>

definition es_machine_step_client_input_closed ::
  \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> es_machine_state \<times> connection_trace\<close> where
  \<open>es_machine_step_client_input_closed config state =
    (let (decoder, objects) = netty_channel_input_closed (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state)
     in (\<lparr> es_ms_decoder = decoder, es_ms_pipeline = (es_ms_pipeline state)\<lparr> es_ps_channel_open := False \<rparr> \<rparr>, [Client_input_closed, Connection_closed_by_server]))\<close>

definition es_machine_step ::
  \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> es_machine_event \<Rightarrow> es_machine_state \<times> connection_trace\<close> where
  \<open>es_machine_step config state event =
    (case event of
       Es_machine_client_bytes bytes \<Rightarrow> es_machine_step_client_bytes config state bytes
     | Es_machine_client_input_closed \<Rightarrow> es_machine_step_client_input_closed config state
     | Es_machine_rest_response_ready sequence response \<Rightarrow> es_machine_step_rest_response config state sequence response)\<close>

subsection \<open>Executions and behaviour\<close>

inductive es_machine_execution :: \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> connection_trace \<Rightarrow> bool\<close> for config where
  es_machine_execution_initial: \<open>es_machine_execution config (es_machine_initial_state config) []\<close>
| es_machine_execution_step:
    \<open>es_machine_execution config state trace \<Longrightarrow> es_machine_enabled state event \<Longrightarrow> es_machine_step config state event = (state', new_events) \<Longrightarrow>
      es_machine_execution config state' (trace @ new_events)\<close>

text \<open>
  Running a given list of events (for the examples): @{text None} if an event is not enabled. Lemma @{text es_machine_run_from_execution} shows that a successful run is
  an execution.
\<close>

primrec es_machine_run_from ::
  \<open>es_machine_config \<Rightarrow> es_machine_state \<Rightarrow> connection_trace \<Rightarrow> es_machine_event list \<Rightarrow> (es_machine_state \<times> connection_trace) option\<close> where
  \<open>es_machine_run_from config state trace [] = Some (state, trace)\<close>
| \<open>es_machine_run_from config state trace (event # events) =
    (if es_machine_enabled state event
     then (let (state', new_events) = es_machine_step config state event in es_machine_run_from config state' (trace @ new_events) events)
     else None)\<close>

definition es_machine_run :: \<open>es_machine_config \<Rightarrow> es_machine_event list \<Rightarrow> (es_machine_state \<times> connection_trace) option\<close> where
  \<open>es_machine_run config events = es_machine_run_from config (es_machine_initial_state config) [] events\<close>

lemma es_machine_run_from_execution:
  \<open>es_machine_run_from config state trace events = Some (state', trace') \<Longrightarrow> es_machine_execution config state trace \<Longrightarrow> es_machine_execution config state' trace'\<close>
proof (induction events arbitrary: state trace)
  case Nil
  then show ?case by simp
next
  case (Cons event events)
  from Cons.prems(1) obtain next_state new_events where
    enabled: \<open>es_machine_enabled state event\<close> and step: \<open>es_machine_step config state event = (next_state, new_events)\<close>
    and rest: \<open>es_machine_run_from config next_state (trace @ new_events) events = Some (state', trace')\<close>
    by (auto split: if_splits prod.splits)
  from Cons.prems(2) enabled step have \<open>es_machine_execution config next_state (trace @ new_events)\<close>
    by (rule es_machine_execution_step)
  from Cons.IH[OF rest this] show ?case .
qed

lemma es_machine_run_execution:
  \<open>es_machine_run config events = Some (state, trace) \<Longrightarrow> es_machine_execution config state trace\<close>
  unfolding es_machine_run_def by (erule es_machine_run_from_execution) (rule es_machine_execution_initial)

text \<open>
  \<^bold>\<open>Quiescence\<close> (@{text behaviour_quiescent}): the server has nothing more to do without further input: either the channel is closed, or every request that was dispatched to
  the REST layer and is still unanswered is one whose body is still streaming in (the client has not sent all of it, so the REST layer may legitimately wait). This
  encodes the liveness contract K-LIVENESS of @{verbatim \<open>conformance/CONTRACTS.md\<close>}: the REST layer eventually answers every dispatched request whose body is complete.
\<close>

definition es_machine_awaits_request_body :: \<open>es_machine_state \<Rightarrow> nat \<Rightarrow> bool\<close> where
  \<open>es_machine_awaits_request_body state sequence =
    (case es_pp_current_request_stream (es_ps_pipelining (es_ms_pipeline state)) of
       None \<Rightarrow> False
     | Some (stream_sequence, request) \<Rightarrow> stream_sequence = sequence)\<close>

definition es_machine_quiescent_state :: \<open>es_machine_state \<Rightarrow> bool\<close> where
  \<open>es_machine_quiescent_state state =
    (\<not> es_ps_channel_open (es_ms_pipeline state) \<or>
     (\<forall>sequence \<in> set (es_machine_pending_sequences state). es_machine_awaits_request_body state sequence))\<close>

text \<open>
  The behaviour: a trace is a trace of the machine if some execution produces it; it is quiescent if the machine can be in a quiescent state after it. (The trace
  determines the state, as the machine is deterministic given its events, but the events are not recoverable from the trace in general, since the REST responses
  are invisible, so the existential reading is the one that is available.)
\<close>

definition es_machine_behaviour :: \<open>es_machine_config \<Rightarrow> connection_behaviour\<close> where
  \<open>es_machine_behaviour config =
    \<lparr> behaviour_traces = {trace. \<exists>state. es_machine_execution config state trace},
      behaviour_quiescent = (\<lambda>trace. \<exists>state. es_machine_execution config state trace \<and> es_machine_quiescent_state state) \<rparr>\<close>

section \<open>Well-formedness of the traces\<close>

text \<open>
  A marker occurs at most at the end of a list. For traces this is @{text closed_connection_is_final}; for the pipeline's outputs it says that nothing is written after
  the channel is closed.
\<close>

primrec marker_only_last :: \<open>'a \<Rightarrow> 'a list \<Rightarrow> bool\<close> where
  \<open>marker_only_last marker [] = True\<close>
| \<open>marker_only_last marker (element # rest) = ((element = marker \<longrightarrow> rest = []) \<and> marker_only_last marker rest)\<close>

lemma marker_only_last_append:
  \<open>marker_only_last marker (first @ second) \<longleftrightarrow> marker_only_last marker first \<and> marker_only_last marker second \<and> (marker \<in> set first \<longrightarrow> second = [])\<close>
  by (induction first) auto

lemma closed_connection_is_final_iff: \<open>closed_connection_is_final trace \<longleftrightarrow> marker_only_last Connection_closed_by_server trace\<close>
proof
  assume \<open>closed_connection_is_final trace\<close>
  then show \<open>marker_only_last Connection_closed_by_server trace\<close>
  proof (induction trace)
    case Nil
    then show ?case by simp
  next
    case (Cons event rest)
    have \<open>closed_connection_is_final rest\<close>
      using Cons.prems unfolding closed_connection_is_final_def by (metis append_Cons)
    moreover have \<open>event = Connection_closed_by_server \<Longrightarrow> rest = []\<close>
      using Cons.prems unfolding closed_connection_is_final_def by (metis append_Nil)
    ultimately show ?case using Cons.IH by simp
  qed
next
  assume \<open>marker_only_last Connection_closed_by_server trace\<close>
  then show \<open>closed_connection_is_final trace\<close>
    unfolding closed_connection_is_final_def
  proof (induction trace)
    case Nil
    then show ?case by simp
  next
    case (Cons event rest)
    show ?case
    proof (intro allI impI)
      fix before after
      assume \<open>event # rest = before @ Connection_closed_by_server # after\<close>
      then show \<open>after = []\<close>
        using Cons by (cases before) auto
    qed
  qed
qed

lemma es_outputs_until_close_props:
  \<open>marker_only_last Es_channel_closed (es_outputs_until_close outputs)\<close>
  \<open>(Es_channel_closed \<in> set (es_outputs_until_close outputs)) = (Es_channel_closed \<in> set outputs)\<close>
proof -
  have before_close: \<open>Es_channel_closed \<notin> set (takeWhile (\<lambda>candidate. candidate \<noteq> Es_channel_closed) outputs)\<close>
    by (induction outputs) auto
  then have \<open>marker_only_last Es_channel_closed (takeWhile (\<lambda>candidate. candidate \<noteq> Es_channel_closed) outputs)\<close>
    by (induction outputs) auto
  with before_close show \<open>marker_only_last Es_channel_closed (es_outputs_until_close outputs)\<close>
    unfolding es_outputs_until_close_def by (auto simp: marker_only_last_append)
  show \<open>(Es_channel_closed \<in> set (es_outputs_until_close outputs)) = (Es_channel_closed \<in> set outputs)\<close>
    unfolding es_outputs_until_close_def using before_close by (auto dest: set_takeWhileD)
qed

text \<open>The step of the pipeline: a closed channel ignores the event; an open channel is closed exactly if the outputs contain the close, which is then the last output.\<close>

lemma es_pipeline_step_props:
  assumes \<open>es_pipeline_step variant settings state event = (state', outputs)\<close>
  shows \<open>(\<not> es_ps_channel_open state \<and> state' = state \<and> outputs = []) \<or>
    (es_ps_channel_open state \<and> marker_only_last Es_channel_closed outputs \<and> es_ps_channel_open state' = (Es_channel_closed \<notin> set outputs))\<close>
proof (cases \<open>es_ps_channel_open state\<close>)
  case False
  with assms show ?thesis by (simp add: es_pipeline_step_def)
next
  case True
  from assms True obtain state1 raw_outputs where
    \<open>state' = state1\<lparr> es_ps_channel_open := (Es_channel_closed \<notin> set (es_outputs_until_close raw_outputs)) \<rparr>\<close> \<open>outputs = es_outputs_until_close raw_outputs\<close>
    by (auto simp: es_pipeline_step_def Let_def split: prod.splits es_pipeline_event.splits)
  then have result: \<open>state' = state1\<lparr> es_ps_channel_open := (Es_channel_closed \<notin> set outputs) \<rparr>\<close> \<open>outputs = es_outputs_until_close raw_outputs\<close>
    by simp_all
  with True show ?thesis using es_outputs_until_close_props[of raw_outputs] by simp
qed

lemma es_pipeline_run_props:
  assumes \<open>es_pipeline_run variant settings state events = (state', outputs)\<close>
  shows \<open>(\<not> es_ps_channel_open state \<and> state' = state \<and> outputs = []) \<or>
    (es_ps_channel_open state \<and> marker_only_last Es_channel_closed outputs \<and> es_ps_channel_open state' = (Es_channel_closed \<notin> set outputs))\<close>
  using assms
proof (induction events arbitrary: state state' outputs)
  case Nil
  then show ?case by (cases \<open>es_ps_channel_open state\<close>) simp_all
next
  case (Cons event events)
  obtain state1 outputs1 where step: \<open>es_pipeline_step variant settings state event = (state1, outputs1)\<close> by fastforce
  obtain state2 outputs2 where rest: \<open>es_pipeline_run variant settings state1 events = (state2, outputs2)\<close> by fastforce
  from Cons.prems step rest have result: \<open>state' = state2\<close> \<open>outputs = outputs1 @ outputs2\<close> by (simp_all add: Let_def)
  note step_props = es_pipeline_step_props[OF step]
  note rest_props = Cons.IH[OF rest]
  show ?case
  proof (cases \<open>es_ps_channel_open state\<close>)
    case False
    with step_props have \<open>state1 = state\<close> \<open>outputs1 = []\<close> by simp_all
    with False rest_props result show ?thesis by auto
  next
    case True
    show ?thesis
    proof (cases \<open>Es_channel_closed \<in> set outputs1\<close>)
      case closed: True
      with step_props True have \<open>\<not> es_ps_channel_open state1\<close> \<open>marker_only_last Es_channel_closed outputs1\<close> by auto
      with rest_props have \<open>outputs2 = []\<close> \<open>state2 = state1\<close> by auto
      with closed step_props True result show ?thesis by auto
    next
      case still_open: False
      with step_props True have \<open>es_ps_channel_open state1\<close> \<open>marker_only_last Es_channel_closed outputs1\<close> by auto
      with rest_props result still_open True show ?thesis by (auto simp: marker_only_last_append)
    qed
  qed
qed

lemma es_outputs_to_trace_marker_only_last:
  \<open>marker_only_last Es_channel_closed outputs \<Longrightarrow> marker_only_last Connection_closed_by_server (es_outputs_to_trace outputs)\<close>
proof (induction outputs)
  case Nil
  then show ?case by (simp add: es_outputs_to_trace_def)
next
  case (Cons first_output rest)
  then show ?case
    by (cases first_output) (auto simp: es_outputs_to_trace_def marker_only_last_append)
qed

lemma es_outputs_to_trace_closed_iff:
  \<open>(Connection_closed_by_server \<in> set (es_outputs_to_trace outputs)) = (Es_channel_closed \<in> set outputs)\<close>
proof (induction outputs)
  case Nil
  then show ?case by (simp add: es_outputs_to_trace_def)
next
  case (Cons first_output rest)
  then show ?case
    by (cases first_output) (auto simp: es_outputs_to_trace_def)
qed

text \<open>
  The invariant of the machine: the trace has the server's close only at the end, and it has it exactly if the channel is closed.
\<close>

lemma es_machine_execution_invariant:
  assumes \<open>es_machine_execution config state trace\<close>
  shows \<open>marker_only_last Connection_closed_by_server trace \<and>
    (Connection_closed_by_server \<in> set trace) = (\<not> es_ps_channel_open (es_ms_pipeline state))\<close>
  using assms
proof (induction rule: es_machine_execution.induct)
  case es_machine_execution_initial
  then show ?case by (simp add: es_machine_initial_state_def es_pipeline_initial_state_def)
next
  case (es_machine_execution_step state trace event state' new_events)
  from es_machine_execution_step.hyps(2) have channel_is_open: \<open>es_ps_channel_open (es_ms_pipeline state)\<close> by (simp add: es_machine_enabled_def)
  with es_machine_execution_step.IH have trace_open: \<open>Connection_closed_by_server \<notin> set trace\<close> \<open>marker_only_last Connection_closed_by_server trace\<close> by simp_all
  have segment_props:
    \<open>marker_only_last Connection_closed_by_server new_events \<and> (Connection_closed_by_server \<in> set new_events) = (\<not> es_ps_channel_open (es_ms_pipeline state'))\<close>
  proof (cases event)
    case (Es_machine_client_bytes bytes)
    obtain decoder objects where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) bytes = (decoder, objects)\<close>
      by fastforce
    obtain pipeline outputs where run:
      \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted objects) = (pipeline, outputs)\<close>
      by fastforce
    from es_machine_execution_step.hyps(3) Es_machine_client_bytes read run
    have \<open>state' = \<lparr> es_ms_decoder = decoder, es_ms_pipeline = pipeline \<rparr>\<close> \<open>new_events = Client_bytes_received bytes # es_outputs_to_trace outputs\<close>
      by (simp_all add: es_machine_step_def es_machine_step_client_bytes_def)
    with es_pipeline_run_props[OF run] channel_is_open
    show ?thesis by (auto simp: es_outputs_to_trace_marker_only_last es_outputs_to_trace_closed_iff)
  next
    case Es_machine_client_input_closed
    with es_machine_execution_step.hyps(3) show ?thesis
      by (auto simp: es_machine_step_def es_machine_step_client_input_closed_def split: prod.splits)
  next
    case (Es_machine_rest_response_ready sequence response)
    obtain pipeline outputs where step:
      \<open>es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (Es_rest_response_ready sequence response) = (pipeline, outputs)\<close>
      by fastforce
    from es_machine_execution_step.hyps(3) Es_machine_rest_response_ready step
    have \<open>state' = state\<lparr> es_ms_pipeline := pipeline \<rparr>\<close> \<open>new_events = es_outputs_to_trace outputs\<close>
      by (simp_all add: es_machine_step_def es_machine_step_rest_response_def)
    with es_pipeline_step_props[OF step] channel_is_open
    show ?thesis by (auto simp: es_outputs_to_trace_marker_only_last es_outputs_to_trace_closed_iff)
  qed
  with trace_open show ?case by (auto simp: marker_only_last_append)
qed

theorem es_machine_behaviour_well_formed:
  \<open>trace \<in> behaviour_traces (es_machine_behaviour config) \<Longrightarrow> closed_connection_is_final trace\<close>
  unfolding es_machine_behaviour_def closed_connection_is_final_iff using es_machine_execution_invariant by auto

text \<open>
  Consequently a trace of the machine is @{text complete_trace} (the conditions of that definition other than membership and finality being about quiescence and
  delivery of the client's bytes, which depend on the environment's events).
\<close>

lemma es_machine_server_closed_iff:
  \<open>es_machine_execution config state trace \<Longrightarrow> server_closed_connection trace \<longleftrightarrow> \<not> es_ps_channel_open (es_ms_pipeline state)\<close>
  unfolding server_closed_connection_def using es_machine_execution_invariant by blast

lemma es_outputs_to_trace_no_input_closed: \<open>Client_input_closed \<notin> set (es_outputs_to_trace outputs)\<close>
proof (induction outputs)
  case Nil
  then show ?case by (simp add: es_outputs_to_trace_def)
next
  case (Cons first_output rest)
  then show ?case by (cases first_output) (auto simp: es_outputs_to_trace_def)
qed

text \<open>
  The client's end of input is, if it occurs, the last input of the trace: it is followed by the server's close only (an end of input is enabled only while the channel is open,
  and it closes the channel), and it occurs once.
\<close>

lemma es_machine_execution_input_closed_shape:
  assumes \<open>es_machine_execution config state trace\<close>
  shows \<open>Client_input_closed \<in> set trace \<longrightarrow> (\<exists>before. trace = before @ [Client_input_closed, Connection_closed_by_server] \<and> Client_input_closed \<notin> set before)\<close>
  using assms
proof induction
  case es_machine_execution_initial
  then show ?case by simp
next
  case (es_machine_execution_step state trace event state' new_events)
  from es_machine_execution_step.hyps(1) have invariant: \<open>(Connection_closed_by_server \<in> set trace) = (\<not> es_ps_channel_open (es_ms_pipeline state))\<close>
    using es_machine_execution_invariant by blast
  from es_machine_execution_step.hyps(2) have \<open>es_ps_channel_open (es_ms_pipeline state)\<close> by (simp add: es_machine_enabled_def)
  with invariant have closed_absent: \<open>Connection_closed_by_server \<notin> set trace\<close> by simp
  with es_machine_execution_step.IH have trace_absent: \<open>Client_input_closed \<notin> set trace\<close> by auto
  show ?case
  proof (cases event)
    case (Es_machine_client_bytes bytes)
    obtain decoder objects where read: \<open>netty_channel_read (es_mc_decoder_variant config) (es_mc_decoder_config config) (es_ms_decoder state) bytes = (decoder, objects)\<close>
      by fastforce
    obtain pipeline outputs where run:
      \<open>es_pipeline_run (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (map Es_decoder_emitted objects) = (pipeline, outputs)\<close>
      by fastforce
    from es_machine_execution_step.hyps(3) Es_machine_client_bytes read run
    have \<open>new_events = Client_bytes_received bytes # es_outputs_to_trace outputs\<close>
      by (simp add: es_machine_step_def es_machine_step_client_bytes_def)
    with trace_absent show ?thesis by (simp add: es_outputs_to_trace_no_input_closed)
  next
    case Es_machine_client_input_closed
    with es_machine_execution_step.hyps(3) trace_absent
    show ?thesis
      by (auto simp: es_machine_step_def es_machine_step_client_input_closed_def split: prod.splits)
  next
    case (Es_machine_rest_response_ready sequence response)
    obtain pipeline outputs where step:
      \<open>es_pipeline_step (es_mc_pipeline_variant config) (es_mc_pipeline_settings config) (es_ms_pipeline state) (Es_rest_response_ready sequence response) = (pipeline, outputs)\<close>
      by fastforce
    from es_machine_execution_step.hyps(3) Es_machine_rest_response_ready step
    have \<open>new_events = es_outputs_to_trace outputs\<close>
      by (simp add: es_machine_step_def es_machine_step_rest_response_def)
    with trace_absent show ?thesis by (simp add: es_outputs_to_trace_no_input_closed)
  qed
qed

theorem es_machine_behaviour_input_closed_is_last_input:
  assumes \<open>trace \<in> behaviour_traces (es_machine_behaviour config)\<close>
  shows \<open>client_input_closed_is_last_input trace\<close>
  unfolding client_input_closed_is_last_input_def
proof (intro allI impI)
  fix before after
  assume split: \<open>trace = before @ Client_input_closed # after\<close>
  from assms obtain state where execution: \<open>es_machine_execution config state trace\<close> by (auto simp: es_machine_behaviour_def)
  from es_machine_execution_input_closed_shape[OF execution] split
  obtain prefix where \<open>before @ Client_input_closed # after = prefix @ [Client_input_closed, Connection_closed_by_server]\<close> \<open>Client_input_closed \<notin> set prefix\<close>
    by auto
  then have \<open>after = [Connection_closed_by_server]\<close>
    apply (clarsimp simp: append_eq_append_conv2)
    subgoal for us by (cases us) (auto simp: append_eq_Cons_conv)
    done
  then show \<open>Client_input_closed \<notin> set after \<and> (\<forall>received. Client_bytes_received received \<notin> set after)\<close> by simp
qed

lemma es_machine_empty_trace: \<open>[] \<in> behaviour_traces (es_machine_behaviour config)\<close>
  unfolding es_machine_behaviour_def using es_machine_execution_initial by auto

section \<open>Examples\<close>

text \<open>
  Examples of the machine. The client's input is given as a list of segments, to show that the segmentation does not matter; the machine's trace is the result of
  @{text es_machine_run}, and by @{text es_machine_run_execution} it is a trace of @{text es_machine_behaviour}.
\<close>

definition es_machine_ex_trace :: \<open>es_machine_config \<Rightarrow> es_machine_event list \<Rightarrow> connection_trace option\<close> where
  \<open>es_machine_ex_trace config events = map_option snd (es_machine_run config events)\<close>

definition es_machine_ex_segments :: \<open>string list \<Rightarrow> es_machine_event list\<close> where
  \<open>es_machine_ex_segments segments = map Es_machine_client_bytes segments\<close>

definition es_machine_ex_response_line :: \<open>nat \<Rightarrow> string \<Rightarrow> octet list\<close> where
  \<open>es_machine_ex_response_line status reason = ''HTTP/1.1 '' @ es_status_code_digits status @ '' '' @ reason @ crlf_octets\<close>

definition es_machine_ex_ok :: es_rest_response where
  \<open>es_machine_ex_ok = \<lparr> es_rest_status = 200, es_rest_body = Es_body_rest_content \<rparr>\<close>

text \<open>The rendering of a few responses.\<close>

lemma \<open>es_render_response \<lparr> es_resp_status = 400, es_resp_version = netty_http_1_1, es_resp_connection_close_header = True, es_resp_body = Es_body_error_json \<rparr>
    = ''HTTP/1.1 400 Bad Request'' @ crlf_octets @ ''connection: close'' @ crlf_octets @ crlf_octets\<close>
  by eval

lemma \<open>es_render_response \<lparr> es_resp_status = 299, es_resp_version = netty_http_1_0, es_resp_connection_close_header = False, es_resp_body = Es_body_empty \<rparr>
    = ''HTTP/1.0 299 Success (299)'' @ crlf_octets @ crlf_octets\<close>
  by eval

text \<open>A well-formed request is answered and the connection stays open; the trace is quiescent exactly when the answer has been given.\<close>

definition es_machine_ex_health_request :: string where
  \<open>es_machine_ex_health_request = ''GET /_cluster/health HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>es_machine_ex_trace es_machine_as_shipped
      (es_machine_ex_segments [es_machine_ex_health_request] @ [Es_machine_rest_response_ready 0 es_machine_ex_ok])
    = Some [Client_bytes_received es_machine_ex_health_request, Server_bytes_sent (es_machine_ex_response_line 200 ''OK'' @ crlf_octets)]\<close>
  by eval

lemma \<open>map_option (es_machine_quiescent_state \<circ> fst) (es_machine_run es_machine_as_shipped (es_machine_ex_segments [es_machine_ex_health_request])) = Some False\<close>
  by eval

lemma \<open>map_option (es_machine_quiescent_state \<circ> fst)
      (es_machine_run es_machine_as_shipped (es_machine_ex_segments [es_machine_ex_health_request] @ [Es_machine_rest_response_ready 0 es_machine_ex_ok]))
    = Some True\<close>
  by eval

text \<open>The REST layer cannot answer a request that was not dispatched, or twice, or with a status outside the contract: such runs are not executions.\<close>

lemma \<open>es_machine_run es_machine_as_shipped [Es_machine_rest_response_ready 0 es_machine_ex_ok] = None\<close>
  by eval

lemma \<open>es_machine_run es_machine_as_shipped
      (es_machine_ex_segments [es_machine_ex_health_request] @ [Es_machine_rest_response_ready 0 es_machine_ex_ok, Es_machine_rest_response_ready 0 es_machine_ex_ok])
    = None\<close>
  by eval

lemma \<open>es_machine_run es_machine_as_shipped
      (es_machine_ex_segments [es_machine_ex_health_request] @ [Es_machine_rest_response_ready 0 \<lparr> es_rest_status = 600, es_rest_body = Es_body_empty \<rparr>])
    = None\<close>
  by eval

subsection \<open>AF-01: a header-phase decoder failure on HTTP/1.1\<close>

text \<open>
  As shipped, the 400 for a request whose headers fail to decode has no @{verbatim \<open>Connection: close\<close>} and the connection stays open (no @{text Connection_closed_by_server}),
  although the decoder discards everything that follows; the state is quiescent. With the fixes the 400 carries @{verbatim \<open>Connection: close\<close>} and is followed by the close.
\<close>

lemma \<open>es_machine_ex_trace es_machine_as_shipped (es_machine_ex_segments [es_ex_header_failure])
    = Some [Client_bytes_received es_ex_header_failure, Server_bytes_sent (es_machine_ex_response_line 400 ''Bad Request'' @ crlf_octets)]\<close>
  by eval

lemma \<open>map_option (es_machine_quiescent_state \<circ> fst) (es_machine_run es_machine_as_shipped (es_machine_ex_segments [es_ex_header_failure])) = Some True\<close>
  by eval

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_header_failure])
    = Some [Client_bytes_received es_ex_header_failure,
            Server_bytes_sent (es_machine_ex_response_line 400 ''Bad Request'' @ es_render_connection_close_header @ crlf_octets),
            Connection_closed_by_server]\<close>
  by eval

text \<open>The first response has status 400 in both configurations (the condition used by @{text malformed_input_rejected}); only the fixed one closes.\<close>

lemma \<open>case es_machine_ex_trace es_machine_as_shipped (es_machine_ex_segments [es_ex_header_failure]) of
      Some trace \<Rightarrow> first_response_has_status 400 (sent_bytes trace) \<and> \<not> server_closed_connection trace\<close>
proof -
  have \<open>es_machine_ex_trace es_machine_as_shipped (es_machine_ex_segments [es_ex_header_failure])
      = Some [Client_bytes_received es_ex_header_failure, Server_bytes_sent (es_machine_ex_response_line 400 ''Bad Request'' @ crlf_octets)]\<close>
    by eval
  moreover have \<open>first_response_has_status 400 (es_machine_ex_response_line 400 ''Bad Request'' @ crlf_octets)\<close>
  proof -
    have line_ok: \<open>''HTTP/1.1 400 Bad Request'' \<in> lang status_line\<close>
      by (subst lang_iff_rm, eval)
    have code_ok: \<open>status_code_value (take 3 (drop 9 ''HTTP/1.1 400 Bad Request'')) = 400\<close>
      by eval
    have line: \<open>es_machine_ex_response_line 400 ''Bad Request'' = ''HTTP/1.1 400 Bad Request'' @ crlf_octets\<close>
      by eval
    show ?thesis
      unfolding first_response_has_status_def line
      by (rule exI[of _ \<open>''HTTP/1.1 400 Bad Request''\<close>], rule exI[of _ crlf_octets], rule conjI, simp, rule conjI, rule line_ok, rule code_ok)
  qed
  ultimately show ?thesis by (simp add: sent_bytes_def server_closed_connection_def)
qed

text \<open>The segmentation of the client's bytes does not change the bytes sent (here: one byte at a time against all at once, in both configurations).\<close>

lemma \<open>map_option sent_bytes (es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments (map (\<lambda>char. [char]) es_ex_header_failure)))
    = map_option sent_bytes (es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_header_failure]))\<close>
  by eval

lemma \<open>map_option sent_bytes (es_machine_ex_trace es_machine_as_shipped (es_machine_ex_segments (map (\<lambda>char. [char]) es_ex_header_failure)))
    = map_option sent_bytes (es_machine_ex_trace es_machine_as_shipped (es_machine_ex_segments [es_ex_header_failure]))\<close>
  by eval

subsection \<open>AF-02: invalid chunk framing\<close>

text \<open>
  The chunk @{verbatim \<open>abc\<close>} is followed by @{verbatim \<open>XY\<close>}. As shipped the failed last chunk reaches the REST layer as the end of the body, which answers 200; the connection stays
  open. With the fix the machine answers 400 with @{verbatim \<open>Connection: close\<close>} and closes, and the answer of the REST layer is not enabled any more once the channel is closed
  (so the REST event is dropped from the run).
\<close>

lemma \<open>es_machine_ex_trace es_machine_as_shipped (es_machine_ex_segments [es_ex_invalid_chunk] @ [Es_machine_rest_response_ready 0 es_machine_ex_ok])
    = Some [Client_bytes_received es_ex_invalid_chunk, Server_bytes_sent (es_machine_ex_response_line 200 ''OK'' @ crlf_octets)]\<close>
  by eval

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_invalid_chunk])
    = Some [Client_bytes_received es_ex_invalid_chunk,
            Server_bytes_sent (es_machine_ex_response_line 400 ''Bad Request'' @ es_render_connection_close_header @ crlf_octets),
            Connection_closed_by_server]\<close>
  by eval

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_invalid_chunk] @ [Es_machine_rest_response_ready 0 es_machine_ex_ok]) = None\<close>
  by eval

lemma \<open>map_option sent_bytes (es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments (map (\<lambda>char. [char]) es_ex_invalid_chunk)))
    = map_option sent_bytes (es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_invalid_chunk]))\<close>
  by eval

subsection \<open>The client closes its side\<close>

text \<open>An incomplete request followed by the client's FIN: the server closes without a response; nothing further is enabled.\<close>

lemma \<open>es_machine_ex_trace es_machine_as_shipped (es_machine_ex_segments [''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a''] @ [Es_machine_client_input_closed])
    = Some [Client_bytes_received (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a''), Client_input_closed, Connection_closed_by_server]\<close>
  by eval

lemma \<open>es_machine_ex_trace es_machine_as_shipped ([Es_machine_client_input_closed] @ es_machine_ex_segments [''x'']) = None\<close>
  by eval

end
