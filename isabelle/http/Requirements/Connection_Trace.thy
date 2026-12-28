theory Connection_Trace
  imports Framing RFC9112_Response
begin

section \<open>Connection traces and the first conformance target (C1, C2, C3)\<close>

text \<open>
  Overview. Theories @{text Predicates} and @{text Framing} classify a stream of octets that a client sends (a @{emph \<open>raw\<close>} octet list) as well-formed, incomplete or malformed
  (@{text stream_well_formed}, @{text stream_incomplete}, @{text stream_malformed}). They say nothing about what a server then @{emph \<open>does\<close>}. This theory adds the
  behavioural side, as described in @{verbatim \<open>conformance/PLAN.md\<close>} \<section>5 (``Connection traces'') and Phase B steps B3 and B4:

  \<^enum> Connection traces: a connection is a finite sequence of events: octets received from the client, octets sent by the server, and the server closing the connection.
    The accessors @{text received_bytes}, @{text sent_bytes} and @{text server_closed_connection} read the three streams off a trace.
  \<^enum> Complete traces: the notion of trace about which conformance is claimed (finite, all client octets delivered, server quiescent).
  \<^enum> Response recogniser: @{text first_response_has_status}, ``the first response in the octets sent by the server has status code N'', built on
    @{text status_line} of RFC 9112 \<section>4 (theory @{text RFC9112}) and @{text status_code_value} (theory @{text RFC9112_Response}).
  \<^enum> The three conformance predicates of the first target of @{verbatim \<open>PLAN.md\<close>} \<section>1:
    @{text malformed_input_rejected} (C1), @{text well_formed_input_not_rejected_by_syntax} (C2) and @{text incomplete_input_not_answered} (C3),
    each parameterised by a @{text server_config} and a @{text selection} exactly like the stream classes, and lifted to a whole server behaviour
    by @{text conforms_C1}, @{text conforms_C2}, @{text conforms_C3}.
  \<^enum> Examples: executable traces that satisfy and violate C1.

  Sources of the requirements. C1 is the anchor sentence RFC 9112 \<section>2.2 (row @{verbatim \<open>R9112-2.2-10\<close>}, server-side id @{verbatim \<open>S9112-2.2-01\<close>} in
  @{verbatim \<open>conformance/REQUIREMENTS_SERVER.md\<close>} Part A) together with every other family-(i) row of that Part: each row of @{text requirement_table} carries the status the
  server is expected to answer with (@{text rq_status}, ambiguity A-11 of @{verbatim \<open>REQUIREMENTS.md\<close>}) and where the instruction to close comes from (@{text rq_close},
  ambiguity A-12). C2 and C3 are not sentences of one RFC row: C2 says that the HTTP-syntax layer is not too strict (it is the positive counterpart of S9112-6.1-01, ``a recipient MUST
  be able to parse the chunked transfer coding'', and of the whole grammar), C3 says that the server does not decide on an incomplete message
  (RFC 9112 \<section>8, ambiguity A-18; S9112-6.3-05).

  This theory defines predicates only. Nothing here mentions Elasticsearch or Netty; the implementation model (PLAN.md Phases C and D) has to be shown to produce
  only traces for which these predicates hold (Phase E).
\<close>

subsection \<open>Connection events and finite traces\<close>

text \<open>
  PLAN.md \<section>5: ``a connection is an input byte stream, an output byte stream and close events''. Exactly these four observable kinds of events are modelled.
  The constructor names say who does what; octets are reported in the order in which they cross the boundary between the server and the TCP connection.

  \<^item> @{text Client_bytes_received}: the server reads these octets from the connection. Octets are delivered in arbitrary segmentation: the same input can be split into
    any number of events (this is what Phase C4 of PLAN.md must show irrelevant).
  \<^item> @{text Client_input_closed}: the client ends its side of the connection (the end of the input, the TCP FIN): no more octets will come. It is an observation of
    the environment, like @{text Client_bytes_received}; the server may still write (a half-closed connection) or close. After it no @{text Client_bytes_received} follows
    (see @{text client_input_closed_is_last_input}), so the octets that a classifier sees are the octets received up to this event, which are all of them
    (see @{text received_bytes_ignore_after_input_closed}).
  \<^item> @{text Server_bytes_sent}: the server writes these octets to the connection (responses, in the order written).
  \<^item> @{text Connection_closed_by_server}: the server closes the connection. This is the last event of a trace: nothing is sent or received afterwards
    (see @{text closed_connection_is_final}).

  Deliberately absent: timers, ``write completed'' notifications and REST-layer events. They are internal to the reactive implementation model of PLAN.md \<section>5; only their
  observable effects (octets and close) appear here.
\<close>

datatype connection_event =
  Client_bytes_received \<open>octet list\<close>
| Server_bytes_sent \<open>octet list\<close>
| Connection_closed_by_server
| Client_input_closed

type_synonym connection_trace = \<open>connection_event list\<close>

primrec event_received_bytes :: \<open>connection_event \<Rightarrow> octet list\<close> where
  \<open>event_received_bytes (Client_bytes_received received) = received\<close>
| \<open>event_received_bytes (Server_bytes_sent sent) = []\<close>
| \<open>event_received_bytes Connection_closed_by_server = []\<close>
| \<open>event_received_bytes Client_input_closed = []\<close>

primrec event_sent_bytes :: \<open>connection_event \<Rightarrow> octet list\<close> where
  \<open>event_sent_bytes (Client_bytes_received received) = []\<close>
| \<open>event_sent_bytes (Server_bytes_sent sent) = sent\<close>
| \<open>event_sent_bytes Connection_closed_by_server = []\<close>
| \<open>event_sent_bytes Client_input_closed = []\<close>

text \<open>The streams of a trace: everything the server read, everything it wrote, and whether it closed the connection.\<close>

definition received_bytes :: \<open>connection_trace \<Rightarrow> octet list\<close> where
  \<open>received_bytes trace = concat (map event_received_bytes trace)\<close>

definition sent_bytes :: \<open>connection_trace \<Rightarrow> octet list\<close> where
  \<open>sent_bytes trace = concat (map event_sent_bytes trace)\<close>

definition server_closed_connection :: \<open>connection_trace \<Rightarrow> bool\<close> where
  \<open>server_closed_connection trace \<longleftrightarrow> Connection_closed_by_server \<in> set trace\<close>

definition client_input_ended :: \<open>connection_trace \<Rightarrow> bool\<close> where
  \<open>client_input_ended trace \<longleftrightarrow> Client_input_closed \<in> set trace\<close>

text \<open>
  The client's end of input comes at most once and nothing is received after it: this is what makes ``the octets received so far'' the whole stream of the client.
\<close>

definition client_input_closed_is_last_input :: \<open>connection_trace \<Rightarrow> bool\<close> where
  \<open>client_input_closed_is_last_input trace \<longleftrightarrow>
    (\<forall>before after. trace = before @ Client_input_closed # after \<longrightarrow>
      Client_input_closed \<notin> set after \<and> (\<forall>received. Client_bytes_received received \<notin> set after))\<close>

lemma received_bytes_append: \<open>received_bytes (first @ second) = received_bytes first @ received_bytes second\<close>
  by (simp add: received_bytes_def)

lemma sent_bytes_append: \<open>sent_bytes (first @ second) = sent_bytes first @ sent_bytes second\<close>
  by (simp add: sent_bytes_def)

text \<open>
  The stream that a classifier (@{const stream_malformed} etc.) sees is @{const received_bytes} of the trace, that is, the octets received up to the client's end of input;
  the octets after it are none.
\<close>

lemma received_bytes_without_input_events:
  assumes \<open>\<forall>received. Client_bytes_received received \<notin> set events\<close>
  shows \<open>received_bytes events = []\<close>
  using assms
proof (induction events)
  case Nil
  show ?case by (simp add: received_bytes_def)
next
  case (Cons event rest)
  from Cons.prems have rest_empty: \<open>received_bytes rest = []\<close> by (intro Cons.IH) simp
  have \<open>event_received_bytes event = []\<close>
  proof (cases event)
    case (Client_bytes_received received)
    with Cons.prems have False by (metis list.set_intros(1))
    then show ?thesis ..
  qed simp_all
  with rest_empty show ?case by (simp add: received_bytes_def)
qed

lemma received_bytes_ignore_after_input_closed:
  assumes \<open>trace = before @ Client_input_closed # after\<close> \<open>client_input_closed_is_last_input trace\<close>
  shows \<open>received_bytes trace = received_bytes before\<close>
proof -
  from assms have \<open>\<forall>received. Client_bytes_received received \<notin> set after\<close> unfolding client_input_closed_is_last_input_def by blast
  then have \<open>received_bytes after = []\<close> by (rule received_bytes_without_input_events)
  with assms(1) show ?thesis by (simp add: received_bytes_append received_bytes_def)
qed

text \<open>A closed connection carries no further events.\<close>

definition closed_connection_is_final :: \<open>connection_trace \<Rightarrow> bool\<close> where
  \<open>closed_connection_is_final trace \<longleftrightarrow>
    (\<forall>before after. trace = before @ Connection_closed_by_server # after \<longrightarrow> after = [])\<close>

subsection \<open>Complete traces: finite, quiescent, all client input delivered\<close>

text \<open>
  Modelling choice. The conformance claims C1-C3 are claims about @{emph \<open>finite quiescent\<close>} traces, not about infinite executions or about every prefix of an execution:

  \<^item> A prefix of an execution is not a fair subject of C1, because the server may simply not have reacted yet (the octets are still in a socket buffer or a queue). Demanding the
    rejection of every prefix would make every server non-conforming. Quiescence says: the server has processed everything it is going to process; it has nothing further to do
    unless more client octets arrive. (In the reactive implementation model of PLAN.md \<section>5 this is a machine state in which no handler has pending work.)
  \<^item> Since the trace is finite and quiescent, ``the server does not respond'' is observable as a fact about the trace (@{text \<open>sent_bytes trace = []\<close>}); with infinite traces it would
    be a liveness claim. This is what makes C3 (@{emph \<open>incomplete input must not trigger responses\<close>}) a plain safety statement: at quiescence on incomplete input nothing was sent.
    The consequence is that the server is judged on what it does with the octets it has, not on what it would do given octets that never come.
  \<^item> Time is not modelled. A server that answers an incomplete request on a timeout (for instance 408, RFC 9110 \<section>15.5.9) is outside this model's quiescence: quiescence means
    that no event can happen without a further client octet. Closing an idle connection after a timeout adds @{const Connection_closed_by_server} but no response octets, so C3 stays
    satisfiable; a 408 would violate C3 as stated (open question in the summary of the work).

  A trace is @{emph \<open>complete\<close>} for the octets @{text client_bytes} that the client intends to send if

  \<^enum> it is a trace of the behaviour at all (@{text behaviour_traces}),
  \<^enum> the closed connection is final (@{const closed_connection_is_final}) and the client's end of input is the last input (@{const client_input_closed_is_last_input}),
  \<^enum> all client octets are delivered: the server received exactly @{text client_bytes}, or it closed the connection and received a prefix of them (octets arriving at a closed
    connection are not delivered to anybody; this models a server that closes before the client has finished sending), and
  \<^enum> the behaviour is quiescent after the trace (@{text behaviour_quiescent}).

  Properties C1-C3 are then evaluated on the octets that were @{emph \<open>delivered\<close>}, i.e.\ on @{text \<open>received_bytes trace\<close>}, which equals @{text client_bytes} except where the server
  closed early. This is the faithful reading of ``the server receives a sequence of octets that does not match the grammar'' (RFC 9112 \<section>2.2): what the server never received cannot
  be what it rejects. The price is that a server which closes a fresh connection without reading anything satisfies C1 vacuously; closing without having read is not a
  rejection of anything, and such a server is detected by the liveness checks of the test plan rather than by C1.

  The client's end of input (FIN) is the event @{const Client_input_closed}. It is the situation in which RFC 9112 \<section>8 / \<section>6.3 (S9112-6.3-05) tells the server to treat an unfinished
  message as incomplete and close; the server's close after it is not a rejection of anything, and C3 does not claim anything about the closing of an incomplete request. The
  classifiers see the octets received up to the FIN, which are all the octets received. C1 applies to the received octets whether or not the FIN follows: a malformed prefix
  must be rejected when it is received, a FIN afterwards does not excuse the server. C3 still says that an incomplete stream gets no response, also when the FIN has arrived.

  The behaviour of a server is not a function but a set of traces (the connection is nondeterministic from the outside: segmentation, scheduling); it is paired with the predicate
  of quiescent traces. The machine of PLAN.md \<section>5 induces both: @{text behaviour_traces} are its reachable event sequences, @{text behaviour_quiescent} its states without pending work.
\<close>

record connection_behaviour =
  behaviour_traces :: \<open>connection_trace set\<close>
  behaviour_quiescent :: \<open>connection_trace \<Rightarrow> bool\<close>

definition client_input_delivered :: \<open>octet list \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>client_input_delivered client_bytes trace \<longleftrightarrow>
    received_bytes trace = client_bytes \<or>
    (server_closed_connection trace \<and> (\<exists>undelivered. client_bytes = received_bytes trace @ undelivered))\<close>

definition complete_trace :: \<open>connection_behaviour \<Rightarrow> octet list \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>complete_trace behaviour client_bytes trace \<longleftrightarrow>
    trace \<in> behaviour_traces behaviour \<and>
    closed_connection_is_final trace \<and>
    client_input_closed_is_last_input trace \<and>
    client_input_delivered client_bytes trace \<and>
    behaviour_quiescent behaviour trace\<close>

subsection \<open>Recognising the status of the first response\<close>

text \<open>
  RFC 9112 \<section>4

  @{verbatim \<open>status-line = HTTP-version SP status-code SP [ reason-phrase ]\<close>}

  The first response in the octets sent by the server begins with a @{text status_line} followed by CRLF. Only the first line is inspected: C1-C3 need the status code, not the
  header section or the body of the response (response framing is a deferred family, PLAN.md B1/B2).

  The decomposition into line and rest is unambiguous: a @{text status_line} contains no CR (HTAB, SP, VCHAR and obs-text are all different from CR), so the first CRLF
  of the sent octets ends it. The status code is read off the line by position: @{text HTTP_version} has the fixed length 8 (@{verbatim \<open>HTTP/d.d\<close>}), then SP, so
  the three digits of @{text status_code} are the octets 9 to 11 of the line. This positional reading is valid exactly for lines in @{text status_line} (the language of the rule).
\<close>

definition first_response_has_status :: \<open>nat \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>first_response_has_status status sent \<longleftrightarrow>
    (\<exists>line rest. sent = line @ crlf_octets @ rest \<and> line \<in> lang status_line \<and>
      status_code_value (take 3 (drop 9 line)) = status)\<close>

lemma first_response_has_status_nonempty:
  assumes \<open>first_response_has_status status sent\<close>
  shows \<open>sent \<noteq> []\<close>
proof -
  from assms obtain line rest where decomposition: \<open>sent = line @ crlf_octets @ rest\<close>
    unfolding first_response_has_status_def by blast
  show ?thesis by (simp add: decomposition)
qed

lemma bad_request_response_has_status_400:
  \<open>first_response_has_status 400 (''HTTP/1.1 400 Bad Request'' @ crlf_octets @ ''Content-Length: 0'' @ crlf_octets @ crlf_octets)\<close>
proof -
  have line_ok: \<open>''HTTP/1.1 400 Bad Request'' \<in> lang status_line\<close>
    by (subst lang_iff_rm, eval)
  have code_ok: \<open>status_code_value (take 3 (drop 9 ''HTTP/1.1 400 Bad Request'')) = 400\<close>
    by eval
  show ?thesis
    unfolding first_response_has_status_def
    by (rule exI[of _ \<open>''HTTP/1.1 400 Bad Request''\<close>], rule exI[of _ \<open>''Content-Length: 0'' @ crlf_octets @ crlf_octets\<close>],
        rule conjI, rule refl, rule conjI, rule line_ok, rule code_ok)
qed

subsection \<open>C1: malformed input is rejected\<close>

text \<open>
  PLAN.md \<section>1, C1: ``if it is @{text stream_malformed} (under a chosen requirement selection and leniency configuration) Elasticsearch answers with the prescribed 4xx status (400 unless the
  requirement row says otherwise) @{emph \<open>and closes the connection\<close>} (RFC 9112 \<section>2.2 paragraph 9)''.

  Which row. A malformed stream may violate several enabled rows at once (for example a bare CR and a whitespace before a colon), and the rows may prescribe different statuses (400 and
  501, say). The specification does not say which of them a server must report, so every response is acceptable that one violated enabled row prescribes:

  \<^item> @{text violated_enabled_rows}: the requirements of @{const requirement_table} that the selection enables and that the raw input violates (@{const fires}, the same notion
    as in @{const malformed_request}), in table order;
  \<^item> @{text rows_prescribing_response}: those rows, or, when there are none, the anchor row @{const rq_R9112_2_2_10} (``400 and close''). The second case arises when the stream is
    classified @{text stream_malformed} for a reason that is no table row of its own: for instance a chunked body whose chunk framing is invalid (the request
    head is accepted, but @{const body_complete} fails); RFC 9112 \<section>2.2's SHOULD 400 and close is then the governing sentence (ambiguity A-12);
  \<^item> @{text prescribed_statuses}: the set of @{text rq_status} of those rows. C1 requires that the first response has one of these statuses.

  Closing. The obligation to close depends on the origin of the close instruction of each of those rows (@{text rq_close}, ambiguity A-12):

  \<^item> @{const Close_RFC}: the quoted RFC text says ``close'' (R9112-2.2-10, R9112-6.3-04, R9112-6.3-06, R9112-6.1-13, R9112-6.1-14): the obligation is as strong as the row.
  \<^item> @{const Close_extension}: ``close'' is a modelling extension of R9112-2.2-10 (the framing of an invalid message is unreliable); it is an obligation of the model, not of the RFC,
    and a server that does not close is non-conforming only in this extended sense.
  \<^item> @{const Close_none}: the row expects no closing.

  The set @{text closing_origins} says which origins count as an obligation in a given conformance claim. The default @{text closing_default} contains @{const Close_RFC} and
  @{const Close_extension} (PLAN.md C1: ``400 and closes''); with @{text \<open>{Close_RFC}\<close>} only the RFC's explicit sentences are demanded. The server must close if @{emph \<open>some\<close>} row in
  @{text rows_prescribing_response} has an origin in the set (the strongest obligation of the violated rows wins; the response is a single one, so the rows cannot be answered one by one).

  Order of events. The close is the last event of a complete trace (@{const closed_connection_is_final}), so ``respond, then close'' follows from the status condition together with the closing condition.
\<close>

definition violated_enabled_rows :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> requirement list\<close> where
  \<open>violated_enabled_rows cfg sel raw =
    map fst (filter (\<lambda>entry. sel (fst entry) \<and> fires cfg raw (snd entry)) requirement_table)\<close>

definition rows_prescribing_response :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> requirement list\<close> where
  \<open>rows_prescribing_response cfg sel raw =
    (if violated_enabled_rows cfg sel raw = [] then [rq_R9112_2_2_10] else violated_enabled_rows cfg sel raw)\<close>

definition prescribed_statuses :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> nat set\<close> where
  \<open>prescribed_statuses cfg sel raw = set (map rq_status (rows_prescribing_response cfg sel raw))\<close>

definition closing_default :: \<open>close_origin set\<close> where
  \<open>closing_default = {Close_RFC, Close_extension}\<close>

definition close_obligation :: \<open>close_origin set \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>close_obligation closing_origins cfg sel raw \<longleftrightarrow>
    (\<exists>row \<in> set (rows_prescribing_response cfg sel raw). rq_close row \<in> closing_origins)\<close>

lemma violated_row_is_prescribing:
  assumes \<open>(row, check) \<in> set requirement_table\<close> \<open>sel row\<close> \<open>fires cfg raw check\<close>
  shows \<open>row \<in> set (rows_prescribing_response cfg sel raw)\<close>
proof -
  have entry_selected:
    \<open>(row, check) \<in> set (filter (\<lambda>entry. sel (fst entry) \<and> fires cfg raw (snd entry)) requirement_table)\<close>
    by (simp only: set_filter mem_Collect_eq fst_conv snd_conv, intro conjI, rule assms(1), rule assms(2), rule assms(3))
  have row_violated: \<open>row \<in> set (violated_enabled_rows cfg sel raw)\<close>
    unfolding violated_enabled_rows_def set_map
    by (rule rev_image_eqI[OF entry_selected], rule fst_conv[symmetric])
  have violated_nonempty: \<open>violated_enabled_rows cfg sel raw \<noteq> []\<close>
  proof
    assume empty: \<open>violated_enabled_rows cfg sel raw = []\<close>
    from row_violated show False by (simp add: empty)
  qed
  show ?thesis
    unfolding rows_prescribing_response_def
    by (simp only: violated_nonempty if_False, rule row_violated)
qed

lemma violated_row_status_is_prescribed:
  assumes \<open>(row, check) \<in> set requirement_table\<close> \<open>sel row\<close> \<open>fires cfg raw check\<close>
  shows \<open>rq_status row \<in> prescribed_statuses cfg sel raw\<close>
  unfolding prescribed_statuses_def set_map
  by (rule imageI, rule violated_row_is_prescribing[of row check sel cfg raw], rule assms(1), rule assms(2), rule assms(3))

lemma violated_row_close_origin_is_obligation:
  assumes \<open>(row, check) \<in> set requirement_table\<close> \<open>sel row\<close> \<open>fires cfg raw check\<close> \<open>rq_close row \<in> closing_origins\<close>
  shows \<open>close_obligation closing_origins cfg sel raw\<close>
  unfolding close_obligation_def
  by (rule bexI[of _ row], rule assms(4), rule violated_row_is_prescribing[of row check sel cfg raw], rule assms(1), rule assms(2), rule assms(3))

text \<open>
  C1 for one trace, in two named halves. Both are conditional on the delivered octets being @{text stream_malformed} for @{text cfg} and @{text sel}.

  \<^item> @{text malformed_input_gets_prescribed_status}: the first response has a status prescribed by a violated enabled row;
  \<^item> @{text malformed_input_closes_connection}: if the close is obligatory (@{text close_obligation}), the server closed the connection.
\<close>

definition malformed_input_gets_prescribed_status :: \<open>server_config \<Rightarrow> selection \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>malformed_input_gets_prescribed_status cfg sel trace \<longleftrightarrow>
    (stream_malformed cfg sel (received_bytes trace) \<longrightarrow>
      (\<exists>status \<in> prescribed_statuses cfg sel (received_bytes trace). first_response_has_status status (sent_bytes trace)))\<close>

definition malformed_input_closes_connection :: \<open>close_origin set \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>malformed_input_closes_connection closing_origins cfg sel trace \<longleftrightarrow>
    (stream_malformed cfg sel (received_bytes trace) \<longrightarrow>
      close_obligation closing_origins cfg sel (received_bytes trace) \<longrightarrow> server_closed_connection trace)\<close>

definition malformed_input_rejected :: \<open>close_origin set \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>malformed_input_rejected closing_origins cfg sel trace \<longleftrightarrow>
    malformed_input_gets_prescribed_status cfg sel trace \<and> malformed_input_closes_connection closing_origins cfg sel trace\<close>

lemma malformed_input_rejected_I:
  assumes \<open>stream_malformed cfg sel (received_bytes trace) \<Longrightarrow>
      \<exists>status \<in> prescribed_statuses cfg sel (received_bytes trace). first_response_has_status status (sent_bytes trace)\<close>
    and \<open>stream_malformed cfg sel (received_bytes trace) \<Longrightarrow> close_obligation closing_origins cfg sel (received_bytes trace) \<Longrightarrow>
      server_closed_connection trace\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  unfolding malformed_input_rejected_def malformed_input_gets_prescribed_status_def malformed_input_closes_connection_def
  by (rule conjI, rule impI, rule assms(1), assumption, rule impI, rule impI, rule assms(2), assumption, assumption)

lemma malformed_input_rejected_requires_response:
  assumes \<open>malformed_input_rejected closing_origins cfg sel trace\<close> \<open>stream_malformed cfg sel (received_bytes trace)\<close>
  shows \<open>sent_bytes trace \<noteq> []\<close>
proof -
  have status_part: \<open>malformed_input_gets_prescribed_status cfg sel trace\<close>
    using assms(1) unfolding malformed_input_rejected_def by (rule conjunct1)
  have has_status:
    \<open>\<exists>status \<in> prescribed_statuses cfg sel (received_bytes trace). first_response_has_status status (sent_bytes trace)\<close>
    using status_part assms(2) unfolding malformed_input_gets_prescribed_status_def by (rule mp)
  from has_status obtain status where answered: \<open>first_response_has_status status (sent_bytes trace)\<close> by blast
  show ?thesis by (rule first_response_has_status_nonempty[OF answered])
qed

lemma malformed_input_rejected_requires_close:
  assumes \<open>malformed_input_rejected closing_origins cfg sel trace\<close> \<open>stream_malformed cfg sel (received_bytes trace)\<close>
    \<open>close_obligation closing_origins cfg sel (received_bytes trace)\<close>
  shows \<open>server_closed_connection trace\<close>
proof -
  have close_part: \<open>malformed_input_closes_connection closing_origins cfg sel trace\<close>
    using assms(1) unfolding malformed_input_rejected_def by (rule conjunct2)
  have step: \<open>close_obligation closing_origins cfg sel (received_bytes trace) \<longrightarrow> server_closed_connection trace\<close>
    using close_part assms(2) unfolding malformed_input_closes_connection_def by (rule mp)
  show ?thesis by (rule mp[OF step assms(3)])
qed

subsection \<open>C2: well-formed input is not rejected at the HTTP syntax layer\<close>

text \<open>
  PLAN.md \<section>1, C2: ``if it is @{text stream_well_formed} it is not rejected at the HTTP-syntax layer (REST-level answers such as 404 are fine)''.

  The difficulty (PLAN.md \<section>8, last-but-one risk): the same status code can come from two places. A 400 may be the answer of the HTTP syntax layer (the decoder
  and the transport handlers of Netty/Elasticsearch) or, legitimately, of the REST layer (a handler rejects a malformed JSON body or an unknown parameter); 404, 405, 406, 415 are REST
  answers. From the octets alone these cannot be told apart.

  Two designs were considered.

  \<^enum> A @{emph \<open>ghost event\<close>} @{text Rejected_by_http_syntax_layer} in @{typ connection_event}, emitted by the implementation model whenever the syntax layer rejects, and C2 as ``a
    well-formed stream never produces it''. This is trivial to state and to prove, but it moves the whole difficulty into the model: what C2 means is then decided by the
    implementation model, which chooses when to emit the event. The trace is no longer observable behaviour of the connection, a specification of the server would have to mention an
    event that no client can see, and the guarantee is only as good as the labelling (a model that never emits it satisfies C2 for free).
  \<^enum> A @{emph \<open>contract parameter\<close>} @{text rest_layer_status_allowed}, a predicate saying which status codes the REST layer may legitimately produce for a request. C2 then says: the first response
    to a well-formed request has a status that the REST layer is allowed to produce for it. Everything stays observable, the trace datatype stays free of implementation detail, and
    the assumption that PLAN.md \<section>5 calls the ``contract for the REST layer'' (recorded in @{verbatim \<open>CONTRACTS.md\<close>}, Phase D3) is exactly this predicate, an explicit argument of the statement.

  Design 2 is chosen: it keeps traces black-box (the same trace type serves C1-C3 and any later family), and C2 is only as strong as the contract, which is visible in the statement.
  Instantiating the parameter. @{text rest_layer_status_allowed} receives the octets of the first complete request (the part of the delivered octets accepted by
  @{const complete_request}) and the status of the first response. For C2 to be meaningful it must exclude the statuses that only the syntax layer can produce for a well-formed request, for
  instance those of the family-(i) rows (a REST handler never has a reason to answer 501 because of a transfer coding it does not know). Two instances are useful:

  \<^item> @{text rest_layer_any_status}: every status is allowed: C2 is trivially true. The baseline, and the reason why C2 is not enough on its own.
  \<^item> @{text rest_layer_except_statuses}: every status except a given set is allowed; for example @{text \<open>rest_layer_except_statuses {501, 414, 413, 417, 505}\<close>}
    when the REST layer is known never to answer these, while 400 stays allowed because REST handlers may use it. A stronger claim needs a request-dependent predicate
    that recognises the REST-level 400 reasons (Phase D3).

  Shape of the statement. The first response belongs to the first complete request, so the quantification is over decompositions of the delivered octets into a complete request and the rest
  (@{const stream_well_formed} is the existence of such a decomposition). Liveness (``the request is eventually answered'') is not part of C2, and neither is the closing of the connection by the REST layer
  (after @{verbatim \<open>Connection: close\<close>}, an idle timeout, ...).
\<close>

type_synonym rest_layer_contract = \<open>octet list \<Rightarrow> nat \<Rightarrow> bool\<close>

definition rest_layer_any_status :: rest_layer_contract where
  \<open>rest_layer_any_status request status \<longleftrightarrow> True\<close>

definition rest_layer_except_statuses :: \<open>nat set \<Rightarrow> rest_layer_contract\<close> where
  \<open>rest_layer_except_statuses syntax_only_statuses request status \<longleftrightarrow> status \<notin> syntax_only_statuses\<close>

definition well_formed_input_not_rejected_by_syntax ::
  \<open>rest_layer_contract \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel trace \<longleftrightarrow>
    (stream_well_formed cfg sel (received_bytes trace) \<longrightarrow>
      (\<forall>request rest status.
        received_bytes trace = request @ rest \<longrightarrow> complete_request cfg sel request \<longrightarrow>
        first_response_has_status status (sent_bytes trace) \<longrightarrow> rest_layer_status_allowed request status))\<close>

lemma well_formed_input_not_rejected_by_syntax_any_status:
  \<open>well_formed_input_not_rejected_by_syntax rest_layer_any_status cfg sel trace\<close>
  unfolding well_formed_input_not_rejected_by_syntax_def rest_layer_any_status_def by simp

lemma silent_trace_not_rejected_by_syntax:
  assumes \<open>sent_bytes trace = []\<close>
  shows \<open>well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel trace\<close>
  unfolding well_formed_input_not_rejected_by_syntax_def
proof (intro impI allI)
  fix request rest status
  assume \<open>stream_well_formed cfg sel (received_bytes trace)\<close> \<open>received_bytes trace = request @ rest\<close>
    \<open>complete_request cfg sel request\<close>
  assume answered: \<open>first_response_has_status status (sent_bytes trace)\<close>
  have \<open>sent_bytes trace \<noteq> []\<close> by (rule first_response_has_status_nonempty[OF answered])
  with assms have False by simp
  then show \<open>rest_layer_status_allowed request status\<close> by (rule FalseE)
qed

subsection \<open>C3: incomplete input gets no premature response\<close>

text \<open>
  PLAN.md \<section>1, C3: ``if it is @{text stream_incomplete} Elasticsearch does not answer prematurely''; RFC 9112 \<section>8 and ambiguity A-18 (``If the sender closes the connection or the recipient times out
  before the indicated number of octets are received, the recipient MUST consider the message to be incomplete and close the connection'', S9112-6.3-05): an incomplete message is not processed as if it were complete.

  Premature means: before the rest of the message arrived. In a complete (quiescent, finite) trace whose delivered octets are @{text stream_incomplete}, the rest never arrives, so no response octet at all may have
  been sent. This is the statement that justifies the modelling choice of the previous subsection: an incomplete request must not trigger a response, and the quiescent trace shows it by
  the emptiness of @{text sent_bytes}. Note that this also forbids sending the status line (or a @{verbatim \<open>100 Continue\<close>} for @{verbatim \<open>Expect\<close>}, S9110-10.1.1-04,
  when the header section is incomplete; whether a 100 is acceptable once the header section is complete is a separate row of the deferred family).

  A close is not forbidden by C3: the server may drop an incomplete request on a timeout or on the client's disconnect (it is the correct behaviour of S9112-6.3-05).
\<close>

definition incomplete_input_not_answered :: \<open>server_config \<Rightarrow> selection \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>incomplete_input_not_answered cfg sel trace \<longleftrightarrow>
    (stream_incomplete cfg sel (received_bytes trace) \<longrightarrow> sent_bytes trace = [])\<close>

lemma silent_trace_not_answered_prematurely:
  assumes \<open>sent_bytes trace = []\<close>
  shows \<open>incomplete_input_not_answered cfg sel trace\<close>
  unfolding incomplete_input_not_answered_def by (simp add: assms)

subsection \<open>Conformance of a whole behaviour\<close>

text \<open>
  A behaviour (a set of traces with its quiescent traces) conforms to the first target if C1, C2 and C3 hold for every complete trace, for every sequence of client octets.
  The three parts are separate definitions so that a conformance proof (Phase E) can be organised by claim; @{text conforms_first_target} is their conjunction.
  The parameters are those of the stream classes (@{text cfg}, @{text sel}) plus the close policy of C1 (@{text closing_origins}) and the REST-layer contract of C2.
\<close>

definition conforms_C1 :: \<open>connection_behaviour \<Rightarrow> close_origin set \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> bool\<close> where
  \<open>conforms_C1 behaviour closing_origins cfg sel \<longleftrightarrow>
    (\<forall>client_bytes trace. complete_trace behaviour client_bytes trace \<longrightarrow> malformed_input_rejected closing_origins cfg sel trace)\<close>

definition conforms_C2 :: \<open>connection_behaviour \<Rightarrow> rest_layer_contract \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> bool\<close> where
  \<open>conforms_C2 behaviour rest_layer_status_allowed cfg sel \<longleftrightarrow>
    (\<forall>client_bytes trace. complete_trace behaviour client_bytes trace \<longrightarrow>
      well_formed_input_not_rejected_by_syntax rest_layer_status_allowed cfg sel trace)\<close>

definition conforms_C3 :: \<open>connection_behaviour \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> bool\<close> where
  \<open>conforms_C3 behaviour cfg sel \<longleftrightarrow>
    (\<forall>client_bytes trace. complete_trace behaviour client_bytes trace \<longrightarrow> incomplete_input_not_answered cfg sel trace)\<close>

definition conforms_first_target ::
  \<open>connection_behaviour \<Rightarrow> close_origin set \<Rightarrow> rest_layer_contract \<Rightarrow> server_config \<Rightarrow> selection \<Rightarrow> bool\<close> where
  \<open>conforms_first_target behaviour closing_origins rest_layer_status_allowed cfg sel \<longleftrightarrow>
    conforms_C1 behaviour closing_origins cfg sel \<and>
    conforms_C2 behaviour rest_layer_status_allowed cfg sel \<and>
    conforms_C3 behaviour cfg sel\<close>

subsection \<open>Examples: traces that satisfy and violate C1\<close>

text \<open>
  The input is the first example of theory @{text Framing} (``@{verbatim \<open>Host : a\<close>}'': whitespace between a field name and the colon, row R9112-5.1-01, followed by a smuggled second request).
  Under @{const default_config} and @{const enabled_default} it is @{text stream_malformed}; the violated row prescribes status 400 and its close origin is @{const Close_extension}
  (the row says 400, not ``close'': A-12), which is an obligation under @{const closing_default}.
\<close>

definition request_with_space_before_colon :: \<open>octet list\<close> where
  \<open>request_with_space_before_colon =
    ''POST / HTTP/1.1'' @ crlf_s @ ''Host : a'' @ crlf_s @ ''Content-Length: 0'' @ crlf_s @ crlf_s @ smuggled\<close>

definition bad_request_response :: \<open>octet list\<close> where
  \<open>bad_request_response = ''HTTP/1.1 400 Bad Request'' @ crlf_octets @ ''Content-Length: 0'' @ crlf_octets @ crlf_octets\<close>

definition ok_response :: \<open>octet list\<close> where
  \<open>ok_response = ''HTTP/1.1 200 OK'' @ crlf_octets @ ''Content-Length: 0'' @ crlf_octets @ crlf_octets\<close>

lemma request_with_space_before_colon_is_malformed:
  \<open>stream_malformed default_config enabled_default request_with_space_before_colon\<close>
  unfolding request_with_space_before_colon_def by (rule malformed_stream_lexical_examples(1))

lemma space_before_colon_row_in_table:
  \<open>(rq_R9112_5_1_01, Lexical pred_R9112_5_1_01) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma space_before_colon_row_enabled: \<open>enabled_default rq_R9112_5_1_01\<close>
  by (simp add: enabled_default_def rq_R9112_5_1_01_def mkreq_def requirement_template_def)

lemma request_with_space_before_colon_violates_row:
  \<open>fires default_config request_with_space_before_colon (Lexical pred_R9112_5_1_01)\<close>
  unfolding request_with_space_before_colon_def
  by (simp only: fires.simps, eval)

lemma request_with_space_before_colon_prescribes_400:
  \<open>400 \<in> prescribed_statuses default_config enabled_default request_with_space_before_colon\<close>
proof -
  have status: \<open>rq_status rq_R9112_5_1_01 = 400\<close>
    by (simp add: rq_R9112_5_1_01_def mkreq_def requirement_template_def)
  have prescribed: \<open>rq_status rq_R9112_5_1_01 \<in> prescribed_statuses default_config enabled_default request_with_space_before_colon\<close>
    by (rule violated_row_status_is_prescribed[of rq_R9112_5_1_01 "Lexical pred_R9112_5_1_01" enabled_default default_config request_with_space_before_colon], rule space_before_colon_row_in_table, rule space_before_colon_row_enabled,
          rule request_with_space_before_colon_violates_row)
  show ?thesis by (rule prescribed[unfolded status])
qed

lemma request_with_space_before_colon_must_be_closed:
  \<open>close_obligation closing_default default_config enabled_default request_with_space_before_colon\<close>
proof -
  have origin: \<open>rq_close rq_R9112_5_1_01 \<in> closing_default\<close>
    by (simp add: rq_R9112_5_1_01_def mkreq_def requirement_template_def closing_default_def)
  show ?thesis
    by (rule violated_row_close_origin_is_obligation[of rq_R9112_5_1_01 "Lexical pred_R9112_5_1_01" enabled_default default_config request_with_space_before_colon closing_default], rule space_before_colon_row_in_table, rule space_before_colon_row_enabled,
          rule request_with_space_before_colon_violates_row, rule origin)
qed

lemma bad_request_response_has_status: \<open>first_response_has_status 400 bad_request_response\<close>
  unfolding bad_request_response_def by (rule bad_request_response_has_status_400)

text \<open>Satisfying trace: the client sends the request, the server answers 400 and closes the connection.\<close>

definition rejection_and_close_trace :: connection_trace where
  \<open>rejection_and_close_trace =
    [Client_bytes_received request_with_space_before_colon, Server_bytes_sent bad_request_response, Connection_closed_by_server]\<close>

text \<open>Violating traces: the 400 is sent but the connection stays open; or the request is silently ignored.\<close>

definition rejection_without_close_trace :: connection_trace where
  \<open>rejection_without_close_trace =
    [Client_bytes_received request_with_space_before_colon, Server_bytes_sent bad_request_response]\<close>

definition silent_trace :: connection_trace where
  \<open>silent_trace = [Client_bytes_received request_with_space_before_colon]\<close>

lemma example_traces_received_bytes:
  \<open>received_bytes rejection_and_close_trace = request_with_space_before_colon\<close>
  \<open>received_bytes rejection_without_close_trace = request_with_space_before_colon\<close>
  \<open>received_bytes silent_trace = request_with_space_before_colon\<close>
  by (simp_all add: rejection_and_close_trace_def rejection_without_close_trace_def silent_trace_def received_bytes_def)

lemma example_traces_sent_bytes:
  \<open>sent_bytes rejection_and_close_trace = bad_request_response\<close>
  \<open>sent_bytes rejection_without_close_trace = bad_request_response\<close>
  \<open>sent_bytes silent_trace = []\<close>
  by (simp_all add: rejection_and_close_trace_def rejection_without_close_trace_def silent_trace_def sent_bytes_def)

lemma example_rejection_and_close_satisfies_C1:
  \<open>malformed_input_rejected closing_default default_config enabled_default rejection_and_close_trace\<close>
proof (rule malformed_input_rejected_I)
  assume \<open>stream_malformed default_config enabled_default (received_bytes rejection_and_close_trace)\<close>
  have prescribed: \<open>400 \<in> prescribed_statuses default_config enabled_default (received_bytes rejection_and_close_trace)\<close>
    by (simp only: example_traces_received_bytes, rule request_with_space_before_colon_prescribes_400)
  have answered: \<open>first_response_has_status 400 (sent_bytes rejection_and_close_trace)\<close>
    by (simp only: example_traces_sent_bytes, rule bad_request_response_has_status)
  show \<open>\<exists>status \<in> prescribed_statuses default_config enabled_default (received_bytes rejection_and_close_trace).
      first_response_has_status status (sent_bytes rejection_and_close_trace)\<close>
    by (rule bexI[of _ 400], rule answered, rule prescribed)
next
  assume \<open>stream_malformed default_config enabled_default (received_bytes rejection_and_close_trace)\<close>
    \<open>close_obligation closing_default default_config enabled_default (received_bytes rejection_and_close_trace)\<close>
  show \<open>server_closed_connection rejection_and_close_trace\<close>
    by (simp add: server_closed_connection_def rejection_and_close_trace_def)
qed

lemma example_rejection_without_close_violates_C1:
  \<open>\<not> malformed_input_rejected closing_default default_config enabled_default rejection_without_close_trace\<close>
proof
  assume rejected: \<open>malformed_input_rejected closing_default default_config enabled_default rejection_without_close_trace\<close>
  have malformed: \<open>stream_malformed default_config enabled_default (received_bytes rejection_without_close_trace)\<close>
    by (simp only: example_traces_received_bytes, rule request_with_space_before_colon_is_malformed)
  have obligation: \<open>close_obligation closing_default default_config enabled_default (received_bytes rejection_without_close_trace)\<close>
    by (simp only: example_traces_received_bytes, rule request_with_space_before_colon_must_be_closed)
  have closed: \<open>server_closed_connection rejection_without_close_trace\<close>
    by (rule malformed_input_rejected_requires_close[OF rejected malformed obligation])
  from closed show False
    by (simp add: server_closed_connection_def rejection_without_close_trace_def)
qed

lemma example_silent_trace_violates_C1:
  \<open>\<not> malformed_input_rejected closing_default default_config enabled_default silent_trace\<close>
proof
  assume rejected: \<open>malformed_input_rejected closing_default default_config enabled_default silent_trace\<close>
  have malformed: \<open>stream_malformed default_config enabled_default (received_bytes silent_trace)\<close>
    by (simp only: example_traces_received_bytes, rule request_with_space_before_colon_is_malformed)
  have \<open>sent_bytes silent_trace \<noteq> []\<close>
    by (rule malformed_input_rejected_requires_response[OF rejected malformed])
  then show False by (simp add: example_traces_sent_bytes)
qed

text \<open>
  A 2xx answer to the same input is not a status prescribed by the violated row. This is C1's content for the safety form of RFC 9112 \<section>3.2 (S9112-3.2-02, ``a recipient SHOULD NOT attempt to
  autocorrect and then process the request''). The check that 200 is not in @{text prescribed_statuses} would need the evaluation of every row of @{const requirement_table} on the input
  (the table also holds rows that need the decomposition of the request); the example is not formalised.
  What is formalised: the response recogniser reads 200 from an @{text ok_response}, so the two responses are distinguishable.
\<close>

lemma ok_response_has_status_200: \<open>first_response_has_status 200 ok_response\<close>
proof -
  have line_ok: \<open>''HTTP/1.1 200 OK'' \<in> lang status_line\<close>
    by (subst lang_iff_rm, eval)
  have code_ok: \<open>status_code_value (take 3 (drop 9 ''HTTP/1.1 200 OK'')) = 200\<close>
    by eval
  show ?thesis
    unfolding first_response_has_status_def ok_response_def
    by (rule exI[of _ \<open>''HTTP/1.1 200 OK''\<close>], rule exI[of _ \<open>''Content-Length: 0'' @ crlf_octets @ crlf_octets\<close>],
        rule conjI, rule refl, rule conjI, rule line_ok, rule code_ok)
qed

end
