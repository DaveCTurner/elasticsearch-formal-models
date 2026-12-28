theory Elasticsearch_Http_Framing_Lift
  imports Elasticsearch_Http_Header_Accumulation Elasticsearch_Http_Head_Doom "../Requirements/Leniency_Divergence"
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>What this theory states.\<close> For the framing rows R9112-6.3-04 (Transfer-Encoding whose final coding is not chunked) and R9112-6.3-05 (no Transfer-Encoding and an invalid Content-Length)
  of the specification: \<^emph>\<open>whenever the stream is a request that the grammar parses and whose head violates one of the two rows, the decoder emits a failed head, for every way of cutting the stream
  into reads\<close>, and, with the machine of @{text Elasticsearch_Http_Connection_Machine}, every execution answers 400 and closes the connection (C1, rows 6.3-04 and 6.3-05, under the policy ``no leniency'').
  @{text Elasticsearch_Http_Framing_Agreement} proves the same at the level of one decoder step (@{const netty_read_headers_finish}); this theory lifts it through the read loop.

  \<^bold>\<open>Why the lift is not the head lift.\<close> A head defect of @{text Elasticsearch_Http_Head_Phases} is a single line that the validators refuse, so the invariant of the loop
  could say ``the pending header or some remaining line is unacceptable''. A framing defect is a property of the \<^emph>\<open>whole\<close> block of header fields: it is only visible once the last field line has been
  accumulated, at the end of the block. The invariant therefore has to carry the \<^emph>\<open>doom\<close> of the block: the headers so far plus the remaining lines are the fields of a request that violates a framing row.
  The shared argument is the locale @{text es_head_doom} of @{text Elasticsearch_Http_Head_Doom}; this theory instantiates it.

  \<^bold>\<open>Sections.\<close>
  \<^enum> Specification side: @{text es_framing_defect_stream_malformed} (a head-only violation of row 6.3-04 or 6.3-05 by a parsed request makes the stream malformed under @{const no_leniency}, by
    @{text semantic_violation_stream_malformed}), @{text es_framing_defect_row_prescribes_rejection}.
  \<^enum> The doom of a framing defect (@{text es_framing_doom}) and the four obligations of the locale: @{text es_framing_doom_ignores_buffer}, @{text es_framing_doom_kept_by_handle_line},
    @{text es_framing_doom_kept_by_parser_step}, @{text es_framing_doom_at_end_fails} (the end of the block fails, by @{text es_framing_defect_fails_content_length_then_transfer_encoding} applied to the accumulated headers of
    @{text es_header_block_accumulates}); the instance @{text es_framing_doom_is_head_doom}.
  \<^enum> Decoder side, every segmentation: @{text es_decoder_fails_first_head_of_framing_defect}.
  \<^enum> Trace level: @{text es_c1_trace_of_framing_defect} and the headline @{text es_c1_headline_for_framing_defects}.
  \<^enum> Examples run on the machine (the defect is found whatever the read sizes, including one octet per read).

  \<^bold>\<open>Hypotheses.\<close> One predicate, @{text es_framing_lift_hypotheses}: the scope of the bridge (strict line parsing, AF-06 version, positive initial-line limit) and @{text es_framing_hypotheses} (AF-24, strict Content-Length lists,
  RFC 9112 Transfer-Encoding rules). The request line may be arbitrary: the request-line stage either fails (a failed head, which is what C1 needs) or falls through to a fresh message, so no head fix flag is needed
  for this direction. The framing rows do not depend on the HTTP version of the request: the decoder fails for an invalid Content-Length or a final coding other than chunked for every version it parses.

  \<^bold>\<open>Scope: delimited heads.\<close> As in the head lift, the head is CRLF-terminated lines followed by the empty line; ``a request that the grammar parses'' (@{const parses_request}) includes the body, which
  the decoder never reads (it fails first), so any body is covered.
\<close>

definition es_framing_defective_request :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>es_framing_defective_request cfg req = (pred_R9112_6_3_04 cfg req \<or> pred_R9112_6_3_05 cfg req)\<close>

text \<open>
  Row R9112-6.3-02 (@{const pred_R9112_6_3_02}: both Transfer-Encoding and Content-Length) is also a header-phase framing defect for the decoder: under the RFC 9112 rules of the assumed-fixes
  configuration Netty rejects the combination (@{text es_transfer_encoding_with_content_length_decoder_fails}). The doom therefore ranges over the larger predicate
  @{text es_framing_failing_request}; the trace theorems for the default selection keep @{const es_framing_defective_request}, because row 6.3-02 is not in @{const enabled_default}.
\<close>

definition es_framing_failing_request :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>es_framing_failing_request cfg req = (es_framing_defective_request cfg req \<or> pred_R9112_6_3_02 cfg req)\<close>

definition es_framing_lift_hypotheses :: \<open>server_config \<Rightarrow> es_machine_config \<Rightarrow> bool\<close> where
  \<open>es_framing_lift_hypotheses cfg config =
    (es_bridge_scope config \<and> es_framing_hypotheses cfg (es_mc_decoder_variant config) (es_mc_decoder_config config))\<close>

lemma es_framing_lift_hypotheses_assumed_fixes:
  assumes \<open>\<not> CL_list_of_equal_values cfg\<close>
  shows \<open>es_framing_lift_hypotheses cfg es_machine_assumed_fixes\<close>
  using assms es_bridge_scope_assumed_fixes
  by (simp add: es_framing_lift_hypotheses_def es_framing_hypotheses_def es_machine_assumed_fixes_def netty_elasticsearch_decoder_config_def
      netty_default_decoder_config_def netty_variant_assumed_fixes_def)

section \<open>1. Specification side\<close>

lemma es_head_only_pred_R9112_6_3_04: \<open>head_only pred_R9112_6_3_04\<close>
  by (simp add: head_only_def pred_R9112_6_3_04_def chunked_is_final_def field_values_body_update te_codings_body_update)

lemma es_head_only_pred_R9112_6_3_05: \<open>head_only pred_R9112_6_3_05\<close>
  by (simp add: head_only_def pred_R9112_6_3_05_def content_length_valid_def content_length_value_def field_values_body_update)

lemma es_framing_rows_in_table:
  \<open>(rq_R9112_6_3_04, Semantic pred_R9112_6_3_04) \<in> set requirement_table\<close>
  \<open>(rq_R9112_6_3_05, Semantic pred_R9112_6_3_05) \<in> set requirement_table\<close>
  by (simp_all add: requirement_table_def)

text \<open>
  A parsed request has an inert head (no octet of it is touched by a leniency flag: @{text parses_request_inert_head} of @{text Leniency_Divergence}); its head lines are therefore the lines of the
  request, and @{const normalise} does not change the stream.
\<close>

lemma es_parsed_request_head_lines:
  assumes \<open>parses_request raw req\<close>
  shows \<open>\<exists>ls after. head_lines L raw = Some (ls, after) \<and> normalise L raw = raw\<close>
proof -
  from parses_request_inert_head[OF assms] obtain ls where inert: \<open>inert_head ls\<close> and raw: \<open>raw = rendered_head ls @ req_body req\<close> by blast
  show ?thesis using head_lines_inert[OF inert, of L \<open>req_body req\<close>] normalise_inert[OF inert, of L \<open>req_body req\<close>] raw by auto
qed

theorem es_framing_defect_stream_malformed:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>parses_request raw req\<close> \<open>es_framing_defective_request cfg req\<close>
    \<open>sel rq_R9112_6_3_04\<close> \<open>sel rq_R9112_6_3_05\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  from es_parsed_request_head_lines[OF assms(2), of \<open>lenient cfg\<close>]
  obtain ls after where heads: \<open>head_lines (lenient cfg) raw = Some (ls, after)\<close> and norm: \<open>normalise (lenient cfg) raw = raw\<close> by blast
  have no_skip: \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> using assms(1) by (simp add: no_leniency_def)
  have parsed: \<open>parses_request (normalise (lenient cfg) raw) req\<close> using assms(2) norm by simp
  from assms(3) show ?thesis
    unfolding es_framing_defective_request_def
  proof
    assume \<open>pred_R9112_6_3_04 cfg req\<close>
    show ?thesis
      by (rule semantic_violation_stream_malformed[where sel = sel, OF no_skip es_framing_rows_in_table(1) assms(4) es_head_only_pred_R9112_6_3_04 heads parsed]) fact
  next
    assume \<open>pred_R9112_6_3_05 cfg req\<close>
    show ?thesis
      by (rule semantic_violation_stream_malformed[where sel = sel, OF no_skip es_framing_rows_in_table(2) assms(5) es_head_only_pred_R9112_6_3_05 heads parsed]) fact
  qed
qed

theorem es_framing_defect_row_prescribes_rejection:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>parses_request raw req\<close> \<open>es_framing_defective_request cfg req\<close>
    \<open>sel rq_R9112_6_3_04\<close> \<open>sel rq_R9112_6_3_05\<close> \<open>rq_close rq_R9112_6_3_04 \<in> closing_origins\<close> \<open>rq_close rq_R9112_6_3_05 \<in> closing_origins\<close>
  shows \<open>es_row_prescribes_rejection closing_origins cfg sel raw\<close>
proof -
  from es_parsed_request_head_lines[OF assms(2), of \<open>lenient cfg\<close>]
  have norm: \<open>normalise (lenient cfg) raw = raw\<close> by blast
  have parsed: \<open>parses_request (normalise (lenient cfg) raw) req\<close> using assms(2) norm by simp
  from assms(3) show ?thesis
    unfolding es_framing_defective_request_def es_row_prescribes_rejection_def
  proof
    assume \<open>pred_R9112_6_3_04 cfg req\<close>
    then show \<open>\<exists>row check. (row, check) \<in> set requirement_table \<and> sel row \<and> fires cfg raw check \<and> rq_status row = 400 \<and> rq_close row \<in> closing_origins\<close>
      using es_framing_rows_in_table(1) assms(4,6) parsed
      by (intro exI[of _ rq_R9112_6_3_04] exI[of _ \<open>Semantic pred_R9112_6_3_04\<close>])
        (auto simp: rq_R9112_6_3_04_def mkreq_def requirement_template_def)
  next
    assume \<open>pred_R9112_6_3_05 cfg req\<close>
    then show \<open>\<exists>row check. (row, check) \<in> set requirement_table \<and> sel row \<and> fires cfg raw check \<and> rq_status row = 400 \<and> rq_close row \<in> closing_origins\<close>
      using es_framing_rows_in_table(2) assms(5,7) parsed
      by (intro exI[of _ rq_R9112_6_3_05] exI[of _ \<open>Semantic pred_R9112_6_3_05\<close>])
        (auto simp: rq_R9112_6_3_05_def mkreq_def requirement_template_def)
  qed
qed

section \<open>2. The doom of a framing defect\<close>

text \<open>
  \<^bold>\<open>Definition.\<close> The remaining header lines @{text ls} are the lines of the last fields of a request that violates a framing row, the headers collected so far (the message headers and the pending
  header) are exactly the earlier fields, and the pending header passes the validators. At the end of the block the decoder then holds the headers of the whole request.
\<close>

definition es_framing_doom :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> netty_decoder_state \<Rightarrow> int list list \<Rightarrow> bool\<close> where
  \<open>es_framing_doom cfg req st ls =
    (netty_ds_message st \<noteq> None \<and> es_pending_valid st \<and> es_framing_failing_request cfg req \<and>
     (\<exists>earlier later_lines later_fields. req_fields req = earlier @ later_fields \<and> list_all2 parses_field_line later_lines later_fields \<and>
        ls = map netty_bytes_of_string later_lines \<and> es_headers_so_far st = es_headers_of_fields earlier))\<close>

lemma es_framing_doom_ignores_buffer:
  \<open>es_framing_doom cfg req (st\<lparr> netty_ds_buffer := new_buffer \<rparr>) ls = es_framing_doom cfg req st ls\<close>
  by (cases \<open>netty_ds_name st\<close>) (simp_all add: es_framing_doom_def es_pending_valid_def es_headers_so_far_def es_pending_header_def netty_ds_headers_def)

text \<open>The doom unfolded, as an elimination rule (a single \<open>blast\<close> over this definition is slow).\<close>

lemma es_framing_doom_E:
  assumes \<open>es_framing_doom cfg req st ls\<close>
  obtains earlier later_lines later_fields where
    \<open>es_framing_failing_request cfg req\<close> \<open>netty_ds_message st \<noteq> None\<close> \<open>es_pending_valid st\<close>
    \<open>req_fields req = earlier @ later_fields\<close> \<open>list_all2 parses_field_line later_lines later_fields\<close>
    \<open>ls = map netty_bytes_of_string later_lines\<close> \<open>es_headers_so_far st = es_headers_of_fields earlier\<close>
  using assms unfolding es_framing_doom_def by (elim conjE exE) (rule that; assumption)

lemma es_header_parser_step_keeps_message: \<open>netty_header_parser_step config st = (st2, outcome) \<Longrightarrow> netty_ds_message st2 = netty_ds_message st\<close>
  by (auto simp: netty_header_parser_step_def Let_def)

lemma es_framing_doom_kept_by_parser_step:
  assumes \<open>netty_header_parser_step config st = (st2, outcome)\<close> \<open>es_framing_doom cfg req st ls\<close>
  shows \<open>es_framing_doom cfg req st2 ls\<close>
proof -
  from es_header_parser_step_keeps_name_and_value[OF assms(1)]
  have name: \<open>netty_ds_name st2 = netty_ds_name st\<close> and pending_value: \<open>netty_ds_value st2 = netty_ds_value st\<close> by simp_all
  note message = es_header_parser_step_keeps_message[OF assms(1)]
  show ?thesis
    using assms(2)
    by (cases \<open>netty_ds_name st\<close>) (simp_all add: message name pending_value es_framing_doom_def es_pending_valid_def es_headers_so_far_def es_pending_header_def netty_ds_headers_def)
qed

lemma es_framing_doom_kept_by_handle_line:
  assumes \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close> \<open>es_framing_doom cfg req st (line # ls)\<close>
  shows \<open>es_framing_doom cfg req st1 ls\<close>
proof -
  from assms(2) obtain earlier later_lines later_fields where
    defective: \<open>es_framing_failing_request cfg req\<close> and message: \<open>netty_ds_message st \<noteq> None\<close> and valid: \<open>es_pending_valid st\<close> and
    fields: \<open>req_fields req = earlier @ later_fields\<close> and lines: \<open>list_all2 parses_field_line later_lines later_fields\<close> and
    shape: \<open>line # ls = map netty_bytes_of_string later_lines\<close> and so_far: \<open>es_headers_so_far st = es_headers_of_fields earlier\<close>
    by (rule es_framing_doom_E)
  from shape obtain first_line other_lines where later: \<open>later_lines = first_line # other_lines\<close> \<open>line = netty_bytes_of_string first_line\<close>
    \<open>ls = map netty_bytes_of_string other_lines\<close> by (cases later_lines) auto
  from lines later(1) obtain first_field other_fields where later_fields: \<open>later_fields = first_field # other_fields\<close>
    \<open>parses_field_line first_line first_field\<close> \<open>list_all2 parses_field_line other_lines other_fields\<close> by (auto simp: list_all2_Cons1)
  obtain n v where first_field: \<open>first_field = (n, v)\<close> by (cases first_field)
  from es_handle_line_accumulates[of first_line n v st variant] later_fields(2) first_field message valid
  obtain st2 where ok: \<open>netty_read_headers_handle_line_checked variant st (netty_bytes_of_string first_line) = Netty_st_ok st2\<close>
    and accumulated: \<open>es_headers_so_far st2 = es_headers_so_far st @ [(map netty_byte_of_octet n, v)]\<close> \<open>es_pending_valid st2\<close> \<open>netty_ds_message st2 \<noteq> None\<close> by blast
  have same: \<open>st2 = st1\<close> using ok assms(1) later(2) by simp
  have \<open>req_fields req = (earlier @ [first_field]) @ other_fields\<close> using fields later_fields(1) by simp
  moreover have \<open>es_headers_so_far st1 = es_headers_of_fields (earlier @ [first_field])\<close>
    using accumulated same so_far first_field by (simp add: es_headers_of_fields_def)
  ultimately have \<open>req_fields req = (earlier @ [first_field]) @ other_fields \<and> es_headers_so_far st1 = es_headers_of_fields (earlier @ [first_field])\<close> by simp
  moreover have \<open>netty_ds_message st1 \<noteq> None\<close> \<open>es_pending_valid st1\<close> using accumulated same by simp_all
  ultimately show ?thesis
    unfolding es_framing_doom_def
    by (intro conjI exI[of _ \<open>earlier @ [first_field]\<close>] exI[of _ other_lines] exI[of _ other_fields]) (use defective later(3) later_fields(3) in simp_all)
qed

text \<open>
  \<^bold>\<open>The end of the block fails.\<close> With no line left, the decoder holds all the fields of the request, and the Content-Length and Transfer-Encoding steps of @{const netty_read_headers_finish}
  fail (@{text es_framing_defect_fails_content_length_then_transfer_encoding}); the Host check that runs before them may also fail, which is a failure as well.
\<close>

lemma es_framing_doom_at_end_fails:
  assumes \<open>es_framing_hypotheses cfg variant config\<close> \<open>es_framing_doom cfg req st []\<close>
  shows \<open>\<exists>st1 exception. netty_read_headers_finish variant config st = Netty_st_fails st1 exception \<and> es_message_line st1 = es_message_line st\<close>
proof -
  from assms(2) obtain earlier later_lines later_fields where
    defective: \<open>es_framing_failing_request cfg req\<close> and message: \<open>netty_ds_message st \<noteq> None\<close> and valid: \<open>es_pending_valid st\<close> and
    fields: \<open>req_fields req = earlier @ later_fields\<close> and lines: \<open>list_all2 parses_field_line later_lines later_fields\<close> and
    shape: \<open>[] = map netty_bytes_of_string later_lines\<close> and so_far: \<open>es_headers_so_far st = es_headers_of_fields earlier\<close>
    by (rule es_framing_doom_E)
  from shape have \<open>later_lines = []\<close> by simp
  with lines have \<open>later_fields = []\<close> by simp
  with fields so_far have all_fields: \<open>es_headers_so_far st = es_headers_of_fields (req_fields req)\<close> by simp
  from es_add_pending_header_of_valid[OF valid message]
  obtain st1 where pending: \<open>netty_add_pending_header st = Netty_st_ok st1\<close> \<open>netty_ds_headers st1 = es_headers_so_far st\<close> by blast
  let ?st1 = \<open>st1\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  have headers: \<open>netty_ds_headers ?st1 = es_headers_of_fields (req_fields req)\<close> using pending(2) all_fields by (simp add: netty_ds_headers_def)
  have fails: \<open>\<exists>st3 exception. netty_read_headers_finish variant config st = Netty_st_fails st3 exception\<close>
  proof (cases \<open>netty_check_host_header_assumed_fix_af_04 variant ?st1\<close>)
    case (Netty_st_fails st2 exception)
    then show ?thesis using pending(1) by (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  next
    case (Netty_st_ok st2)
    then have st2: \<open>st2 = ?st1\<close> by (auto simp: netty_check_host_header_assumed_fix_af_04_def Let_def split: option.splits if_splits)
    from defective have \<open>\<exists>st3 exception. netty_st_bind (netty_read_headers_content_length variant config st2) (netty_read_headers_transfer_encoding variant config) = Netty_st_fails st3 exception\<close>
      unfolding es_framing_failing_request_def
    proof
      assume \<open>es_framing_defective_request cfg req\<close>
      from es_framing_defect_fails_content_length_then_transfer_encoding[OF assms(1), of st2 req]
        headers es_get_all_content_length es_get_all_transfer_encoding this st2
      show \<open>\<exists>st3 exception. netty_st_bind (netty_read_headers_content_length variant config st2) (netty_read_headers_transfer_encoding variant config) = Netty_st_fails st3 exception\<close>
        by (auto simp: es_framing_defective_request_def)
    next
      assume \<open>pred_R9112_6_3_02 cfg req\<close>
      from es_transfer_encoding_with_content_length_fails_content_length_then_transfer_encoding[OF assms(1), of st2 req]
        headers es_get_all_content_length es_get_all_transfer_encoding this st2
      show \<open>\<exists>st3 exception. netty_st_bind (netty_read_headers_content_length variant config st2) (netty_read_headers_transfer_encoding variant config) = Netty_st_fails st3 exception\<close>
        by simp
    qed
    then obtain st3 exception where \<open>netty_st_bind (netty_read_headers_content_length variant config st2) (netty_read_headers_transfer_encoding variant config) = Netty_st_fails st3 exception\<close> by blast
    then show ?thesis using pending(1) Netty_st_ok by (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  qed
  then obtain st3 exception where \<open>netty_read_headers_finish variant config st = Netty_st_fails st3 exception\<close> by blast
  then show ?thesis using es_finish_keeps_message_line by blast
qed

lemma es_framing_doom_is_head_doom:
  assumes \<open>es_framing_hypotheses cfg variant config\<close>
  shows \<open>es_head_doom variant config (es_framing_doom cfg req)\<close>
proof unfold_locales
  fix st new_buffer ls
  show \<open>es_framing_doom cfg req (st\<lparr> netty_ds_buffer := new_buffer \<rparr>) ls = es_framing_doom cfg req st ls\<close> by (rule es_framing_doom_ignores_buffer)
next
  fix st line st1 ls
  assume \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close> \<open>es_framing_doom cfg req st (line # ls)\<close>
  then show \<open>es_framing_doom cfg req st1 ls\<close> by (rule es_framing_doom_kept_by_handle_line)
next
  fix st st2 outcome ls
  assume \<open>netty_header_parser_step config st = (st2, outcome)\<close> \<open>es_framing_doom cfg req st ls\<close>
  then show \<open>es_framing_doom cfg req st2 ls\<close> by (rule es_framing_doom_kept_by_parser_step)
next
  fix st
  assume \<open>es_framing_doom cfg req st []\<close>
  then show \<open>\<exists>st1 exception. netty_read_headers_finish variant config st = Netty_st_fails st1 exception \<and> es_message_line st1 = es_message_line st\<close>
    by (rule es_framing_doom_at_end_fails[OF assms])
qed

section \<open>3. Decoder side, every segmentation\<close>

lemma es_parses_field_line_clean:
  assumes \<open>parses_field_line line name_value\<close>
  shows \<open>line \<noteq> [] \<and> lf_octet \<notin> set line\<close>
proof -
  obtain name field_val where nv: \<open>name_value = (name, field_val)\<close> by (cases name_value)
  from assms nv obtain ows1 ows2 where
    p: \<open>name \<in> lang field_name\<close> \<open>field_val \<in> lang field_value\<close> \<open>ows1 \<in> lang OWS\<close> \<open>ows2 \<in> lang OWS\<close> \<open>line = name @ colon_octet # ows1 @ field_val @ ows2\<close>
    by (auto elim: parses_field_line_E)
  have name_plain: \<open>\<forall>c \<in> set name. \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
    using octets_satisfy_lang[OF token_octets_plain] p(1) unfolding field_name_def by blast
  have ows1_ok: \<open>\<forall>c \<in> set ows1. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close> using octets_satisfy_lang[OF OWS_octets_value p(3)] by blast
  have ows2_ok: \<open>\<forall>c \<in> set ows2. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close> using octets_satisfy_lang[OF OWS_octets_value p(4)] by blast
  have value_ok: \<open>\<forall>c \<in> set field_val. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close> using octets_satisfy_lang[OF field_value_octets_value p(2)] by blast
  have \<open>lf_octet \<notin> set name\<close> \<open>lf_octet \<notin> set ows1\<close> \<open>lf_octet \<notin> set ows2\<close> \<open>lf_octet \<notin> set field_val\<close>
    using name_plain ows1_ok ows2_ok value_ok by (metis)+
  moreover have \<open>colon_octet \<noteq> lf_octet\<close> by simp
  ultimately have \<open>lf_octet \<notin> set line\<close> unfolding p(5) by simp
  then show ?thesis using p(5) by auto
qed

lemma es_parsed_lines_clean:
  assumes \<open>list_all2 parses_field_line lines field_pairs\<close>
  shows \<open>\<forall>header_line \<in> set (map netty_bytes_of_string lines). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
  using assms
proof (induction rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons line lines field field_pairs)
  from es_parses_field_line_clean[OF Cons.hyps(1)]
  show ?case
    using Cons.IH by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
qed

text \<open>
  The request line of a parsed request starts with a method octet, which is neither CR nor LF (a token octet), and has no LF, so the skip state does not treat it as a leading line terminator.
\<close>

lemma es_parsed_request_line_plain_start:
  assumes \<open>parses_request raw req\<close>
  shows \<open>(req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) \<noteq> [] \<and> hd (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) \<noteq> cr_octet \<and>
    lf_octet \<notin> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close>
proof -
  from assms have m: \<open>req_method req \<in> lang method\<close> and t: \<open>req_target req \<in> lang request_target\<close> and v: \<open>req_version req \<in> lang HTTP_version\<close>
    unfolding parses_request_def by blast+
  have m_plain: \<open>\<forall>c \<in> set (req_method req). \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
    using octets_satisfy_lang[OF token_octets_plain] m unfolding method_def by blast
  have m_ne: \<open>req_method req \<noteq> []\<close> using m token_not_empty unfolding method_def by auto
  have cr_ws: \<open>is_ws_sep cr_octet\<close> by (simp add: is_ws_sep_def)
  obtain c cs where \<open>req_method req = c # cs\<close> using m_ne by (cases \<open>req_method req\<close>) auto
  then show ?thesis using m_plain cr_ws request_line_contains_no_lf[OF m t v] by auto
qed

theorem es_decoder_fails_first_head_of_framing_failure:
  assumes \<open>es_framing_lift_hypotheses cfg config\<close> \<open>parses_request raw req\<close> \<open>es_framing_failing_request cfg req\<close>
  shows \<open>es_decoder_fails_first_head config raw\<close>
proof -
  from assms(1) have scope: \<open>es_bridge_scope config\<close> and framing: \<open>es_framing_hypotheses cfg (es_mc_decoder_variant config) (es_mc_decoder_config config)\<close>
    by (simp_all add: es_framing_lift_hypotheses_def)
  from scope have strict: \<open>netty_default_strict_crlf_check (es_mc_decoder_config config) = Some Invalid_line_separator_exception\<close>
    and af06: \<open>netty_fix_http_version (es_mc_decoder_variant config)\<close> and positive: \<open>0 < netty_config_max_initial_line_length (es_mc_decoder_config config)\<close>
    by (simp_all add: es_bridge_scope_def netty_default_strict_crlf_check_def)
  interpret doom: es_head_doom \<open>es_mc_decoder_variant config\<close> \<open>es_mc_decoder_config config\<close> \<open>es_framing_doom cfg req\<close>
    by (rule es_framing_doom_is_head_doom[OF framing])
  from assms(2) obtain field_lines where
    fields: \<open>list_all2 parses_field_line field_lines (req_fields req)\<close> and
    raw: \<open>raw = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ crlf_octets @ es_crlf_lines field_lines @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def es_crlf_lines_def by auto
  let ?first_line = \<open>req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req\<close>
  let ?rest = \<open>es_crlf_lines field_lines @ crlf_octets @ req_body req\<close>
  from es_parsed_request_line_plain_start[OF assms(2)]
  have ne: \<open>?first_line \<noteq> []\<close> and not_cr: \<open>hd ?first_line \<noteq> cr_octet\<close> and no_lf: \<open>lf_octet \<notin> set ?first_line\<close> by simp_all
  let ?bytes = netty_bytes_of_string
  let ?initial = \<open>netty_initial_decoder_state (es_mc_decoder_variant config) (es_mc_decoder_config config)\<close>
  have raw_bytes: \<open>?bytes raw = ?bytes ?first_line @ 13 # 10 # ?bytes ?rest\<close> using raw by (simp add: netty_bytes_of_string_def es_netty_byte_of_crlf)
  have rest_bytes: \<open>?bytes ?rest = es_encode_header_lines (map ?bytes field_lines) @ 13 # 10 # ?bytes (req_body req)\<close>
    using es_encode_header_lines_of_octets[of field_lines] by (simp add: netty_bytes_of_string_def es_netty_byte_of_crlf)
  have hd_ok: \<open>hd (?bytes ?first_line) \<noteq> 13\<close> \<open>hd (?bytes ?first_line) \<noteq> 10\<close>
  proof -
    have hd: \<open>hd (?bytes ?first_line) = netty_byte_of_octet (hd ?first_line)\<close> unfolding netty_bytes_of_string_def by (rule hd_map[OF ne])
    moreover have \<open>hd ?first_line \<noteq> lf_octet\<close> using no_lf hd_in_set[OF ne] by metis
    ultimately show \<open>hd (?bytes ?first_line) \<noteq> 13\<close> \<open>hd (?bytes ?first_line) \<noteq> 10\<close> using not_cr by (auto simp: es_netty_byte_cr es_netty_byte_lf)
  qed
  have no_lf_bytes: \<open>10 \<notin> set (?bytes ?first_line)\<close> using no_lf by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
  have doomed: \<open>doom.es_hd_head_doomed (?bytes ?first_line) (?bytes ?rest)\<close>
    unfolding doom.es_hd_head_doomed_def
    using rest_bytes es_parsed_lines_clean[OF fields] assms(3)
    by (intro disjI2 exI[of _ \<open>map ?bytes field_lines\<close>] exI[of _ \<open>?bytes (req_body req)\<close>] conjI allI impI)
      (auto simp: es_framing_doom_def es_pending_valid_def es_headers_so_far_def es_pending_header_def es_headers_of_fields_def doom.es_hd_fresh_def netty_ds_headers_def
        intro!: exI[of _ \<open>[]\<close>] exI[of _ field_lines] exI[of _ \<open>req_fields req\<close>] fields)
  have \<open>\<exists>obj rest'. snd (es_decoder_reads config pieces) = obj # rest' \<and> es_object_answerable_failed_head obj\<close> if pieces: \<open>concat pieces = raw\<close> for pieces
  proof -
    have phase: \<open>doom.es_hd_head_phase ?initial (?bytes (concat pieces)) (?bytes ?first_line) (?bytes ?rest)\<close>
      unfolding doom.es_hd_head_phase_def doom.es_hd_initial_phase_def
      using pieces raw_bytes ne hd_ok no_lf_bytes positive doomed
      by (auto simp: netty_initial_decoder_state_def netty_bytes_of_string_def)
    show ?thesis
      using doom.es_hd_read_all_in_head_phase[OF phase _ strict af06] by (simp add: es_decoder_reads_def netty_initial_decoder_state_def)
  qed
  moreover have \<open>raw \<noteq> []\<close> using raw ne by simp
  ultimately show ?thesis by (simp add: es_decoder_fails_first_head_def)
qed

theorem es_decoder_fails_first_head_of_framing_defect:
  assumes \<open>es_framing_lift_hypotheses cfg config\<close> \<open>parses_request raw req\<close> \<open>es_framing_defective_request cfg req\<close>
  shows \<open>es_decoder_fails_first_head config raw\<close>
  using assms es_decoder_fails_first_head_of_framing_failure by (simp add: es_framing_failing_request_def)

section \<open>4. Trace level\<close>

lemma es_head_only_pred_R9112_6_3_02: \<open>head_only pred_R9112_6_3_02\<close>
  by (simp add: head_only_def pred_R9112_6_3_02_def field_values_body_update)

lemma es_framing_row_02_in_table: \<open>(rq_R9112_6_3_02, Semantic pred_R9112_6_3_02) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

text \<open>
  Row R9112-6.3-02 is OUGHT with a close of origin @{text Close_extension}: a selection that enables it and a closing-origin set that contains that origin gets the same result.
  The default selection and @{const closing_default} do not, so there is no headline for it.
\<close>

theorem es_c1_trace_of_transfer_encoding_with_content_length:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_framing_lift_hypotheses cfg config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_6_3_02\<close> \<open>rq_close rq_R9112_6_3_02 \<in> closing_origins\<close>
    \<open>parses_request (received_bytes trace) req\<close> \<open>pred_R9112_6_3_02 cfg req\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof -
  let ?raw = \<open>received_bytes trace\<close>
  from es_parsed_request_head_lines[OF assms(7), of \<open>lenient cfg\<close>]
  have norm: \<open>normalise (lenient cfg) ?raw = ?raw\<close> by blast
  have parsed: \<open>parses_request (normalise (lenient cfg) ?raw) req\<close> using assms(7) norm by simp
  have rejects: \<open>es_row_prescribes_rejection closing_origins cfg sel ?raw\<close>
    unfolding es_row_prescribes_rejection_def
    using es_framing_row_02_in_table assms(5,6,8) parsed
    by (intro exI[of _ rq_R9112_6_3_02] exI[of _ \<open>Semantic pred_R9112_6_3_02\<close>])
      (auto simp: rq_R9112_6_3_02_def mkreq_def requirement_template_def)
  have decoder: \<open>es_decoder_fails_first_head config ?raw\<close>
    by (rule es_decoder_fails_first_head_of_framing_failure[OF assms(3,7)]) (simp add: es_framing_failing_request_def assms(8))
  show ?thesis by (rule es_c1_trace_of_violated_row[OF assms(1,2) rejects decoder])
qed

theorem es_c1_trace_of_framing_defect:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_framing_lift_hypotheses cfg config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_6_3_04\<close> \<open>sel rq_R9112_6_3_05\<close> \<open>rq_close rq_R9112_6_3_04 \<in> closing_origins\<close> \<open>rq_close rq_R9112_6_3_05 \<in> closing_origins\<close>
    \<open>parses_request (received_bytes trace) req\<close> \<open>es_framing_defective_request cfg req\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  by (rule es_c1_trace_of_violated_row[OF assms(1,2)])
    (use es_framing_defect_row_prescribes_rejection[OF assms(4,9,10,5,6,7,8)] es_decoder_fails_first_head_of_framing_defect[OF assms(3,9,10)] in simp_all)

text \<open>
  \<^bold>\<open>Headline.\<close> Default selection, default closing origins (@{const closing_default}), the policy ``no leniency'' and the strict reading of Content-Length lists:
  every execution of the assumed-fixes machine whose input is a parsed request with an invalid framing (R9112-6.3-04, R9112-6.3-05) answers 400 and closes the connection.
\<close>

theorem es_c1_headline_for_framing_defects:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>lenient cfg = no_leniency\<close> \<open>\<not> CL_list_of_equal_values cfg\<close>
    \<open>parses_request (received_bytes trace) req\<close> \<open>es_framing_defective_request cfg req\<close>
  shows \<open>malformed_input_rejected closing_default cfg enabled_default trace\<close>
proof (rule es_c1_trace_of_framing_defect[OF assms(1) _ es_framing_lift_hypotheses_assumed_fixes[OF assms(3)] assms(2) _ _ _ _ assms(4,5)])
  show \<open>es_mc_pipeline_variant es_machine_assumed_fixes = es_variant_assumed_fixes\<close> by (simp add: es_machine_assumed_fixes_def)
  show \<open>enabled_default rq_R9112_6_3_04\<close> \<open>enabled_default rq_R9112_6_3_05\<close>
    by (simp_all add: enabled_default_def rq_R9112_6_3_04_def rq_R9112_6_3_05_def mkreq_def requirement_template_def)
  show \<open>rq_close rq_R9112_6_3_04 \<in> closing_default\<close> \<open>rq_close rq_R9112_6_3_05 \<in> closing_default\<close>
    by (simp_all add: rq_R9112_6_3_04_def rq_R9112_6_3_05_def mkreq_def requirement_template_def closing_default_def)
qed

section \<open>5. Examples on the machine\<close>

text \<open>
  The assumed-fixes machine answers each framing defect with 400 and a close, whether the head arrives in one read, in two reads cut in the middle of the head, or one octet per read.
  The examples stop at the empty line that ends the head: the machine's run function refuses client bytes after the close, which is the behaviour of a closed channel.
  The as-shipped decoder, in contrast, does not reject some of these (see @{text Elasticsearch_Http_Framing_Agreement}).
\<close>

abbreviation es_ex_head_with :: \<open>string \<Rightarrow> string\<close> where
  \<open>es_ex_head_with extra_lines \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ extra_lines @ netty_ex_crlf\<close>

abbreviation es_ex_answered_400_and_closed :: \<open>string list \<Rightarrow> bool\<close> where
  \<open>es_ex_answered_400_and_closed segments \<equiv>
    (case es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments segments) of
       Some trace \<Rightarrow> drop (length trace - 2) trace =
         [Server_bytes_sent (es_machine_ex_response_line 400 ''Bad Request'' @ es_render_connection_close_header @ crlf_octets), Connection_closed_by_server]
     | None \<Rightarrow> False)\<close>

abbreviation es_ex_one_octet_per_read :: \<open>string \<Rightarrow> string list\<close> where
  \<open>es_ex_one_octet_per_read s \<equiv> map (\<lambda>c. [c]) s\<close>

abbreviation es_ex_cut_in_the_middle :: \<open>string \<Rightarrow> string list\<close> where
  \<open>es_ex_cut_in_the_middle s \<equiv> [take 40 s, drop 40 s]\<close>

lemma
  \<open>es_ex_answered_400_and_closed [es_ex_head_with (''Content-Length: 5,5'' @ netty_ex_crlf)]\<close>
  \<open>es_ex_answered_400_and_closed (es_ex_cut_in_the_middle (es_ex_head_with (''Content-Length: 5,5'' @ netty_ex_crlf)))\<close>
  \<open>es_ex_answered_400_and_closed (es_ex_one_octet_per_read (es_ex_head_with (''Content-Length: 5,5'' @ netty_ex_crlf)))\<close>
  \<open>es_ex_answered_400_and_closed [es_ex_head_with (''Transfer-Encoding: chunked, gzip'' @ netty_ex_crlf)]\<close>
  \<open>es_ex_answered_400_and_closed (es_ex_one_octet_per_read (es_ex_head_with (''Transfer-Encoding: chunked, gzip'' @ netty_ex_crlf)))\<close>
  \<open>es_ex_answered_400_and_closed (es_ex_cut_in_the_middle (es_ex_head_with (''Content-Length: 5'' @ netty_ex_crlf @ ''Content-Length: 6'' @ netty_ex_crlf)))\<close>
  \<open>es_ex_answered_400_and_closed [es_ex_head_with (''Transfer-Encoding: chunked'' @ netty_ex_crlf @ ''Content-Length: 5'' @ netty_ex_crlf)]\<close>
  \<open>es_ex_answered_400_and_closed (es_ex_one_octet_per_read (es_ex_head_with (''Content-Length: 5'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf)))\<close>
  by eval+

text \<open>
  HTTP/1.0 with Transfer-Encoding (R9112-6.1-14 says the framing is faulty) is rejected as well: the answer is a 400 in the HTTP/1.0 dialect and the connection is closed.
  The specification has no rejection row for it, so this is a decoder-level fact only.
\<close>

lemma
  \<open>(case es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [''POST / HTTP/1.0'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf]) of
      Some trace \<Rightarrow> last trace = Connection_closed_by_server \<and>
        (case last (butlast trace) of Server_bytes_sent bytes \<Rightarrow> take 12 bytes = ''HTTP/1.0 400'' | _ \<Rightarrow> False)
    | None \<Rightarrow> False)\<close>
  by eval

end
