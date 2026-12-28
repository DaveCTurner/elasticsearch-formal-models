theory Elasticsearch_Http_Conformance_C1_Rows
  imports Elasticsearch_Http_Head_Characterisation
begin

section \<open>Overview\<close>

text \<open>
  The per-row statements of claim C1, as corollaries of the characterisation of @{text Elasticsearch_Http_Head_Characterisation}. There is no ``clean head'' scope: a row is handled by
  showing that the construct it forbids makes the stream a \<^emph>\<open>delimited head defect\<close> (@{const es_delimited_head_defect}), and the characterisation does the rest
  (the decoder with the assumed fixes fails the first head, for arbitrary bytes and every cutting into reads).

  \<^bold>\<open>Layers.\<close>
  \<^enum> Section 1, the generic step: a selected row that fires on a delimited head defect gives @{const malformed_input_rejected}
    (@{text es_c1_trace_of_row_on_delimited_head_defect}); the Grammar row R9112-2.2-10 needs no firing hypothesis (@{text es_delimited_head_defect_fires_grammar_row}).
  \<^enum> Section 2, header lines: the construct is a line outside @{const parses_field_line} (ABNF @{text \<open>field-line = field-name ":" OWS field-fvalue OWS\<close>}):
    whitespace before the colon (R9112-5.1-01), a control character in the value (R9110-5.5-04, including a bare CR, R9112-2.2-04), an obs-fold line (R9112-5.2-02).
  \<^enum> Section 3, request lines: the construct is a line outside the grammar (@{const es_request_line_in_grammar}, ABNF @{text \<open>request-line = method SP request-target SP HTTP-version\<close>}):
    a word outside its nonterminal (method, request-target, HTTP-version, R9112-2.2-10), the HTTP/0.9 line (R9112-C.1-01), a bare CR (R9112-2.2-04).
  \<^enum> Section 4, the specialisations to the assumed-fixes machine.

  \<^bold>\<open>Hypotheses.\<close> Each corollary has the hypotheses of the characterisation (@{const es_head_characterisation_hypotheses}: configuration and AF-03/06/20/21/22), the policy ``strict parser''
  (@{const no_leniency}), the selection of the row and the closing origin of the row. A row with its own lexical predicate (5.1-01, 5.5-04, 2.2-04, 5.2-02, C.1-01) additionally takes ``the row fires on the
  stream'' (@{text \<open>fires cfg raw (Lexical pred)\<close>}) as a hypothesis: the C1 premise is that the stream is malformed \<^emph>\<open>in the sense of the selected rows\<close>, and the characterisation does not depend on which
  row says so. Under the default selection the Grammar row fires on every delimited defect, so the headline @{text es_c1_headline_for_delimited_head_defects} needs no such hypothesis.
  The delimited shape (@{text es_delimited_head}) is the head of the characterisation: a request line without LF, CRLF, header lines without LF and not empty, each followed by CRLF, and the empty line.
\<close>

section \<open>1. The generic step\<close>

definition es_delimited_head :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>es_delimited_head raw first_line block tail =
    (raw = first_line @ crlf_octets @ es_crlf_lines block @ crlf_octets @ tail \<and> lf_octet \<notin> set first_line \<and>
     (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line))\<close>

lemma es_delimited_head_defect_of_bad_request_line:
  assumes \<open>raw = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close> \<open>\<not> es_request_line_in_grammar first_line\<close>
  shows \<open>es_delimited_head_defect raw\<close>
  using assms unfolding es_delimited_head_defect_def by blast

lemma es_delimited_head_defect_of_bad_header_line:
  assumes \<open>es_delimited_head raw first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>\<And>name_value. \<not> parses_field_line header_line name_value\<close>
  shows \<open>es_delimited_head_defect raw\<close>
proof -
  from assms(1) have raw: \<open>raw = first_line @ crlf_octets @ es_crlf_lines block @ crlf_octets @ tail\<close> \<open>lf_octet \<notin> set first_line\<close>
    \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close> by (simp_all add: es_delimited_head_def)
  have \<open>es_header_block_defect (es_crlf_lines block @ crlf_octets @ tail)\<close>
    unfolding es_header_block_defect_def using raw(3) assms(2,3) by blast
  with raw(1,2) show ?thesis unfolding es_delimited_head_defect_def by blast
qed

theorem es_c1_trace_of_row_on_delimited_head_defect:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>(row, check) \<in> set requirement_table\<close> \<open>sel row\<close> \<open>fires cfg (received_bytes trace) check\<close> \<open>rq_status row = 400\<close> \<open>rq_close row \<in> closing_origins\<close>
    \<open>es_delimited_head_defect (received_bytes trace)\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof (rule es_c1_trace_of_violated_row[OF assms(1,2)])
  show \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close>
    unfolding es_row_prescribes_rejection_def using assms(4,5,6,7,8) by blast
  show \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
    by (rule es_decoder_fails_first_head_of_delimited_head_defect[OF assms(3,9)])
qed

lemma es_row_5_1_01_in_table: \<open>(rq_R9112_5_1_01, Lexical pred_R9112_5_1_01) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma es_row_5_5_04_in_table: \<open>(rq_R9110_5_5_04, Lexical pred_R9110_5_5_04) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma es_row_2_2_04_in_table: \<open>(rq_R9112_2_2_04, Lexical pred_R9112_2_2_04) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma es_row_5_2_02_in_table: \<open>(rq_R9112_5_2_02, Lexical pred_R9112_5_2_02) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma es_row_c_1_01_in_table: \<open>(rq_R9112_C_1_01, Lexical pred_R9112_C_1_01) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma es_row_statuses_are_400:
  \<open>rq_status rq_R9112_5_1_01 = 400\<close> \<open>rq_status rq_R9110_5_5_04 = 400\<close> \<open>rq_status rq_R9112_2_2_04 = 400\<close> \<open>rq_status rq_R9112_5_2_02 = 400\<close>
  \<open>rq_status rq_R9112_C_1_01 = 400\<close> \<open>rq_status rq_R9112_2_2_10 = 400\<close>
  by (simp_all add: rq_R9112_5_1_01_def rq_R9110_5_5_04_def rq_R9112_2_2_04_def rq_R9112_5_2_02_def rq_R9112_C_1_01_def rq_R9112_2_2_10_def mkreq_def requirement_template_def)

section \<open>2. Header lines outside the grammar\<close>

definition es_control_value_octet :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>es_control_value_octet c = (\<not> es_value_octet c)\<close>

lemma es_ows_octet_not_token_char: \<open>ows_octet c \<Longrightarrow> \<not> netty_is_valid_token_char (netty_byte_of_octet c)\<close>
proof -
  have \<open>\<forall>c::octet. ows_octet c \<longrightarrow> \<not> netty_is_valid_token_char (netty_byte_of_octet c)\<close> unfolding ows_octet_def by eval
  then show \<open>ows_octet c \<Longrightarrow> ?thesis\<close> by blast
qed

lemma es_ows_octet_not_control: \<open>ows_octet c \<Longrightarrow> \<not> es_control_value_octet c\<close>
proof -
  have \<open>\<forall>c::octet. ows_octet c \<longrightarrow> es_value_octet c\<close> unfolding ows_octet_def es_value_octet_def by eval
  then show \<open>ows_octet c \<Longrightarrow> ?thesis\<close> unfolding es_control_value_octet_def by blast
qed

lemma es_value_octet_not_control: \<open>es_value_octet c \<Longrightarrow> \<not> es_control_value_octet c\<close>
  by (simp add: es_control_value_octet_def)

lemma es_field_line_shape:
  assumes \<open>parses_field_line line (name, fvalue)\<close>
  obtains ows1 ows2 where \<open>line = name @ colon_octet # (ows1 @ fvalue @ ows2)\<close> \<open>name \<noteq> []\<close> \<open>\<forall>c \<in> set name. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)\<close>
    \<open>\<forall>c \<in> set ows1. ows_octet c\<close> \<open>\<forall>c \<in> set ows2. ows_octet c\<close> \<open>\<forall>c \<in> set fvalue. es_value_octet c\<close>
proof -
  from assms obtain ows1 ows2 where p: \<open>name \<in> lang field_name\<close> \<open>ows1 \<in> lang OWS\<close> \<open>fvalue \<in> lang field_value\<close> \<open>ows2 \<in> lang OWS\<close>
    \<open>line = name @ [colon_octet] @ ows1 @ fvalue @ ows2\<close> unfolding parses_field_line_def by auto
  have n1: \<open>name \<noteq> []\<close> and n2: \<open>\<forall>c \<in> set name. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)\<close>
    using es_field_name_facts[OF p(1)] by blast+
  have o1: \<open>\<forall>c \<in> set ows1. ows_octet c\<close> and o2: \<open>\<forall>c \<in> set ows2. ows_octet c\<close> using p(2,4) es_ows_iff_lang by blast+
  have v: \<open>\<forall>c \<in> set fvalue. es_value_octet c\<close> using p(3) unfolding es_field_value_iff by auto
  show thesis by (rule that[OF _ n1 n2 o1 o2 v]) (use p(5) in simp)
qed

text \<open>R9112-5.1-01: whitespace between the field name and the colon is outside the grammar.\<close>

lemma es_ws_before_colon_outside_grammar: \<open>ws_before_colon line \<Longrightarrow> \<not> parses_field_line line name_value\<close>
proof
  assume ws: \<open>ws_before_colon line\<close> and parsed: \<open>parses_field_line line name_value\<close>
  obtain name fvalue where nv: \<open>name_value = (name, fvalue)\<close> by (cases name_value)
  from es_field_line_shape[OF parsed[unfolded nv]]
  obtain ows1 ows2 where
    shape: \<open>line = name @ colon_octet # (ows1 @ fvalue @ ows2)\<close> and ne: \<open>name \<noteq> []\<close> and tok: \<open>\<forall>c \<in> set name. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)\<close> .
  have \<open>takeWhile (\<lambda>c. c \<noteq> colon_octet) line = name\<close>
    using shape tok by (simp add: takeWhile_append2 takeWhile_eq_all_conv)
  with ws ne have \<open>ows_octet (last name)\<close> by (simp add: ws_before_colon_def Let_def)
  moreover have \<open>last name \<in> set name\<close> using ne by simp
  ultimately show False using tok es_ows_octet_not_token_char by blast
qed

text \<open>R9110-5.5-04 and R9112-2.2-04: a control character (NUL, CR, LF, ...) in the field value is outside the grammar.\<close>

lemma es_control_in_value_outside_grammar:
  assumes \<open>c \<in> set (after_colon line)\<close> \<open>es_control_value_octet c\<close>
  shows \<open>\<not> parses_field_line line name_value\<close>
proof
  assume parsed: \<open>parses_field_line line name_value\<close>
  obtain name fvalue where nv: \<open>name_value = (name, fvalue)\<close> by (cases name_value)
  from es_field_line_shape[OF parsed[unfolded nv]]
  obtain ows1 ows2 where
    shape: \<open>line = name @ colon_octet # (ows1 @ fvalue @ ows2)\<close> and tok: \<open>\<forall>c \<in> set name. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)\<close>
    and o1: \<open>\<forall>c \<in> set ows1. ows_octet c\<close> and o2: \<open>\<forall>c \<in> set ows2. ows_octet c\<close> and v: \<open>\<forall>c \<in> set fvalue. es_value_octet c\<close> .
  have \<open>after_colon line = ows1 @ fvalue @ ows2\<close>
    using shape tok by (simp add: after_colon_def dropWhile_append2)
  with assms(1) o1 o2 v es_ows_octet_not_control es_value_octet_not_control assms(2)
  show False by auto
qed

text \<open>R9112-5.2-02: an obs-fold continuation line (it starts with SP or HTAB) is outside the grammar, because a field name is a non-empty token.\<close>

lemma es_continuation_line_outside_grammar:
  assumes \<open>line \<noteq> []\<close> \<open>ows_octet (hd line)\<close>
  shows \<open>\<not> parses_field_line line name_value\<close>
proof
  assume parsed: \<open>parses_field_line line name_value\<close>
  obtain name fvalue where nv: \<open>name_value = (name, fvalue)\<close> by (cases name_value)
  from es_field_line_shape[OF parsed[unfolded nv]]
  obtain ows1 ows2 where
    shape: \<open>line = name @ colon_octet # (ows1 @ fvalue @ ows2)\<close> and ne: \<open>name \<noteq> []\<close> and tok: \<open>\<forall>c \<in> set name. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)\<close> .
  from ne shape have \<open>hd line = hd name\<close> by (cases name) auto
  with assms(2) tok ne es_ows_octet_not_token_char
  show False by (cases name) auto
qed

subsection \<open>The trace theorems for header-line rows\<close>

text \<open>
  Row R9112-5.1-01 (@{const pred_R9112_5_1_01}): whitespace between the field name and the colon, in a header line of a delimited head, for every cutting into reads.
\<close>

theorem es_c1_trace_of_ws_before_colon_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9112_5_1_01\<close> \<open>rq_close rq_R9112_5_1_01 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9112_5_1_01)\<close>
    \<open>es_delimited_head (received_bytes trace) first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>ws_before_colon header_line\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms(1,2,3) es_row_5_1_01_in_table assms(4) assms(6) es_row_statuses_are_400(1) assms(5)
    es_delimited_head_defect_of_bad_header_line[OF assms(7,8) es_ws_before_colon_outside_grammar[OF assms(9)]]
  by (rule es_c1_trace_of_row_on_delimited_head_defect)

text \<open>
  Row R9110-5.5-04 (@{const pred_R9110_5_5_04}): a control character in the value of a header line (NUL, CR, LF, other control characters but HTAB, DEL).
  Under the strict policy this covers the bare CR in a field value (R9112-2.2-04) too.
\<close>

theorem es_c1_trace_of_control_in_value_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9110_5_5_04\<close> \<open>rq_close rq_R9110_5_5_04 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9110_5_5_04)\<close>
    \<open>es_delimited_head (received_bytes trace) first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>c \<in> set (after_colon header_line)\<close> \<open>es_control_value_octet c\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms(1,2,3) es_row_5_5_04_in_table assms(4) assms(6) es_row_statuses_are_400(2) assms(5)
    es_delimited_head_defect_of_bad_header_line[OF assms(7,8) es_control_in_value_outside_grammar[OF assms(9,10)]]
  by (rule es_c1_trace_of_row_on_delimited_head_defect)

lemma es_cr_is_control: \<open>es_control_value_octet cr_octet\<close>
  unfolding es_control_value_octet_def es_value_octet_def by eval

lemma es_nul_is_control: \<open>es_control_value_octet nul_octet\<close>
  unfolding es_control_value_octet_def es_value_octet_def by eval

corollary es_c1_trace_of_nul_in_value_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9110_5_5_04\<close> \<open>rq_close rq_R9110_5_5_04 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9110_5_5_04)\<close>
    \<open>es_delimited_head (received_bytes trace) first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>nul_octet \<in> set (after_colon header_line)\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using es_c1_trace_of_control_in_value_row_for_all_segmentations[where c = nul_octet] assms es_nul_is_control by blast

corollary es_c1_trace_of_cr_in_value_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9110_5_5_04\<close> \<open>rq_close rq_R9110_5_5_04 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9110_5_5_04)\<close>
    \<open>es_delimited_head (received_bytes trace) first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>cr_octet \<in> set (after_colon header_line)\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using es_c1_trace_of_control_in_value_row_for_all_segmentations[where c = cr_octet] assms es_cr_is_control by blast

text \<open>Row R9112-2.2-04 (@{const pred_R9112_2_2_04}) in a header value, under the strict policy (no replacement of a bare CR by SP).\<close>

corollary es_c1_trace_of_bare_cr_in_value_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9112_2_2_04\<close> \<open>rq_close rq_R9112_2_2_04 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9112_2_2_04)\<close>
    \<open>es_delimited_head (received_bytes trace) first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>cr_octet \<in> set (after_colon header_line)\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms(1,2,3) es_row_2_2_04_in_table assms(4) assms(6) es_row_statuses_are_400(3) assms(5)
    es_delimited_head_defect_of_bad_header_line[OF assms(7,8) es_control_in_value_outside_grammar[OF assms(9) es_cr_is_control]]
  by (rule es_c1_trace_of_row_on_delimited_head_defect)

text \<open>Row R9112-5.2-02 (@{const pred_R9112_5_2_02}): an obs-fold continuation line in the header block (AF-22 is the decoder's fix).\<close>

theorem es_c1_trace_of_obs_fold_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9112_5_2_02\<close> \<open>rq_close rq_R9112_5_2_02 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9112_5_2_02)\<close>
    \<open>es_delimited_head (received_bytes trace) first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>ows_octet (hd header_line)\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof -
  from assms(7,8) have ne: \<open>header_line \<noteq> []\<close> by (auto simp: es_delimited_head_def)
  from es_delimited_head_defect_of_bad_header_line[OF assms(7,8) es_continuation_line_outside_grammar[OF ne assms(9)]]
  have d: \<open>es_delimited_head_defect (received_bytes trace)\<close> .
  show ?thesis
    using assms(1,2,3) es_row_5_2_02_in_table assms(4) assms(6) es_row_statuses_are_400(4) assms(5) d
    by (rule es_c1_trace_of_row_on_delimited_head_defect)
qed

section \<open>3. Request lines outside the grammar\<close>

lemma es_sp_not_in_request_target: \<open>t \<in> lang request_target \<Longrightarrow> sp_octet \<notin> set t\<close>
proof -
  have \<open>\<forall>c::octet. es_visible_octet c \<longrightarrow> c \<noteq> sp_octet\<close> by eval
  then show \<open>t \<in> lang request_target \<Longrightarrow> ?thesis\<close> using octets_satisfy_lang[OF es_request_target_octets_visible] by blast
qed

text \<open>
  A request line of visible words @{text \<open>w0 SP w1 SP w2\<close>} is in the grammar exactly when each word is in its nonterminal: the words contain no SP, so the decomposition at the two SPs is unique.
\<close>

lemma es_visible_words_outside_grammar:
  assumes \<open>es_visible_request_line w0 w1 w2\<close> \<open>\<not> es_words_in_grammar w0 w1 w2\<close>
  shows \<open>\<not> es_request_line_in_grammar (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
proof
  assume \<open>es_request_line_in_grammar (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
  then obtain m t v where eq: \<open>w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2 = m @ [sp_octet] @ t @ [sp_octet] @ v\<close> and m: \<open>m \<in> lang method\<close> and t: \<open>t \<in> lang request_target\<close> and v: \<open>v \<in> lang HTTP_version\<close>
    unfolding es_request_line_in_grammar_def by blast
  from assms(1) have vis: \<open>es_visible_word w0\<close> \<open>es_visible_word w1\<close> \<open>es_visible_word w2\<close> by (simp_all add: es_visible_request_line_def)
  from es_split_at_first_sp[OF es_visible_word_no_sp[OF vis(1)] es_sp_not_in_method[OF m]] eq
  have mw: \<open>w0 = m\<close> and rest: \<open>w1 @ sp_octet # w2 = t @ sp_octet # v\<close> by simp_all
  have \<open>sp_octet \<notin> set t\<close> by (rule es_sp_not_in_request_target[OF t])
  from es_split_at_first_sp[OF es_visible_word_no_sp[OF vis(2)] this rest]
  have \<open>w1 = t\<close> \<open>w2 = v\<close> by simp_all
  with mw m t v assms(2) show False by (simp add: es_words_in_grammar_def)
qed

lemma es_http_09_line_outside_grammar:
  assumes \<open>line \<in> lang request_line_09\<close>
  shows \<open>\<not> es_request_line_in_grammar line\<close>
proof
  assume \<open>es_request_line_in_grammar line\<close>
  then obtain m t v where eq: \<open>line = m @ [sp_octet] @ t @ [sp_octet] @ v\<close> and m: \<open>m \<in> lang method\<close> and t: \<open>t \<in> lang request_target\<close>
    unfolding es_request_line_in_grammar_def by blast
  from assms obtain m9 t9 where eq9: \<open>line = m9 @ [sp_octet] @ t9\<close> and m9: \<open>m9 \<in> lang method\<close> and t9: \<open>t9 \<in> lang request_target\<close>
    unfolding request_line_09_def by (auto simp: SP_def lang_Octet)
  from eq eq9 have \<open>m @ sp_octet # (t @ sp_octet # v) = m9 @ sp_octet # t9\<close> by simp
  from es_split_at_first_sp[OF es_sp_not_in_method[OF m] es_sp_not_in_method[OF m9] this]
  have \<open>t9 = t @ sp_octet # v\<close> by simp
  moreover have \<open>sp_octet \<notin> set t9\<close> by (rule es_sp_not_in_request_target[OF t9])
  ultimately show False by simp
qed

lemma es_cr_in_request_line_outside_grammar:
  assumes \<open>cr_octet \<in> set line\<close>
  shows \<open>\<not> es_request_line_in_grammar line\<close>
proof
  assume \<open>es_request_line_in_grammar line\<close>
  then obtain m t v where eq: \<open>line = m @ [sp_octet] @ t @ [sp_octet] @ v\<close> and m: \<open>m \<in> lang method\<close> and t: \<open>t \<in> lang request_target\<close> and v: \<open>v \<in> lang HTTP_version\<close>
    unfolding es_request_line_in_grammar_def by blast
  have no_cr: \<open>\<forall>c::octet. (es_visible_octet c \<or> c = sp_octet) \<longrightarrow> c \<noteq> cr_octet\<close> by eval
  have \<open>\<forall>c \<in> set m. es_visible_octet c\<close> \<open>\<forall>c \<in> set t. es_visible_octet c\<close> \<open>\<forall>c \<in> set v. es_visible_octet c\<close>
    using octets_satisfy_lang[OF es_method_octets_visible m] octets_satisfy_lang[OF es_request_target_octets_visible t] octets_satisfy_lang[OF es_version_octets_visible v] by blast+
  with eq assms no_cr show False by auto
qed

subsection \<open>The trace theorems for request-line rows\<close>

text \<open>
  Row R9112-2.2-10, the Grammar row: for a request line of three visible words the first, the second or the third of which is outside its nonterminal. The same for any line that is outside the grammar
  (@{text es_c1_trace_of_request_line_outside_grammar}); a leading CR is the case of a line that starts with CR.
\<close>

theorem es_c1_trace_of_request_line_outside_grammar:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>received_bytes trace = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close> \<open>\<not> es_request_line_in_grammar first_line\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof -
  have d: \<open>es_delimited_head_defect (received_bytes trace)\<close> by (rule es_delimited_head_defect_of_bad_request_line[OF assms(7,8,9)])
  show ?thesis using assms(1,2,3,4,5,6) d by (rule es_c1_trace_of_delimited_head_defect)
qed

theorem es_c1_trace_of_bad_visible_request_line_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>received_bytes trace = (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
    \<open>es_visible_request_line w0 w1 w2\<close> \<open>\<not> es_words_in_grammar w0 w1 w2\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms(1,2,3,4,5,6,7,8) es_visible_words_outside_grammar[OF assms(9,10)] by (rule es_c1_trace_of_request_line_outside_grammar)

corollary es_c1_trace_of_bad_method_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>received_bytes trace = (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
    \<open>es_visible_request_line w0 w1 w2\<close> \<open>w0 \<notin> lang method\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations) (auto simp: es_words_in_grammar_def)

corollary es_c1_trace_of_bad_request_target_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>received_bytes trace = (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
    \<open>es_visible_request_line w0 w1 w2\<close> \<open>w1 \<notin> lang request_target\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations) (auto simp: es_words_in_grammar_def)

corollary es_c1_trace_of_bad_http_version_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>received_bytes trace = (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
    \<open>es_visible_request_line w0 w1 w2\<close> \<open>w2 \<notin> lang HTTP_version\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations) (auto simp: es_words_in_grammar_def)

text \<open>Row R9112-C.1-01 (@{const pred_R9112_C_1_01}): the HTTP/0.9 request line @{text \<open>method SP request-target\<close>} (no version).\<close>

theorem es_c1_trace_of_http_09_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9112_C_1_01\<close> \<open>rq_close rq_R9112_C_1_01 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9112_C_1_01)\<close>
    \<open>received_bytes trace = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close> \<open>first_line \<in> lang request_line_09\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms(1,2,3) es_row_c_1_01_in_table assms(4) assms(6) es_row_statuses_are_400(5) assms(5)
    es_delimited_head_defect_of_bad_request_line[OF assms(7,8) es_http_09_line_outside_grammar[OF assms(9)]]
  by (rule es_c1_trace_of_row_on_delimited_head_defect)

text \<open>Row R9112-2.2-04 in the request line: a bare CR (AF-21 is the decoder's fix; as shipped the CR separates words).\<close>

theorem es_c1_trace_of_bare_cr_in_request_line_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>sel rq_R9112_2_2_04\<close> \<open>rq_close rq_R9112_2_2_04 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9112_2_2_04)\<close>
    \<open>received_bytes trace = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close> \<open>cr_octet \<in> set first_line\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms(1,2,3) es_row_2_2_04_in_table assms(4) assms(6) es_row_statuses_are_400(3) assms(5)
    es_delimited_head_defect_of_bad_request_line[OF assms(7,8) es_cr_in_request_line_outside_grammar[OF assms(9)]]
  by (rule es_c1_trace_of_row_on_delimited_head_defect)

section \<open>4. The assumed-fixes machine\<close>

text \<open>The configuration hypotheses all hold for @{const es_machine_assumed_fixes} (@{thm es_head_characterisation_hypotheses_assumed_fixes}), so the statements specialise to it without them.\<close>

theorem es_c1_trace_of_request_line_outside_grammar_assumed_fixes:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>received_bytes trace = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close> \<open>\<not> es_request_line_in_grammar first_line\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms es_head_characterisation_hypotheses_assumed_fixes
  by (intro es_c1_trace_of_request_line_outside_grammar[where config = es_machine_assumed_fixes]) (simp_all add: es_machine_assumed_fixes_def)

theorem es_c1_trace_of_bad_visible_request_line_assumed_fixes:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>received_bytes trace = (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
    \<open>es_visible_request_line w0 w1 w2\<close> \<open>\<not> es_words_in_grammar w0 w1 w2\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms es_head_characterisation_hypotheses_assumed_fixes
  by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations[where config = es_machine_assumed_fixes]) (simp_all add: es_machine_assumed_fixes_def)

theorem es_c1_trace_of_http_09_row_assumed_fixes:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>sel rq_R9112_C_1_01\<close> \<open>rq_close rq_R9112_C_1_01 \<in> closing_origins\<close>
    \<open>fires cfg (received_bytes trace) (Lexical pred_R9112_C_1_01)\<close> \<open>received_bytes trace = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close>
    \<open>first_line \<in> lang request_line_09\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms es_head_characterisation_hypotheses_assumed_fixes
  by (intro es_c1_trace_of_http_09_row_for_all_segmentations[where config = es_machine_assumed_fixes]) (simp_all add: es_machine_assumed_fixes_def)

theorem es_c1_trace_of_ws_before_colon_row_assumed_fixes:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>sel rq_R9112_5_1_01\<close> \<open>rq_close rq_R9112_5_1_01 \<in> closing_origins\<close>
    \<open>fires cfg (received_bytes trace) (Lexical pred_R9112_5_1_01)\<close> \<open>es_delimited_head (received_bytes trace) first_line block tail\<close> \<open>header_line \<in> set block\<close> \<open>ws_before_colon header_line\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms es_head_characterisation_hypotheses_assumed_fixes
  by (intro es_c1_trace_of_ws_before_colon_row_for_all_segmentations[where config = es_machine_assumed_fixes]) (simp_all add: es_machine_assumed_fixes_def)

end
