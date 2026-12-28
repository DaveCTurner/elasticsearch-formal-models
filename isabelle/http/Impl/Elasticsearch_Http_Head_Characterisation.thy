theory Elasticsearch_Http_Head_Characterisation
  imports Elasticsearch_Http_Head_Phases
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>What this theory states.\<close> A \<^emph>\<open>delimited head defect\<close> is a defect of the request line or of a header line that the stream has already completed with a CRLF (and, for a header
  line, that is followed by the empty line that ends the header block). The theorems below say, for \<^emph>\<open>arbitrary\<close> octets (no ``clean head'' scope) and for \<^emph>\<open>every\<close> cutting of the
  stream into reads:

  \<^enum> (specification side) the stream is @{const stream_malformed} without leniency, and the grammar row (R9112-2.2-10, @{const Grammar}) fires:
    @{text es_delimited_head_defect_stream_malformed}, @{text es_delimited_head_defect_fires_grammar_row};
  \<^enum> (decoder side) the decoder with the assumed fixes emits a failed head that the response can render as the first object:
    @{text es_decoder_fails_first_head_of_delimited_head_defect};
  \<^enum> (trace level) the connection machine answers with the status of the row and closes, i.e. @{const malformed_input_rejected} holds:
    @{text es_c1_trace_of_delimited_head_defect}, and for the default selection and the default closing origins
    @{text es_c1_headline_for_delimited_head_defects}.

  The spec side is not a new acceptance predicate: it is built from the grammar of the specification (@{const parses_field_line}, @{const es_request_line_in_grammar}, which is
  @{text \<open>line \<in> lang request_line\<close>}) and from @{const stream_malformed} and @{const fires} of @{text Requirements}, read without leniency (@{const no_leniency}, the policy ``strict parser'').

  \<^bold>\<open>Component lemmas that the theorem is assembled from.\<close>
  \<^enum> Request line (ABNF @{text \<open>request-line = method SP request-target SP HTTP-version\<close>}, RFC 9112 \<section>3): @{text es_request_line_not_refused_is_in_grammar}
    (the decoder stage of @{text Elasticsearch_Http_Request_Line_Agreement} refuses every line outside the grammar), spec side
    @{text es_request_line_outside_grammar_not_parsed}.
  \<^enum> Field lines (@{text \<open>field-line = field-name ":" OWS field-value OWS\<close>}, RFC 9112 \<section>5): @{text es_hc_header_defect_of_line_outside_grammar} (from
    @{text es_non_field_line_rejected} of @{text Elasticsearch_Http_Header_Block_End}), spec side @{text es_header_line_outside_grammar_not_parsed}.
  \<^enum> Line terminators (RFC 9112 \<section>2.2): a line that starts with CR (this includes the empty line before the request line) is refused by the skip state with AF-20:
    @{text es_hc_leading_cr_first_head}; the CRLF that delimits the defect line is the only terminator the defect lemmas use.
  \<^enum> Segmentation: @{text es_hc_read_all_in_head_phase} of @{text Elasticsearch_Http_Head_Phases}.

  \<^bold>\<open>The hypotheses.\<close> All of them are in ONE predicate, @{text es_head_characterisation_hypotheses}, on the machine configuration: strict line parsing, AF-06 (version),
  AF-20 (leading CR/LF), AF-21 (request-line separators), AF-03 (request-target), AF-22 (obs-fold). The AF-18 length budget is not needed: the limits of the decoder only turn
  a read into a failure (the invariants of @{text Elasticsearch_Http_Head_Phases} hold with or without them), so this direction (``a defect makes the decoder fail'') does not
  assume the head is within the limits; the converse direction (``a defect-free head within the limits is accepted'') would need a within-limits clause. AF-04 and AF-16 concern the
  framing and the content, not the head, so they are not hypotheses here.

  \<^bold>\<open>Timeliness exceptions.\<close> C1 as defined in @{text Connection_Trace} quantifies over all complete traces and applies to every malformed stream. The characterisation holds
  \<^emph>\<open>once the defect is delimited\<close>. Three situations are malformed streams for which the decoder does not answer (promptly, or at all); they are exceptions to the \<^emph>\<open>prompt-rejection\<close> refinement
  of C1, not to its safety content: in each the decoder never accepts the request (there is no desynchronisation), the server just waits or closes on FIN without a 400.
  \<^enum> (a) \<^emph>\<open>An unterminated malformed line:\<close> the first line is malformed but no LF has been received yet, e.g. @{text \<open>GET /a b\<close>} (no CRLF): the decoder waits for the line end.
  \<^enum> (b) \<^emph>\<open>A bad last header line before the next line:\<close> header lines are validated only when the next line (or the empty line) arrives (deferred validation of @{verbatim \<open>HttpObjectDecoder.java:791-806\<close>}),
    so a bad last complete line that is followed by nothing is not yet reported; with a FIN in READ_HEADER the decoder does report it.
  \<^enum> (c) \<^emph>\<open>FIN in the skip-initial or READ_INITIAL state with an unfinished malformed first line:\<close> @{verbatim \<open>decodeLast\<close>} does nothing there, so the connection closes without a 400.

  Under the definition of @{text Connection_Trace} (a), (b) and (c) \<^emph>\<open>are\<close> violations, not vacuous cases: @{const stream_malformed} does not depend on FIN
  (a FIN does not change the classification of the received bytes), and @{const complete_trace} only needs the input to be delivered and the machine to be quiescent. The streams affected are
  exactly the malformed streams in which the decoder does not emit a failed head: (a), and (c) which is (a) with a FIN, and (b) without a FIN. The examples of Section 5 run the machine on them.
  Eager validation of the first line and of the last header line would close the gap; it is recorded as a possible later fix (AF-23, not made) in @{text ASSUMED_FIXES.md}.
\<close>

section \<open>1. The hypotheses\<close>

definition es_head_characterisation_hypotheses :: \<open>es_machine_config \<Rightarrow> bool\<close> where
  \<open>es_head_characterisation_hypotheses config =
    (es_bridge_scope config \<and> netty_fix_leading_crlf (es_mc_decoder_variant config) \<and> netty_fix_request_line_separators (es_mc_decoder_variant config) \<and>
     netty_fix_request_target (es_mc_decoder_variant config) \<and> netty_fix_obs_fold (es_mc_decoder_variant config))\<close>

lemma es_head_characterisation_hypotheses_assumed_fixes: \<open>es_head_characterisation_hypotheses es_machine_assumed_fixes\<close>
  using es_bridge_scope_assumed_fixes by (simp add: es_head_characterisation_hypotheses_def es_machine_assumed_fixes_def netty_variant_assumed_fixes_def)

section \<open>2. Specification side\<close>

text \<open>
  A defect is \<^emph>\<open>delimited\<close> when the stream is @{text \<open>line CRLF rest\<close>} with an LF-free @{text line} and either the line is outside the request-line grammar, or the
  @{text rest} is a header block of non-empty LF-free lines ended by the empty line, one of which is outside @{const parses_field_line}.
\<close>

definition es_header_block_defect :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>es_header_block_defect rest =
    (\<exists>block tail. rest = es_crlf_lines block @ crlf_octets @ tail \<and> (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line) \<and>
       (\<exists>header_line \<in> set block. \<forall>name_value. \<not> parses_field_line header_line name_value))\<close>

definition es_delimited_head_defect :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>es_delimited_head_defect raw =
    (\<exists>first_line rest. raw = first_line @ crlf_octets @ rest \<and> lf_octet \<notin> set first_line \<and>
       (\<not> es_request_line_in_grammar first_line \<or> es_header_block_defect rest))\<close>

lemma es_request_line_outside_grammar_not_parsed:
  assumes \<open>raw = first_line @ [cr_octet] @ [lf_octet] @ rest\<close> \<open>lf_octet \<notin> set first_line\<close> \<open>\<not> es_request_line_in_grammar first_line\<close>
  shows \<open>\<not> parses_request raw req\<close>
proof
  assume parsed: \<open>parses_request raw req\<close>
  from es_parses_request_request_line[OF parsed] obtain remainder where
    raw: \<open>raw = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ [cr_octet] @ [lf_octet] @ remainder\<close> and
    nolf: \<open>lf_octet \<notin> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close> and
    grammar: \<open>es_request_line_in_grammar (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close> .
  have \<open>(first_line @ [cr_octet]) @ [lf_octet] @ rest = ((req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ [cr_octet]) @ [lf_octet] @ remainder\<close>
    using assms(1) raw by simp
  from first_lf_unique[OF _ _ this] assms(2) nolf have \<open>first_line = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req\<close> by simp
  with grammar assms(3) show False by simp
qed

lemma es_header_line_outside_grammar_not_parsed:
  assumes \<open>raw = first_line @ crlf_octets @ es_crlf_lines block_lines @ z @ [lf_octet] @ rest\<close>
    \<open>lf_octet \<notin> set first_line\<close> \<open>\<forall>line \<in> set block_lines. line \<noteq> [] \<and> lf_octet \<notin> set line\<close> \<open>lf_octet \<notin> set z\<close> \<open>es_defective_line_end z\<close>
  shows \<open>\<not> parses_request raw req\<close>
proof
  assume \<open>parses_request raw req\<close>
  then obtain parsed where
    m: \<open>req_method req \<in> lang method\<close> \<open>req_target req \<in> lang request_target\<close> \<open>req_version req \<in> lang HTTP_version\<close> and
    pf: \<open>list_all2 parses_field_line parsed (req_fields req)\<close> and
    msg: \<open>raw = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ crlf_octets @ es_crlf_lines parsed @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def es_crlf_lines_def by auto
  let ?l = \<open>req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req\<close>
  have nolf1: \<open>lf_octet \<notin> set (?l @ [cr_octet])\<close> using request_line_contains_no_lf[OF m] by simp
  have nolf2: \<open>lf_octet \<notin> set (first_line @ [cr_octet])\<close> using assms(2) by simp
  have parsed_ok: \<open>\<forall>line \<in> set parsed. \<exists>name_value. parses_field_line line name_value\<close>
    using pf by (induction rule: list_all2_induct) auto
  have eq: \<open>(first_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines block_lines @ z @ [lf_octet] @ rest) =
      (?l @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines parsed @ crlf_octets @ req_body req)\<close>
    using assms(1) msg by simp
  from first_lf_unique[OF nolf2 nolf1 eq] have \<open>first_line @ [cr_octet] = ?l @ [cr_octet]\<close> .
  with eq have \<open>es_crlf_lines block_lines @ z @ [lf_octet] @ rest = es_crlf_lines parsed @ crlf_octets @ req_body req\<close> by simp
  from es_header_block_peel[OF assms(3,4,5) parsed_ok this]
  show False .
qed

lemma es_grammar_row_fires_of_not_parsed:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>\<And>req. \<not> parses_request raw req\<close>
  shows \<open>fires cfg raw Grammar\<close>
proof -
  have \<open>normalise no_leniency raw \<notin> lang HTTP_message_request\<close>
  proof
    assume \<open>normalise no_leniency raw \<in> lang HTTP_message_request\<close>
    from parses_request_complete[OF this] obtain req where \<open>parses_request (normalise no_leniency raw) req\<close> ..
    with assms(2) show False by (simp add: normalise_no_leniency)
  qed
  then show ?thesis using assms(1) by (simp add: fires.simps)
qed

lemma es_header_block_defect_split:
  assumes \<open>es_header_block_defect rest\<close>
  obtains before bad_line after tail where
    \<open>rest = es_crlf_lines before @ (bad_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines after @ crlf_octets @ tail)\<close>
    \<open>\<forall>header_line \<in> set before. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close> \<open>bad_line \<noteq> []\<close> \<open>lf_octet \<notin> set bad_line\<close>
    \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close>
proof -
  from assms obtain block tail where rest: \<open>rest = es_crlf_lines block @ crlf_octets @ tail\<close> and
    clean: \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close> and bad: \<open>\<exists>header_line \<in> set block. \<forall>name_value. \<not> parses_field_line header_line name_value\<close>
    unfolding es_header_block_defect_def by blast
  from bad obtain bad_line where member: \<open>bad_line \<in> set block\<close> and \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close> by blast
  from split_list[OF member] obtain before after where block: \<open>block = before @ bad_line # after\<close> by blast
  with clean have \<open>\<forall>header_line \<in> set before. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close> \<open>bad_line \<noteq> []\<close> \<open>lf_octet \<notin> set bad_line\<close> by auto
  with rest block show thesis
    by (intro that[of before bad_line after tail]) (simp_all add: es_crlf_lines_def \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close>)
qed

theorem es_delimited_head_defect_not_parsed:
  assumes \<open>es_delimited_head_defect raw\<close>
  shows \<open>\<not> parses_request raw req\<close>
proof -
  from assms obtain first_line rest where raw: \<open>raw = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close>
    and defect: \<open>\<not> es_request_line_in_grammar first_line \<or> es_header_block_defect rest\<close> unfolding es_delimited_head_defect_def by blast
  from defect show ?thesis
  proof
    assume \<open>\<not> es_request_line_in_grammar first_line\<close>
    from es_request_line_outside_grammar_not_parsed[OF _ raw(2) this, of raw rest req] raw(1)
    show ?thesis by simp
  next
    assume \<open>es_header_block_defect rest\<close>
    from es_header_block_defect_split[OF this] obtain before bad_line after tail where
      rest: \<open>rest = es_crlf_lines before @ (bad_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines after @ crlf_octets @ tail)\<close> and before: \<open>\<forall>header_line \<in> set before. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close>
      and bad: \<open>bad_line \<noteq> []\<close> \<open>lf_octet \<notin> set bad_line\<close> \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close> .
    have defective: \<open>es_defective_line_end (bad_line @ [cr_octet])\<close> using bad(1,3) by (auto simp: es_defective_line_end_def)
    have eq: \<open>raw = first_line @ crlf_octets @ es_crlf_lines before @ (bad_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines after @ crlf_octets @ tail)\<close>
      using raw(1) rest by simp
    show ?thesis by (rule es_header_line_outside_grammar_not_parsed[OF eq raw(2) before _ defective]) (use bad(2) in simp)
  qed
qed

theorem es_delimited_head_defect_stream_malformed:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>es_delimited_head_defect raw\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  from assms(2) obtain first_line rest where raw: \<open>raw = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close>
    and defect: \<open>\<not> es_request_line_in_grammar first_line \<or> es_header_block_defect rest\<close> unfolding es_delimited_head_defect_def by blast
  from defect show ?thesis
  proof
    assume \<open>\<not> es_request_line_in_grammar first_line\<close>
    from request_line_outside_grammar_stream_malformed[OF assms(1) _ raw(2) this, of raw rest] raw(1)
    show ?thesis by simp
  next
    assume \<open>es_header_block_defect rest\<close>
    from es_header_block_defect_split[OF this] obtain before bad_line after tail where
      rest: \<open>rest = es_crlf_lines before @ (bad_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines after @ crlf_octets @ tail)\<close> and before: \<open>\<forall>header_line \<in> set before. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close>
      and bad: \<open>bad_line \<noteq> []\<close> \<open>lf_octet \<notin> set bad_line\<close> \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close> .
    have defective: \<open>es_defective_line_end (bad_line @ [cr_octet])\<close> using bad(1,3) by (auto simp: es_defective_line_end_def)
    have eq: \<open>raw = first_line @ crlf_octets @ es_crlf_lines before @ (bad_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines after @ crlf_octets @ tail)\<close>
      using raw(1) rest by simp
    show ?thesis by (rule header_line_outside_grammar_stream_malformed[OF assms(1) eq raw(2) before _ defective]) (use bad(2) in simp)
  qed
qed

theorem es_delimited_head_defect_fires_grammar_row:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>es_delimited_head_defect raw\<close>
  shows \<open>fires cfg raw Grammar\<close>
  using es_grammar_row_fires_of_not_parsed[OF assms(1) es_delimited_head_defect_not_parsed[OF assms(2)]] .

section \<open>3. Decoder side: components\<close>

subsection \<open>3.1 Request line\<close>

text \<open>
  The request-line stage refuses every LF-free line outside the grammar of the specification. With the flags of the hypotheses (AF-21: shape, AF-06: version, AF-03: target) a line that
  the stage does not refuse is in the grammar. This is the contrapositive of what the characterisation needs, and it is the part of
  @{text es_request_line_stage_accepts_only_spec_lines} that does not depend on the state of the decoder.
\<close>

lemma es_request_line_not_refused_is_in_grammar:
  assumes \<open>\<not> es_hc_bad_request_line variant (netty_bytes_of_string line)\<close> \<open>netty_fix_request_line_separators variant\<close> \<open>netty_fix_http_version variant\<close>
    \<open>netty_fix_request_target variant\<close>
  shows \<open>es_request_line_accepted_by_spec line\<close>
proof -
  have shape: \<open>netty_strict_request_line_shape_assumed_fix_af_21 (netty_bytes_of_string line)\<close> and not_bad: \<open>\<not> es_bad_request_line variant (netty_bytes_of_string line)\<close>
    using assms(1,2) by (auto simp: es_hc_bad_request_line_def)
  from es_octet_decomposition_of_shape[OF shape]
  obtain w0 w1 w2 where
    l: \<open>line = w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2\<close> and ne3: \<open>w0 \<noteq> []\<close> \<open>w1 \<noteq> []\<close> \<open>w2 \<noteq> []\<close> and
    nsp: \<open>\<forall>c \<in> set w0. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> \<open>\<forall>c \<in> set w1. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
    \<open>\<forall>c \<in> set w2. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> by blast
  have split: \<open>netty_split_initial_line netty_is_decoding_request (netty_bytes_of_string line) = Netty_returns (w0, w1, w2)\<close>
  proof -
    have \<open>\<not> (\<exists>exception. netty_split_initial_line netty_is_decoding_request (netty_bytes_of_string line) = Netty_throws exception)\<close>
      using not_bad by (auto simp: es_bad_request_line_def)
    with es_split_of_shape[OF ne3 nsp] l show ?thesis by (simp add: netty_is_decoding_request_def)
  qed
  have \<open>\<exists>created_line. netty_request_decoder_create_message variant (w0, w1, w2) = Netty_returns created_line\<close>
  proof (cases \<open>netty_request_decoder_create_message variant (w0, w1, w2)\<close>)
    case (Netty_throws exception)
    with split not_bad show ?thesis unfolding es_bad_request_line_def by auto
  qed auto
  then obtain created_line where created: \<open>netty_request_decoder_create_message variant (w0, w1, w2) = Netty_returns created_line\<close> ..
  note g = es_create_message_accepted_by_spec[OF assms(3,4) created]
  show ?thesis unfolding es_request_line_accepted_by_spec_def
    by (intro exI[of _ w0] exI[of _ w1] exI[of _ w2] conjI) (use l g in simp_all)
qed

lemma es_request_line_outside_grammar_is_refused:
  assumes \<open>\<not> es_request_line_in_grammar line\<close> \<open>netty_fix_request_line_separators variant\<close> \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close>
  shows \<open>es_hc_bad_request_line variant (netty_bytes_of_string line)\<close>
  using assms es_request_line_not_refused_is_in_grammar[OF _ assms(2,3,4)] es_request_line_accepted_in_grammar by blast

subsection \<open>3.2 Header block\<close>

lemma es_hc_header_defect_of_line_outside_grammar:
  assumes \<open>es_header_block_defect rest\<close> \<open>netty_fix_obs_fold variant\<close>
  shows \<open>es_hc_header_defect variant (netty_bytes_of_string rest)\<close>
proof -
  from assms(1) obtain block tail where rest: \<open>rest = es_crlf_lines block @ crlf_octets @ tail\<close> and
    clean: \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close> and bad: \<open>\<exists>header_line \<in> set block. \<forall>name_value. \<not> parses_field_line header_line name_value\<close>
    unfolding es_header_block_defect_def by blast
  let ?bytes = netty_bytes_of_string
  have encoded: \<open>?bytes rest = es_encode_header_lines (map ?bytes block) @ 13 # 10 # ?bytes tail\<close>
    using rest es_encode_header_lines_of_octets[of block] by (simp add: netty_bytes_of_string_def es_netty_byte_of_crlf)
  have lines: \<open>\<forall>header_line \<in> set (map ?bytes block). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    using clean by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
  from bad obtain bad_line where member: \<open>bad_line \<in> set block\<close> and \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close> by blast
  from es_non_field_line_rejected[OF this(2)] clean member assms(2)
  have \<open>es_unacceptable_header_line variant (?bytes bad_line)\<close> by (auto simp: es_unacceptable_header_line_def netty_bytes_of_string_def)
  with member show ?thesis
    unfolding es_hc_header_defect_def using encoded lines by (intro exI[of _ \<open>map ?bytes block\<close>] exI[of _ \<open>?bytes tail\<close>]) auto
qed

subsection \<open>3.3 A leading CR\<close>

text \<open>
  A stream that starts with CR (the empty line before the request line, or a first line that starts with CR) is refused by the skip state with AF-20
  (@{const netty_leading_crlf_rejected_assumed_fix_af_20}), whatever the reads are: the skip state has an empty buffer until the first non-empty read, and the first non-empty read
  starts with the CR.
\<close>

lemma es_hc_leading_cr_first_head:
  assumes \<open>netty_fix_leading_crlf variant\<close> \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message st = None\<close> \<open>netty_ds_buffer st = []\<close>
    \<open>netty_bytes_of_string (concat segments) = 13 # remainder\<close>
  shows \<open>\<exists>obj rest. snd (netty_channel_read_all variant config segments st) = obj # rest \<and> es_object_answerable_failed_head obj\<close>
  using assms
proof (induction segments arbitrary: st)
  case Nil
  then show ?case by (simp add: netty_bytes_of_string_def)
next
  case (Cons segment segments)
  show ?case
  proof (cases segment)
    case Nil
    have \<open>netty_channel_read variant config st segment = (st, [])\<close>
      using Cons.prems(4) Nil by (simp add: netty_channel_read_def netty_call_decode_def netty_bytes_of_string_def es_call_decode_loop_of_empty_buffer)
    moreover from Cons.IH[OF Cons.prems(1,2,3,4)] Cons.prems(5) Nil have \<open>\<exists>obj rest. snd (netty_channel_read_all variant config segments st) = obj # rest \<and> es_object_answerable_failed_head obj\<close>
      by (simp add: netty_bytes_of_string_def)
    ultimately show ?thesis by (simp split: prod.splits)
  next
    case (Cons first_char later)
    let ?st = \<open>st\<lparr> netty_ds_buffer := netty_bytes_of_string segment \<rparr>\<close>
    have first: \<open>netty_byte_of_octet first_char = 13\<close> using Cons.prems(4,5) Cons by (simp add: netty_bytes_of_string_def)
    have buffer: \<open>netty_ds_buffer ?st = 13 # netty_bytes_of_string later\<close> using Cons first by (simp add: netty_bytes_of_string_def)
    have failed: \<open>es_initial_stage_failed (netty_decode_read_initial variant config ?st)\<close>
      by (rule es_decoder_rejects_leading_cr_or_lf[OF Cons.prems(1) _ _ buffer]) (use Cons.prems(2,3) in simp_all)
    then obtain st1 exception where failed: \<open>netty_decode_read_initial variant config ?st = netty_decode_failed (netty_invalid_message st1 exception)\<close> and m1: \<open>netty_ds_message st1 = None\<close>
      by (auto simp: es_initial_stage_failed_def)
    have invalid: \<open>es_failed_head_emitted (netty_invalid_message st1 exception)\<close> by (rule es_invalid_message_emitted) (simp add: m1)
    have emitted: \<open>es_failed_head_emitted (netty_decode variant config ?st)\<close>
      using failed invalid Cons.prems(2,3)
      by (auto simp: netty_decode_def netty_decode_then_def netty_decode_failed_def)
    obtain st2 out where decoded: \<open>netty_decode variant config ?st = (st2, out)\<close> by fastforce
    with emitted have \<open>es_failed_head_emitted (st2, out)\<close> \<open>netty_ds_buffer st2 = []\<close> by (auto simp: es_failed_head_emitted_def)
    then have loop: \<open>es_failed_head_emitted (netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st)\<close>
      using decoded buffer by (simp add: es_call_decode_loop_of_empty_buffer)
    from loop obtain st1 out request exception where lp: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, out)\<close>
      \<open>out = [Netty_http_request_object request]\<close> \<open>netty_req_result request = Netty_decoder_failure exception\<close> \<open>es_answerable_version (netty_req_line request)\<close>
      by (cases \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st\<close>) (auto simp: es_failed_head_emitted_def)
    have read: \<open>netty_channel_read variant config st segment = (st1, out)\<close>
      using lp Cons.prems(4) by (simp add: netty_channel_read_def netty_call_decode_def)
    show ?thesis
      using read lp by (auto simp: es_object_answerable_failed_head_def es_is_failed_head_def es_answerable_version_def split: prod.splits)
  qed
qed

section \<open>4. Decoder side and trace level\<close>

theorem es_decoder_fails_first_head_of_delimited_head_defect:
  assumes \<open>es_head_characterisation_hypotheses config\<close> \<open>es_delimited_head_defect raw\<close>
  shows \<open>es_decoder_fails_first_head config raw\<close>
proof -
  from assms(1) have scope: \<open>es_bridge_scope config\<close> and af20: \<open>netty_fix_leading_crlf (es_mc_decoder_variant config)\<close>
    and af21: \<open>netty_fix_request_line_separators (es_mc_decoder_variant config)\<close> and af03: \<open>netty_fix_request_target (es_mc_decoder_variant config)\<close>
    and af22: \<open>netty_fix_obs_fold (es_mc_decoder_variant config)\<close> by (simp_all add: es_head_characterisation_hypotheses_def)
  from scope have strict: \<open>netty_default_strict_crlf_check (es_mc_decoder_config config) = Some Invalid_line_separator_exception\<close>
    and af06: \<open>netty_fix_http_version (es_mc_decoder_variant config)\<close> and positive: \<open>0 < netty_config_max_initial_line_length (es_mc_decoder_config config)\<close>
    by (simp_all add: es_bridge_scope_def netty_default_strict_crlf_check_def)
  from assms(2) obtain first_line rest where raw: \<open>raw = first_line @ crlf_octets @ rest\<close> \<open>lf_octet \<notin> set first_line\<close>
    and defect: \<open>\<not> es_request_line_in_grammar first_line \<or> es_header_block_defect rest\<close> unfolding es_delimited_head_defect_def by blast
  let ?bytes = netty_bytes_of_string
  let ?initial = \<open>netty_initial_decoder_state (es_mc_decoder_variant config) (es_mc_decoder_config config)\<close>
  have raw_bytes: \<open>?bytes raw = ?bytes first_line @ 13 # 10 # ?bytes rest\<close> using raw(1) by (simp add: netty_bytes_of_string_def es_netty_byte_of_crlf)
  have \<open>\<exists>obj rest'. snd (es_decoder_reads config pieces) = obj # rest' \<and> es_object_answerable_failed_head obj\<close> if pieces: \<open>concat pieces = raw\<close> for pieces
  proof (cases \<open>first_line = [] \<or> hd first_line = cr_octet\<close>)
    case True
    have \<open>?bytes (concat pieces) = 13 # ?bytes (tl (first_line @ crlf_octets @ rest))\<close>
      using True pieces raw(1) by (cases first_line) (auto simp: netty_bytes_of_string_def es_netty_byte_of_crlf)
    from es_hc_leading_cr_first_head[where st = ?initial and variant = \<open>es_mc_decoder_variant config\<close> and config = \<open>es_mc_decoder_config config\<close>, OF af20 _ _ _ this]
    show ?thesis by (simp add: es_decoder_reads_def netty_initial_decoder_state_def)
  next
    case False
    then have ne: \<open>first_line \<noteq> []\<close> \<open>hd first_line \<noteq> cr_octet\<close> by simp_all
    have hd_in: \<open>hd first_line \<in> set first_line\<close> using ne(1) by simp
    have hd_ok: \<open>hd (?bytes first_line) \<noteq> 13\<close> \<open>hd (?bytes first_line) \<noteq> 10\<close>
    proof -
      have \<open>hd (?bytes first_line) = netty_byte_of_octet (hd first_line)\<close> using ne(1) by (simp add: netty_bytes_of_string_def hd_map)
      moreover have \<open>hd first_line \<noteq> lf_octet\<close> using hd_in raw(2) by auto
      ultimately show \<open>hd (?bytes first_line) \<noteq> 13\<close> \<open>hd (?bytes first_line) \<noteq> 10\<close> using ne(2) by (auto simp: es_netty_byte_cr es_netty_byte_lf)
    qed
    have head_defect: \<open>es_hc_head_defect (es_mc_decoder_variant config) (?bytes first_line) (?bytes rest)\<close>
      using defect es_request_line_outside_grammar_is_refused[of first_line \<open>es_mc_decoder_variant config\<close>] af21 af06 af03
        es_hc_header_defect_of_line_outside_grammar[OF _ af22, of rest]
      unfolding es_hc_head_defect_def by blast
    have no_lf: \<open>10 \<notin> set (?bytes first_line)\<close> using raw(2) by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
    have phase: \<open>es_hc_head_phase (es_mc_decoder_variant config) ?initial (?bytes (concat pieces)) (?bytes first_line) (?bytes rest)\<close>
      unfolding es_hc_head_phase_def es_hc_initial_phase_def
      using pieces raw_bytes ne hd_ok no_lf positive head_defect
      by (auto simp: netty_initial_decoder_state_def netty_bytes_of_string_def)
    show ?thesis
      using es_hc_read_all_in_head_phase[OF phase _ strict af06] by (simp add: es_decoder_reads_def netty_initial_decoder_state_def)
  qed
  moreover have \<open>raw \<noteq> []\<close> using raw(1) by simp
  ultimately show ?thesis by (simp add: es_decoder_fails_first_head_def)
qed

theorem es_c1_trace_of_delimited_head_defect:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_head_characterisation_hypotheses config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close> \<open>es_delimited_head_defect (received_bytes trace)\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof (rule es_c1_trace_of_violated_row[OF assms(1,2)])
  show \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close>
    unfolding es_row_prescribes_rejection_def
    by (rule exI[of _ rq_R9112_2_2_10], rule exI[of _ Grammar],
        intro conjI grammar_row_in_table assms(5) es_delimited_head_defect_fires_grammar_row[OF assms(4,7)] assms(6))
      (simp add: rq_R9112_2_2_10_def mkreq_def requirement_template_def)
  show \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
    by (rule es_decoder_fails_first_head_of_delimited_head_defect[OF assms(3,7)])
qed

text \<open>
  \<^bold>\<open>Headline.\<close> For the default selection and the default closing origins (@{const closing_default}), and the policy ``no leniency'': every execution of the assumed-fixes machine whose input
  has a delimited head defect answers with 400 (the prescribed status) and closes the connection.
\<close>

theorem es_c1_headline_for_delimited_head_defects:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>lenient cfg = no_leniency\<close> \<open>es_delimited_head_defect (received_bytes trace)\<close>
  shows \<open>malformed_input_rejected closing_default cfg enabled_default trace\<close>
proof (rule es_c1_trace_of_delimited_head_defect[OF assms(1) _ es_head_characterisation_hypotheses_assumed_fixes assms(2) _ _ assms(3)])
  show \<open>es_mc_pipeline_variant es_machine_assumed_fixes = es_variant_assumed_fixes\<close> by (simp add: es_machine_assumed_fixes_def)
  show \<open>enabled_default rq_R9112_2_2_10\<close> by (simp add: enabled_default_def rq_R9112_2_2_10_def mkreq_def requirement_template_def)
  show \<open>rq_close rq_R9112_2_2_10 \<in> closing_default\<close> by (simp add: rq_R9112_2_2_10_def mkreq_def requirement_template_def closing_default_def)
qed

section \<open>5. Timeliness exceptions: the machine does not answer (examples)\<close>

text \<open>
  The three situations of the overview, run on the assumed-fixes machine (@{const es_machine_assumed_fixes}); @{const netty_ex_crlf} is CRLF as a string. Each stream is malformed
  (the spec side of Section 2 applies to the delimited variants; here the stream is cut before the defect is delimited), and in each the machine sends nothing. The last example
  of each group delimits the defect and shows that the machine then answers 400 and closes.
\<close>

definition es_ex_unterminated_request_line :: string where
  \<open>es_ex_unterminated_request_line = ''GET /a b''\<close>

definition es_ex_bad_last_header_line :: string where
  \<open>es_ex_bad_last_header_line = ''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host : a'' @ netty_ex_crlf\<close>

text \<open>(a) An unterminated malformed request line, no FIN: no response and no close.\<close>

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_unterminated_request_line])
    = Some [Client_bytes_received es_ex_unterminated_request_line]\<close>
  by eval

text \<open>(c) The same line followed by the client's FIN: the connection is closed, and nothing is sent.\<close>

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes [Es_machine_client_bytes es_ex_unterminated_request_line, Es_machine_client_input_closed]
    = Some [Client_bytes_received es_ex_unterminated_request_line, Client_input_closed, Connection_closed_by_server]\<close>
  by eval



text \<open>Delimited by CRLF, the same line is answered by 400 and the connection is closed. The version is unknown at that point, so the response is HTTP/1.0 (as in the decoder's synthetic request) and carries @{verbatim \<open>Connection: close\<close>}.\<close>

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_unterminated_request_line @ netty_ex_crlf])
    = Some [Client_bytes_received (es_ex_unterminated_request_line @ netty_ex_crlf),
            Server_bytes_sent (es_render_response \<lparr> es_resp_status = 400, es_resp_version = netty_http_1_0, es_resp_connection_close_header = True, es_resp_body = Es_body_error_json \<rparr>),
            Connection_closed_by_server]\<close>
  by eval

text \<open>(b) A bad last header line with nothing after it, no FIN: no response (deferred validation).\<close>

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_bad_last_header_line]) = Some [Client_bytes_received es_ex_bad_last_header_line]\<close>
  by eval

text \<open>With the empty line that ends the head, the defect is delimited: 400 and close.\<close>

lemma \<open>es_machine_ex_trace es_machine_assumed_fixes (es_machine_ex_segments [es_ex_bad_last_header_line @ netty_ex_crlf])
    = Some [Client_bytes_received (es_ex_bad_last_header_line @ netty_ex_crlf),
            Server_bytes_sent (es_machine_ex_response_line 400 ''Bad Request'' @ es_render_connection_close_header @ crlf_octets),
            Connection_closed_by_server]\<close>
  by eval

end
