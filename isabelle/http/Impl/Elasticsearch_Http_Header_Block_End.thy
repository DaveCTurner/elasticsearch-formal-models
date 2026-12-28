theory Elasticsearch_Http_Header_Block_End
  imports Elasticsearch_Http_Field_Line_Agreement
begin

section \<open>Overview\<close>

text \<open>
  Characterisation of C1, third component: the \<^emph>\<open>header block\<close> as a sequence of lines, and where it ends. The specification side is the existing grammar
  (@{const parses_request}, @{const complete_request}, @{const stream_malformed}) read at the header lines; there is no separate acceptance predicate.

  \<^bold>\<open>Section 1 (specification side).\<close> RFC 9112 \<section>2.1: @{verbatim \<open>request-line CRLF *( field-line CRLF ) CRLF [ message-body ]\<close>}. Let the stream be the request line, CRLF,
  some non-empty complete lines, and then a \<^emph>\<open>defective line end\<close> (@{text es_defective_line_end}) followed by an LF, i.e. the first LF after the complete lines ends a line that
  is neither a field line (RFC 9112 \<section>5, @{const parses_field_line}) nor the empty line that ends the block, or ends it with a bare LF (RFC 9112 \<section>2.2, no leniency).
  Then no complete request is a prefix or an extension of the stream
  (@{text header_line_outside_grammar_stream_malformed}), because a request that parsed would have to split the stream at the same first LFs
  (@{text first_lf_unique}) and its line would be a field line.

  The theorem is the header-line counterpart of @{text request_line_outside_grammar_stream_malformed} (request line) and @{text bare_lf_stream_malformed}
  (bare LF in the request line).

  \<^bold>\<open>Section 2 (decoder side).\<close> A pending header is validated only when the next line arrives (deferred validation, @{text es_pending_header_unacceptable}); a line the decoder
  cannot take as a field line (@{text es_unacceptable_header_line}) makes the loop throw as soon as the following complete line has been read (@{text es_header_loop_rejects}).
  The link to the grammar is @{text es_non_field_line_rejected}, which rests on @{text es_field_line_agreement}.

  \<^bold>\<open>Section 3.\<close> @{text es_read_headers_throws_on_line_outside_grammar}: for every block of complete lines containing a line outside @{const parses_field_line}, followed by a complete
  line that forces the check, @{const netty_read_headers} throws (AF-22 assumed). It replaces the shape-based @{text es_read_headers_throws_on_bad_line}, which stays until the
  characterisation theorem makes it a corollary.

  \<^bold>\<open>Not covered (timeliness).\<close> Both directions need the defective line to be \<^emph>\<open>delimited\<close>: the spec says a stream is malformed as soon as the defective line end is
  seen, but the decoder notices a bad header line only when the next line is complete (deferred validation), and neither a malformed line without terminator nor a FIN in the
  initial states makes it fail.
\<close>

section \<open>1. A line that is neither a field line nor the end of the block makes the stream malformed\<close>

definition es_crlf_lines :: \<open>octet list list \<Rightarrow> octet list\<close> where
  \<open>es_crlf_lines block_lines = concat (map (\<lambda>line. line @ crlf_octets) block_lines)\<close>

text \<open>
  A \<^emph>\<open>defective line end\<close> is the content @{text z} of the stretch before the first LF that follows complete lines, when that stretch is not the end of a field line
  (@{text "field-line CRLF"}) and not the end of the block (@{text CRLF}): either it ends in CR and what precedes the CR is a non-empty line that is not a field line,
  or it does not end in CR (the LF is bare; this includes a lone LF).
\<close>

definition es_defective_line_end :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>es_defective_line_end z =
    ((\<exists>b. z = b @ [cr_octet] \<and> b \<noteq> [] \<and> (\<forall>name_value. \<not> parses_field_line b name_value)) \<or> z = [] \<or> last z \<noteq> cr_octet)\<close>

lemma es_field_line_name_no_lf: \<open>w \<in> lang field_name \<Longrightarrow> lf_octet \<notin> set w\<close>
  unfolding field_name_def by (rule not_lf_octets[OF octets_satisfy_lang[OF token_octets_are_not_lf]])

lemma es_lf_not_ows: \<open>\<not> ows_octet lf_octet\<close>
  unfolding ows_octet_def by eval

lemma es_field_line_no_lf:
  assumes \<open>parses_field_line line name_value\<close>
  shows \<open>lf_octet \<notin> set line\<close>
proof -
  obtain name field_val where nv: \<open>name_value = (name, field_val)\<close> by (cases name_value)
  from assms nv obtain ows1 ows2 where p: \<open>name \<in> lang field_name\<close> \<open>field_val \<in> lang field_value\<close> \<open>ows1 \<in> lang OWS\<close> \<open>ows2 \<in> lang OWS\<close>
    \<open>line = name @ colon_octet # ows1 @ field_val @ ows2\<close>
    by (auto elim: parses_field_line_E)
  have \<open>lf_octet \<notin> set name\<close> by (rule es_field_line_name_no_lf[OF p(1)])
  moreover have \<open>lf_octet \<notin> set field_val\<close> using es_field_value_iff p(2) by (auto simp: es_value_octet_def octet_code_def)
  moreover have \<open>lf_octet \<notin> set ows1\<close> \<open>lf_octet \<notin> set ows2\<close> using es_ows_iff_lang[of ows1] es_ows_iff_lang[of ows2] p(3,4) es_lf_not_ows by blast+
  ultimately show ?thesis using p(5) by (auto simp:)
qed

lemma es_header_block_peel:
  assumes \<open>\<forall>line \<in> set block_lines. line \<noteq> [] \<and> lf_octet \<notin> set line\<close> \<open>lf_octet \<notin> set z\<close> \<open>es_defective_line_end z\<close>
    \<open>\<forall>line \<in> set parsed. \<exists>name_value. parses_field_line line name_value\<close>
    \<open>es_crlf_lines block_lines @ z @ [lf_octet] @ rest = es_crlf_lines parsed @ crlf_octets @ body\<close>
  shows False
  using assms
proof (induction block_lines arbitrary: parsed)
  case Nil
  show ?case
  proof (cases parsed)
    case Nil
    with Nil.prems(5) have eq: \<open>z @ [lf_octet] @ rest = [cr_octet] @ [lf_octet] @ body\<close> by (simp add: es_crlf_lines_def)
    from first_lf_unique[OF Nil.prems(2) _ eq] have \<open>z = [cr_octet]\<close> by simp
    with Nil.prems(3) show False by (auto simp: es_defective_line_end_def)
  next
    case (Cons parsed_line parsed')
    then obtain name_value where pl: \<open>parses_field_line parsed_line name_value\<close> using Nil.prems(4) by auto
    have nolf: \<open>lf_octet \<notin> set (parsed_line @ [cr_octet])\<close> using es_field_line_no_lf[OF pl] by simp
    from Nil.prems(5) Cons have eq: \<open>z @ [lf_octet] @ rest = (parsed_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines parsed' @ crlf_octets @ body)\<close>
      by (simp add: es_crlf_lines_def)
    from first_lf_unique[OF Nil.prems(2) nolf eq] have z: \<open>z = parsed_line @ [cr_octet]\<close> .
    with Nil.prems(3) pl show False by (cases name_value) (auto simp: es_defective_line_end_def)
  qed
next
  case (Cons line block_lines')
  show ?case
  proof (cases parsed)
    case Nil
    from Cons.prems(1) have l: \<open>line \<noteq> []\<close> \<open>lf_octet \<notin> set line\<close> by simp_all
    from Nil Cons.prems(5) have eq: \<open>(line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines block_lines' @ z @ [lf_octet] @ rest) = [cr_octet] @ [lf_octet] @ body\<close>
      by (simp add: es_crlf_lines_def)
    from first_lf_unique[OF _ _ eq] l(2) have \<open>line @ [cr_octet] = [cr_octet]\<close> by simp
    with l(1) show False by simp
  next
    case (Cons parsed_line parsed')
    then obtain name_value where pl: \<open>parses_field_line parsed_line name_value\<close> using Cons.prems(4) by auto
    from Cons.prems(1) have l: \<open>line \<noteq> []\<close> \<open>lf_octet \<notin> set line\<close> by simp_all
    have nolf: \<open>lf_octet \<notin> set (parsed_line @ [cr_octet])\<close> using es_field_line_no_lf[OF pl] by simp
    from Cons Cons.prems(5) have eq: \<open>(line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines block_lines' @ z @ [lf_octet] @ rest) =
        (parsed_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines parsed' @ crlf_octets @ body)\<close>
      by (simp add: es_crlf_lines_def)
    from first_lf_unique[OF _ nolf eq] l(2) have \<open>line @ [cr_octet] = parsed_line @ [cr_octet]\<close> by simp
    with eq have rest_eq: \<open>es_crlf_lines block_lines' @ z @ [lf_octet] @ rest = es_crlf_lines parsed' @ crlf_octets @ body\<close> by simp
    show False
      by (rule Cons.IH[OF _ Cons.prems(2,3) _ rest_eq]) (use Cons.prems(1,4) Cons.prems(4) Cons in auto)
  qed
qed

theorem header_line_outside_grammar_stream_malformed:
  assumes \<open>lenient cfg = no_leniency\<close>
    \<open>raw = first_line @ crlf_octets @ es_crlf_lines block_lines @ z @ [lf_octet] @ rest\<close>
    \<open>lf_octet \<notin> set first_line\<close> \<open>\<forall>line \<in> set block_lines. line \<noteq> [] \<and> lf_octet \<notin> set line\<close>
    \<open>lf_octet \<notin> set z\<close> \<open>es_defective_line_end z\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  have key: \<open>\<not> complete_request cfg sel msg\<close> if rel: \<open>(\<exists>tail. raw = msg @ tail) \<or> (\<exists>ext. msg = raw @ ext)\<close> for msg
  proof
    assume \<open>complete_request cfg sel msg\<close>
    then obtain req where \<open>parses_request (normalise (lenient cfg) msg) req\<close> unfolding complete_request_def by blast
    with assms(1) have \<open>parses_request msg req\<close> by (simp only: normalise_no_leniency)
    then obtain parsed where
      m: \<open>req_method req \<in> lang method\<close> \<open>req_target req \<in> lang request_target\<close> \<open>req_version req \<in> lang HTTP_version\<close> and
      pf: \<open>list_all2 parses_field_line parsed (req_fields req)\<close> and
      msg: \<open>msg = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ crlf_octets @
              es_crlf_lines parsed @ crlf_octets @ req_body req\<close>
      unfolding parses_request_def es_crlf_lines_def by auto
    let ?l = \<open>req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req\<close>
    have nolf1: \<open>lf_octet \<notin> set (?l @ [cr_octet])\<close> using request_line_contains_no_lf[OF m] by simp
    have nolf2: \<open>lf_octet \<notin> set (first_line @ [cr_octet])\<close> using assms(3) by simp
    have parsed_ok: \<open>\<forall>line \<in> set parsed. \<exists>name_value. parses_field_line line name_value\<close>
      using pf by (induction rule: list_all2_induct) auto
    from rel show False
    proof
      assume \<open>\<exists>tail. raw = msg @ tail\<close>
      then obtain tail where raw: \<open>raw = msg @ tail\<close> by blast
      with msg assms(2) have eq: \<open>(first_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines block_lines @ z @ [lf_octet] @ rest) =
          (?l @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines parsed @ crlf_octets @ (req_body req @ tail))\<close> by simp
      from first_lf_unique[OF nolf2 nolf1 eq] have \<open>first_line @ [cr_octet] = ?l @ [cr_octet]\<close> .
      with eq have \<open>es_crlf_lines block_lines @ z @ [lf_octet] @ rest = es_crlf_lines parsed @ crlf_octets @ (req_body req @ tail)\<close> by simp
      from es_header_block_peel[OF assms(4,5,6) parsed_ok this]
      show False .
    next
      assume \<open>\<exists>ext. msg = raw @ ext\<close>
      then obtain ext where ext: \<open>msg = raw @ ext\<close> by blast
      with msg assms(2) have eq: \<open>(?l @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines parsed @ crlf_octets @ req_body req) =
          (first_line @ [cr_octet]) @ [lf_octet] @ (es_crlf_lines block_lines @ z @ [lf_octet] @ (rest @ ext))\<close> by simp
      from first_lf_unique[OF nolf1 nolf2 eq] have \<open>?l @ [cr_octet] = first_line @ [cr_octet]\<close> .
      then have hl: \<open>req_method req @ sp_octet # req_target req @ sp_octet # req_version req = first_line\<close> by simp
      from eq have \<open>es_crlf_lines parsed @ crlf_octets @ req_body req = es_crlf_lines block_lines @ z @ [lf_octet] @ (rest @ ext)\<close> by (simp add: hl)
      from es_header_block_peel[OF assms(4,5,6) parsed_ok this[symmetric]]
      show False .
    qed
  qed
  show ?thesis unfolding stream_malformed_def stream_incomplete_def stream_well_formed_def using key by blast
qed

section \<open>2. The decoder: a line that is not a field line makes the header loop throw\<close>

text \<open>
  \<^bold>\<open>Deferred validation.\<close> @{verbatim \<open>readHeaders\<close>} does not validate a header when it splits the line: the header is \<^emph>\<open>pending\<close> (fields @{verbatim \<open>name\<close>} and @{verbatim \<open>value\<close>}) and
  @{verbatim \<open>headers.add(name, value)\<close>}, which runs the name and the value validators, is called when the next non-continuation line arrives
  [HttpObjectDecoder.java:791-806] or after the empty line [HttpObjectDecoder.java:815-822]. A pending header is therefore \<^emph>\<open>unacceptable\<close>
  (@{text es_pending_header_unacceptable}) when one of the two validators rejects it; adding it then throws, whatever the headers collected so far.
  Two facts make the state persistent: the header parser does not touch the pending fields, and a value rejected by the value validator stays rejected when a continuation line
  is appended (@{text es_value_validator_rejects_extension}).

  \<^bold>\<open>An unacceptable line.\<close> A line is \<^emph>\<open>unacceptable\<close> for a variant (@{text es_unacceptable_header_line}) when the decoder cannot take it as a field line, i.e. @{text splitHeader} throws or the
  header it returns fails the validators (@{text es_decoder_rejects_line}; this is the verdict of @{const es_decoder_field_line}), and moreover it cannot be taken for a continuation
  line of the previous header: the continuation case (a line starting with SP or HTAB while a header is pending) is rejected by AF-22 (@{const netty_fix_obs_fold}); in the as-shipped
  variant such a line is appended to the pending value, so it is unacceptable only if it does not start with SP or HTAB. Theorem @{text es_non_field_line_rejected} links the
  decoder to the grammar: a line outside @{const parses_field_line} is rejected by the decoder, by @{text es_field_line_agreement}.

  \<^bold>\<open>The loop.\<close> @{text es_header_loop_rejects}: if a line of the loop is unacceptable and the line that follows the lines is complete (CRLF-terminated) and forces the check of the pending header
  (it is the empty line, or it is not taken as a continuation line), the loop throws, and the parsed request line is untouched. This generalises
  @{text es_header_loop_throws_on_bad_line} (a shape-based, hand-picked class of bad lines) to every line outside the grammar. The completeness of the following line is needed because of the
  deferral: a bad last line is only noticed when the next line, or the empty line, has arrived (see the open question about timeliness in the report of this theory).
\<close>

definition es_header_unacceptable :: \<open>netty_header_name \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>es_header_unacceptable name value = (netty_default_name_validator name \<noteq> None \<or> netty_default_value_validator value \<noteq> None)\<close>

definition es_pending_header_unacceptable :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>es_pending_header_unacceptable st = (\<exists>name. netty_ds_name st = Some name \<and> es_header_unacceptable name (netty_ds_value st))\<close>

lemma es_value_validator_rejects_extension:
  assumes \<open>netty_default_value_validator v \<noteq> None\<close>
  shows \<open>netty_default_value_validator (v @ extra) \<noteq> None\<close>
proof (cases v)
  case Nil
  with assms es_value_validator_accepts_iff[of v] show ?thesis by simp
next
  case (Cons c cs)
  show ?thesis
  proof
    assume none: \<open>netty_default_value_validator (v @ extra) = None\<close>
    from none Cons es_value_validator_accepts_iff[of \<open>v @ extra\<close>]
    have \<open>33 \<le> octet_code c \<and> octet_code c \<noteq> 127 \<and> (\<forall>d \<in> set cs. \<not> ((octet_code d < 32 \<and> octet_code d \<noteq> 9) \<or> octet_code d = 127))\<close> by simp
    then have \<open>netty_default_value_validator v = None\<close> using es_value_validator_accepts_iff[of v] Cons by auto
    with assms show False by simp
  qed
qed

lemma es_add_pending_header_unacceptable_fails:
  assumes \<open>es_pending_header_unacceptable st\<close>
  shows \<open>\<exists>st1 exception. netty_add_pending_header st = Netty_st_fails st1 exception\<close>
  using assms
  by (auto simp: es_pending_header_unacceptable_def es_header_unacceptable_def netty_add_pending_header_def netty_headers_add_def
      netty_headers_add_with_def split: option.splits)

lemma es_handle_line_keeps_unacceptable:
  assumes \<open>es_pending_header_unacceptable st\<close> \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close>
  shows \<open>es_pending_header_unacceptable st1\<close>
proof -
  have continuation: \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd header_line)\<close>
  proof (rule ccontr)
    assume \<open>\<not> ?thesis\<close>
    from es_add_pending_header_unacceptable_fails[OF assms(1)]
    obtain st2 exception where \<open>netty_add_pending_header st = Netty_st_fails st2 exception\<close> by blast
    with \<open>\<not> ?thesis\<close> assms(2) show False by (simp add: netty_read_headers_handle_line_def netty_st_bind_def)
  qed
  then have st1: \<open>st1 = st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) header_line \<rparr>\<close>
    using assms(2) by (simp add: netty_read_headers_handle_line_def)
  obtain name where nm: \<open>netty_ds_name st = Some name\<close> \<open>es_header_unacceptable name (netty_ds_value st)\<close>
    using assms(1) unfolding es_pending_header_unacceptable_def by blast
  have ext: \<open>netty_default_value_validator (netty_ds_value st) \<noteq> None \<Longrightarrow>
      netty_default_value_validator (netty_append_continuation_line (netty_ds_value st) header_line) \<noteq> None\<close>
    unfolding netty_append_continuation_line_def Let_def by (rule es_value_validator_rejects_extension)
  show ?thesis
    unfolding es_pending_header_unacceptable_def es_header_unacceptable_def
    using nm ext unfolding es_header_unacceptable_def by (auto simp: st1)
qed

definition es_decoder_rejects_line :: \<open>int list \<Rightarrow> bool\<close> where
  \<open>es_decoder_rejects_line header_line =
    (\<exists>exception. netty_bind (netty_split_header True header_line) (\<lambda>nv.
       netty_bind (netty_headers_add [] (fst nv) (snd nv)) (\<lambda>_. Netty_returns nv)) = Netty_throws exception)\<close>

definition es_unacceptable_header_line :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_unacceptable_header_line variant header_line =
    (header_line \<noteq> [] \<and> es_decoder_rejects_line header_line \<and> (netty_fix_obs_fold variant \<or> \<not> netty_is_continuation_line True (hd header_line)))\<close>

lemma es_non_field_line_rejected:
  assumes \<open>\<forall>name_value. \<not> parses_field_line line name_value\<close>
  shows \<open>es_decoder_rejects_line (netty_bytes_of_string line)\<close>
proof (cases \<open>es_decoder_field_line line\<close>)
  case (Netty_returns nv)
  then obtain name_bytes field_val where \<open>es_decoder_field_line line = Netty_returns (name_bytes, field_val)\<close> by (cases nv) auto
  with es_field_line_agreement[of line] obtain name field_val' where \<open>parses_field_line line (name, field_val')\<close> by blast
  with assms show ?thesis by blast
next
  case (Netty_throws exception)
  then show ?thesis unfolding es_decoder_rejects_line_def es_decoder_field_line_def by blast
qed

lemma es_handle_line_checked_unacceptable_line:
  assumes \<open>es_unacceptable_header_line variant header_line\<close> \<open>netty_read_headers_handle_line_checked variant st header_line = Netty_st_ok st1\<close>
  shows \<open>es_pending_header_unacceptable st1\<close>
proof -
  have not_continuation: \<open>\<not> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd header_line)\<close>
    using assms unfolding es_unacceptable_header_line_def netty_read_headers_handle_line_checked_def
    by (auto simp: netty_is_continuation_line_def split: if_splits)
  from assms(2) have handled: \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close>
    by (cases rule: netty_read_headers_handle_line_checked_cases[of variant st header_line]) auto
  from assms(1) obtain exception where rejects:
    \<open>netty_bind (netty_split_header True header_line) (\<lambda>nv. netty_bind (netty_headers_add [] (fst nv) (snd nv)) (\<lambda>_. Netty_returns nv)) = Netty_throws exception\<close>
    unfolding es_unacceptable_header_line_def es_decoder_rejects_line_def by blast
  show ?thesis
  proof (cases \<open>netty_split_header True header_line\<close>)
    case (Netty_returns nv)
    then obtain name field_val where nv: \<open>nv = (name, field_val)\<close> by (cases nv) auto
    from rejects Netty_returns nv have \<open>netty_headers_add [] name field_val = Netty_throws exception\<close>
      by (auto simp: netty_bind_def split: netty_result.splits)
    then have unacceptable: \<open>es_header_unacceptable name field_val\<close>
      by (auto simp: es_header_unacceptable_def netty_headers_add_def netty_headers_add_with_def split: option.splits)
    from handled not_continuation Netty_returns nv
    show ?thesis
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def netty_is_decoding_request_def es_pending_header_unacceptable_def
          unacceptable split: netty_st_result.splits netty_result.splits)
  next
    case (Netty_throws e)
    with handled not_continuation show ?thesis
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def netty_is_decoding_request_def split: netty_st_result.splits netty_result.splits)
  qed
qed

definition es_line_forces_check :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_line_forces_check variant next_line =
    (next_line = [] \<or> netty_fix_obs_fold variant \<or> \<not> netty_is_continuation_line True (hd next_line))\<close>

lemma es_handle_line_checked_forced_fails:
  assumes \<open>es_pending_header_unacceptable st\<close> \<open>next_line \<noteq> []\<close> \<open>es_line_forces_check variant next_line\<close>
  shows \<open>\<exists>st1 exception. netty_read_headers_handle_line_checked variant st next_line = Netty_st_fails st1 exception\<close>
proof (cases \<open>netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd next_line)\<close>)
  case True
  then show ?thesis by (auto simp: netty_read_headers_handle_line_checked_def)
next
  case False
  with assms(3) assms(2) have \<open>\<not> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd next_line)\<close>
    by (auto simp: es_line_forces_check_def netty_is_continuation_line_def)
  with False es_add_pending_header_unacceptable_fails[OF assms(1)]
  show ?thesis
    by (auto simp: netty_read_headers_handle_line_checked_def netty_read_headers_handle_line_def netty_st_bind_def)
qed

lemma es_header_loop_rejects:
  assumes \<open>\<forall>header_line \<in> set (line # rest). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close> \<open>10 \<notin> set next_line\<close> \<open>es_line_forces_check variant next_line\<close>
    \<open>netty_ds_buffer st = es_encode_header_lines rest @ next_line @ 13 # 10 # tail\<close> \<open>length rest + 2 \<le> fuel\<close>
    \<open>es_pending_header_unacceptable st \<or> (\<exists>header_line \<in> set (line # rest). es_unacceptable_header_line variant header_line)\<close>
  shows \<open>\<exists>st1 exception. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_throws exception) \<and> es_message_line st1 = es_message_line st\<close>
  using assms
proof (induction rest arbitrary: line st fuel)
  case Nil
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  from Nil.prems(5) fuel obtain fuel_rest where fuel_left: \<open>fuel_left = Suc fuel_rest\<close> by (cases fuel_left) auto
  have ne: \<open>line \<noteq> []\<close> using Nil.prems(1) by simp
  show ?case
  proof (cases rule: netty_read_headers_handle_line_checked_cases[of variant st line])
    case (fails st1 exception)
    with Nil fuel es_handle_line_checked_message_line[of variant st line st1 exception]
    show ?thesis by simp
  next
    case (ok st1)
    then have handled: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close> by simp
    note ok_checked = ok(1)
    have unacceptable: \<open>es_pending_header_unacceptable st1\<close>
      using Nil.prems(6)
    proof
      assume \<open>es_pending_header_unacceptable st\<close>
      from es_handle_line_keeps_unacceptable[OF this handled]
      show ?thesis .
    next
      assume \<open>\<exists>header_line \<in> set [line]. es_unacceptable_header_line variant header_line\<close>
      with es_handle_line_checked_unacceptable_line[of variant line st st1] ok_checked
      show ?thesis by auto
    qed
    have buffer: \<open>netty_ds_buffer st1 = next_line @ 13 # 10 # tail\<close>
      using es_handle_line_keeps_buffer[OF handled] Nil.prems(4) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of next_line st1 _ config st2 outcome] Nil.prems(2) buffer step
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line next_line \<and> netty_ds_buffer st2 = tail\<close> by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      with fuel ne ok_checked handled step es_handle_line_message_line[of st line st1] es_header_parser_step_message_line[OF step]
      show ?thesis by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line next_line\<close>
      have unacceptable2: \<open>es_pending_header_unacceptable st2\<close>
        using unacceptable es_header_parser_step_keeps_name_and_value[OF step] by (simp add: es_pending_header_unacceptable_def)
      have message2: \<open>es_message_line st2 = es_message_line st\<close>
        using es_handle_line_message_line[of st line st1] handled es_header_parser_step_message_line[OF step] by simp
      show ?thesis
      proof (cases \<open>next_line = []\<close>)
        case True
        from es_add_pending_header_unacceptable_fails[OF unacceptable2]
        obtain st3 exception where finish_fails: \<open>netty_add_pending_header st2 = Netty_st_fails st3 exception\<close> by blast
        have \<open>es_message_line st3 = es_message_line st\<close>
          using es_add_pending_header_message_line(2)[OF finish_fails] message2 by simp
        then show ?thesis
          using fuel fuel_left ne ok_checked handled step outcome True finish_fails
          by (auto simp: netty_read_headers_finish_def netty_st_bind_def)
      next
        case False
        from es_handle_line_checked_forced_fails[OF unacceptable2 False Nil.prems(3)]
        obtain st3 exception where forced: \<open>netty_read_headers_handle_line_checked variant st2 next_line = Netty_st_fails st3 exception\<close> by blast
        have \<open>es_message_line st3 = es_message_line st\<close>
          using es_handle_line_checked_message_line[OF forced] message2 by simp
        then show ?thesis
          using fuel fuel_left ne ok_checked handled step outcome False forced by auto
      qed
    qed
  qed
next
  case (Cons following_line rest)
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  have ne: \<open>line \<noteq> []\<close> using Cons.prems(1) by simp
  show ?case
  proof (cases rule: netty_read_headers_handle_line_checked_cases[of variant st line])
    case (fails st1 exception)
    with Cons fuel es_handle_line_checked_message_line[of variant st line st1 exception]
    show ?thesis by simp
  next
    case (ok st1)
    then have handled: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close> by simp
    note ok_checked = ok(1)
    have buffer: \<open>netty_ds_buffer st1 = following_line @ 13 # 10 # (es_encode_header_lines rest @ next_line @ 13 # 10 # tail)\<close>
      using es_handle_line_keeps_buffer[OF handled] Cons.prems(4) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of following_line st1 _ config st2 outcome] buffer step Cons.prems(1)
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or>
        outcome = Netty_parse_line following_line \<and> netty_ds_buffer st2 = es_encode_header_lines rest @ next_line @ 13 # 10 # tail\<close> by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      with fuel ne ok_checked handled step es_handle_line_message_line[of st line st1] es_header_parser_step_message_line[OF step]
      show ?thesis by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line following_line\<close> \<open>netty_ds_buffer st2 = es_encode_header_lines rest @ next_line @ 13 # 10 # tail\<close>
      have invariant: \<open>es_pending_header_unacceptable st2 \<or> (\<exists>header_line \<in> set (following_line # rest). es_unacceptable_header_line variant header_line)\<close>
      proof -
        have \<open>es_pending_header_unacceptable st1 \<or> (\<exists>header_line \<in> set (following_line # rest). es_unacceptable_header_line variant header_line)\<close>
          using Cons.prems(6)
        proof
          assume \<open>es_pending_header_unacceptable st\<close>
          from es_handle_line_keeps_unacceptable[OF this handled]
          show ?thesis by blast
        next
          assume \<open>\<exists>header_line \<in> set (line # following_line # rest). es_unacceptable_header_line variant header_line\<close>
          then obtain header_line where hl: \<open>header_line \<in> set (line # following_line # rest)\<close> \<open>es_unacceptable_header_line variant header_line\<close> by blast
          show ?thesis
          proof (cases \<open>header_line = line\<close>)
            case True
            with hl(2) es_handle_line_checked_unacceptable_line[of variant line st st1] ok_checked
            show ?thesis by blast
          next
            case False
            with hl show ?thesis by auto
          qed
        qed
        then show ?thesis
          using es_header_parser_step_keeps_name_and_value[OF step] by (auto simp: es_pending_header_unacceptable_def)
      qed
      obtain st3 exception where recursive: \<open>netty_read_headers_loop variant config fuel_left st2 following_line = (st3, Netty_headers_throws exception)\<close>
        \<open>es_message_line st3 = es_message_line st2\<close>
        using Cons.IH[of following_line st2 fuel_left] Cons.prems(1,2,3,5) fuel outcome(2) invariant by auto
      show ?thesis
        using fuel ne ok_checked handled step outcome(1) recursive es_handle_line_message_line[of st line st1] es_header_parser_step_message_line[OF step] by auto
    qed
  qed
qed

section \<open>3. The whole of readHeaders on a block with a line outside the grammar\<close>

text \<open>
  The block as the client sends it (@{const es_crlf_lines}, octets) and as the decoder sees it (@{const es_encode_header_lines}, signed bytes) are the same thing
  (@{text es_encode_header_lines_of_octets}). @{text es_read_headers_throws_on_line_outside_grammar} generalises @{text es_read_headers_throws_on_bad_line}: whichever
  line of the block is outside @{const parses_field_line}, @{const netty_read_headers} throws, provided the line after the block lines is complete and forces the check
  of the pending header (@{const es_line_forces_check}; for the strict variant, where AF-22 rejects every continuation line, this is every complete line), and the variant has AF-22
  (a line outside the grammar that starts with SP or HTAB is otherwise taken as a continuation line by the as-shipped decoder). The theorem is stated for
  every buffer that holds the block, that line and a CRLF, followed by anything.
\<close>

lemma es_encode_header_lines_of_octets:
  \<open>es_encode_header_lines (map netty_bytes_of_string block_lines) = netty_bytes_of_string (es_crlf_lines block_lines)\<close>
  by (induction block_lines) (auto simp: es_encode_header_lines_def es_crlf_lines_def netty_bytes_of_string_def es_netty_byte_of_crlf)

theorem es_read_headers_throws_on_line_outside_grammar:
  assumes \<open>\<forall>header_line \<in> set block_lines. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close>
    \<open>\<exists>header_line \<in> set block_lines. \<forall>name_value. \<not> parses_field_line header_line name_value\<close>
    \<open>lf_octet \<notin> set next_line\<close> \<open>es_line_forces_check variant (netty_bytes_of_string next_line)\<close> \<open>netty_fix_obs_fold variant\<close>
    \<open>netty_ds_buffer st = netty_bytes_of_string (es_crlf_lines block_lines @ next_line @ crlf_octets @ tail)\<close>
  shows \<open>\<exists>st1 exception. netty_read_headers variant config st = (st1, Netty_headers_throws exception) \<and> es_message_line st1 = es_message_line st\<close>
proof -
  obtain first_line rest where block: \<open>block_lines = first_line # rest\<close> using assms(2) by (cases block_lines) auto
  let ?bytes = netty_bytes_of_string
  have nolf: \<open>\<forall>header_line \<in> set (?bytes first_line # map ?bytes rest). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    using assms(1) block by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
  have nolf_next: \<open>10 \<notin> set (?bytes next_line)\<close> using assms(3) by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
  have unacceptable: \<open>\<exists>header_line \<in> set (?bytes first_line # map ?bytes rest). es_unacceptable_header_line variant header_line\<close>
  proof -
    from assms(2) block obtain bad_line where bad: \<open>bad_line \<in> set block_lines\<close> \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close> by auto
    have \<open>es_unacceptable_header_line variant (?bytes bad_line)\<close>
      using es_non_field_line_rejected[OF bad(2)] assms(1,5) bad(1)
      by (auto simp: es_unacceptable_header_line_def netty_bytes_of_string_def)
    with bad(1) block show ?thesis by auto
  qed
  have encoded: \<open>netty_ds_buffer st = ?bytes first_line @ 13 # 10 # (es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail)\<close>
    using assms(6) block es_encode_header_lines_of_octets[of rest]
    by (simp add: es_crlf_lines_def netty_bytes_of_string_def es_netty_byte_of_crlf)
  have length_bound: \<open>length rest + 2 \<le> length (es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail) + 1\<close>
    using es_encode_header_lines_length[of \<open>map ?bytes rest\<close>] nolf by auto
  obtain st1 outcome where step: \<open>netty_header_parser_step config st = (st1, outcome)\<close> by fastforce
  from es_header_parser_step_crlf_line[of \<open>?bytes first_line\<close> st _ config st1 outcome] nolf encoded step
  have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or>
      outcome = Netty_parse_line (?bytes first_line) \<and> netty_ds_buffer st1 = es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail\<close> by simp
  then show ?thesis
  proof (elim disjE conjE exE)
    fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
    with step es_header_parser_step_message_line[OF step]
    show ?thesis by (auto simp: netty_read_headers_def)
  next
    assume outcome: \<open>outcome = Netty_parse_line (?bytes first_line)\<close>
      \<open>netty_ds_buffer st1 = es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail\<close>
    have \<open>\<exists>st2 exception. netty_read_headers_loop variant config (length (netty_ds_buffer st1) + 1) st1 (?bytes first_line) = (st2, Netty_headers_throws exception) \<and>
        es_message_line st2 = es_message_line st1\<close>
      by (rule es_header_loop_rejects[where rest = \<open>map ?bytes rest\<close> and next_line = \<open>?bytes next_line\<close> and tail = \<open>?bytes tail\<close>])
         (use nolf nolf_next assms(4) outcome(2) length_bound unacceptable in \<open>auto simp: outcome(2)\<close>)
    then show ?thesis using step outcome(1) es_header_parser_step_message_line[OF step] by (auto simp: netty_read_headers_def)
  qed
qed

end
