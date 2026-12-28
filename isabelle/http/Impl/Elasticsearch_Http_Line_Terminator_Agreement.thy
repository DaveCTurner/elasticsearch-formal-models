theory Elasticsearch_Http_Line_Terminator_Agreement
  imports Elasticsearch_Http_Conformance_C1_Bridge "../Requirements/Bare_LF_Stream"
begin

section \<open>Overview\<close>

text \<open>
  Characterisation of C1, first component: \<^emph>\<open>line terminators\<close>. For arbitrary bytes at the start of the stream (no ``clean head'' assumption) the strict specification
  (@{const no_leniency}) and the decoder with assumed fixes agree on which line terminators are acceptable. The specification side is not a new definition: it is
  @{const stream_malformed}, the existing classification of streams, derived from the grammar of the request.

  RFC 9112 \<section>2.2: @{verbatim \<open>HTTP-message   = start-line CRLF *( field-line CRLF ) CRLF [ message-body ]\<close>}, and ``a recipient MAY recognize a single LF as a line
  terminator and ignore any preceding CR'' (the leniency that @{const no_leniency} switches off); ``a sender MUST NOT generate a bare CR''.

  \<^enum> Section 1, specification side. A stream whose first octet is CR (@{text leading_cr_stream_malformed}) or LF (@{text leading_lf_stream_malformed}) is malformed. RFC 9112 \<section>2.2:
    ``a server that is expecting to receive and parse a request-line SHOULD ignore at least one empty line (CRLF) received prior to the request-line''; the target here
    is the strict parser, so the grammar (which has no such empty line) decides, and the lemma is derived from it. A stream whose first LF has no CR before it is malformed
    (@{thm bare_lf_stream_malformed}, existing).
  \<^enum> Section 2, decoder side, header parser. On a buffer whose first LF has no CR before it, the strict-check header parser throws (@{text es_header_parser_throws_on_bare_lf}); the
    Java is @{verbatim \<open>HttpObjectDecoder.HeaderParser.parse\<close>} with @{verbatim \<open>strictCRLFCheck\<close>}.
  \<^enum> Section 3, decoder side, request-line stage. With the AF-20 fix a leading CR or LF fails the stage (@{text es_decoder_rejects_leading_cr_or_lf}); a bare LF in the first line
    fails it (@{text es_decoder_rejects_bare_lf_in_first_line}). Both fail with no message pending, so the failed head is the HTTP/1.0 invalid message, which the pipeline
    answers with 400 and close.
  \<^enum> Section 4, agreement: the combined theorems (@{text es_leading_cr_or_lf_agreement}, @{text es_bare_lf_in_first_line_agreement}) state both sides together.
\<close>

section \<open>1. Specification side\<close>

text \<open>
  A complete request starts with its method, a non-empty token, whose first octet is a @{text tchar}: neither CR nor LF.
\<close>

lemma es_method_octets_not_cr_or_lf: \<open>octets_satisfy (\<lambda>c. c \<noteq> cr_octet \<and> c \<noteq> lf_octet) method\<close>
  unfolding method_def token_def tchar_def by eval

lemma es_parses_request_first_octet:
  assumes \<open>parses_request raw req\<close>
  obtains first_octet rest where \<open>raw = first_octet # rest\<close> \<open>first_octet \<noteq> cr_octet\<close> \<open>first_octet \<noteq> lf_octet\<close>
proof -
  from assms obtain lines where
    m: \<open>req_method req \<in> lang method\<close> and
    raw: \<open>raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def by blast
  have \<open>[] \<notin> lang method\<close> unfolding lang_iff_rm by eval
  then have nonempty: \<open>req_method req \<noteq> []\<close> using m by auto
  then obtain first_octet others where fm: \<open>req_method req = first_octet # others\<close> by (cases \<open>req_method req\<close>) auto
  have \<open>\<forall>c \<in> set (req_method req). c \<noteq> cr_octet \<and> c \<noteq> lf_octet\<close>
    by (rule octets_satisfy_lang[OF es_method_octets_not_cr_or_lf m])
  with fm have \<open>first_octet \<noteq> cr_octet\<close> \<open>first_octet \<noteq> lf_octet\<close> by auto
  have eq: \<open>raw = first_octet # (others @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req)\<close> using raw fm by simp
  from eq \<open>first_octet \<noteq> cr_octet\<close> \<open>first_octet \<noteq> lf_octet\<close>
  show thesis by (rule that)
qed

text \<open>
  A complete request, without the bare-CR/LF leniency, does not start with CR or LF; neither does any stream of which it is a prefix or an extension.
\<close>

lemma es_complete_request_first_octet:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>complete_request cfg sel msg\<close>
  obtains first_octet rest where \<open>msg = first_octet # rest\<close> \<open>first_octet \<noteq> cr_octet\<close> \<open>first_octet \<noteq> lf_octet\<close>
proof -
  from assms(2) obtain req where \<open>parses_request (normalise (lenient cfg) msg) req\<close> unfolding complete_request_def by blast
  with assms(1) have \<open>parses_request msg req\<close> by (simp only: normalise_no_leniency)
  from es_parses_request_first_octet[OF this] obtain first_octet rest where \<open>msg = first_octet # rest\<close> \<open>first_octet \<noteq> cr_octet\<close> \<open>first_octet \<noteq> lf_octet\<close> .
  then show thesis by (rule that)
qed

theorem leading_cr_stream_malformed:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>raw = cr_octet # rest\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  have key: \<open>\<not> complete_request cfg sel msg\<close> if rel: \<open>(\<exists>tail. raw = msg @ tail) \<or> (\<exists>ext. msg = raw @ ext)\<close> for msg
  proof
    assume \<open>complete_request cfg sel msg\<close>
    from es_complete_request_first_octet[OF assms(1) this]
    obtain first_octet others where
      msg: \<open>msg = first_octet # others\<close> \<open>first_octet \<noteq> cr_octet\<close> .
    from rel show False
    proof
      assume \<open>\<exists>tail. raw = msg @ tail\<close>
      with msg assms(2) show False by auto
    next
      assume \<open>\<exists>ext. msg = raw @ ext\<close>
      with msg assms(2) show False by auto
    qed
  qed
  show ?thesis unfolding stream_malformed_def stream_incomplete_def stream_well_formed_def using key by blast
qed

theorem leading_lf_stream_malformed:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>raw = lf_octet # rest\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
  using bare_lf_stream_malformed[OF assms(1), of raw \<open>[]\<close> rest] assms(2) by simp

section \<open>2. The header parser and a bare LF\<close>

text \<open>
  With a strict CRLF check (the ES setting under the assumed fixes, @{const netty_default_strict_crlf_check}), the first LF of the buffer ends the parse; if no CR precedes it,
  or it is the first byte, the parser throws. If that LF lies beyond the window that the parser examines, the line is longer than the maximum length and it throws as well.

  [HttpObjectDecoder.java, HeaderParser.parse]
  @{verbatim \<open>        int lfIndex = buffer.indexOf(readerIndex, toIndexExclusive, HttpConstants.LF);
        if (lfIndex == -1) {
            if (readableBytes > maxBodySize) {
                // TODO: Respond with Bad Request and discard the traffic
                //    or close the connection.
                //       No need to notify the upstream handlers - just log.
                //       If decoding a response, just throw an exception.
                throw newException(maxLength);
            }
            return null;
        }
        int endOfSeqIncluded;
        if (lfIndex > readerIndex && buffer.getByte(lfIndex - 1) == HttpConstants.CR) {
            // Drop CR if we had a CRLF pair
            endOfSeqIncluded = lfIndex - 1;
        } else if (strictCRLFCheck != null) {
            throw strictCRLFCheck;
        } else {
            endOfSeqIncluded = lfIndex;
        }\<close>}
\<close>

lemma es_header_parser_throws_on_bare_lf:
  assumes \<open>10 \<notin> set u\<close> \<open>u = [] \<or> last u \<noteq> 13\<close>
  shows \<open>\<exists>exception. netty_pr_outcome (netty_header_parser_parse new_exception parser (u @ 10 # rest) (Some strict_exception)) = Netty_parse_throws exception\<close>
proof (cases \<open>Suc (length u) \<le> min (netty_hp_max_length parser - netty_hp_size parser + 2) (length (u @ 10 # rest))\<close>)
  case True
  then obtain extra where w: \<open>min (netty_hp_max_length parser - netty_hp_size parser + 2) (length (u @ 10 # rest)) = Suc (length u + extra)\<close>
    by (rule_tac extra = \<open>min (netty_hp_max_length parser - netty_hp_size parser + 2) (length (u @ 10 # rest)) - Suc (length u)\<close> in that) simp
  have prefix: \<open>takeWhile (\<lambda>byte. byte \<noteq> 10) (u @ 10 # take extra rest) = u\<close>
    using assms(1) by (subst takeWhile_append2) auto
  have found: \<open>netty_buffer_index_of (u @ 10 # rest) 0 (min (netty_hp_max_length parser - netty_hp_size parser + 2) (length (u @ 10 # rest))) 10 = Some (length u)\<close>
    unfolding netty_buffer_index_of_def netty_first_index_def by (simp only: w) (use prefix in simp)
  have notcr: \<open>\<not> (0 < length u \<and> (u @ 10 # rest) ! (length u - 1) = 13)\<close>
  proof (cases u rule: rev_cases)
    case Nil then show ?thesis by simp
  next
    case (snoc ys y)
    then show ?thesis using assms(2) by (simp add: nth_append)
  qed
  have notcr0: \<open>length u \<le> Suc 0 \<longrightarrow> u = [] \<or> (u @ 10 # rest) ! 0 \<noteq> 13\<close>
    using assms(2) by (cases u rule: rev_cases) auto
  show ?thesis
    unfolding netty_header_parser_parse_def Let_def by (simp only: add_0_left found) (use notcr notcr0 in simp)
next
  case False
  then have window: \<open>min (netty_hp_max_length parser - netty_hp_size parser + 2) (length (u @ 10 # rest)) = netty_hp_max_length parser - netty_hp_size parser + 2\<close>
    and small: \<open>netty_hp_max_length parser - netty_hp_size parser + 2 \<le> length u\<close> by auto
  have \<open>10 \<notin> set (take (netty_hp_max_length parser - netty_hp_size parser + 2) (u @ 10 # rest))\<close>
    using assms(1) small by (auto simp: take_append dest: in_set_takeD)
  then show ?thesis using window small
    by (simp add: netty_header_parser_parse_def Let_def netty_buffer_index_of_def netty_first_index_def)
qed

section \<open>3. The request-line stage\<close>

text \<open>
  AF-20: with the fix, the stage rejects a buffer that starts with CR or LF.
\<close>

lemma es_decoder_rejects_leading_cr_or_lf:
  assumes \<open>netty_fix_leading_crlf variant\<close> \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message st = None\<close>
    \<open>netty_ds_buffer st = first_byte # rest\<close> \<open>first_byte = 13 \<or> first_byte = 10\<close>
  shows \<open>es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
  using assms
  by (intro es_initial_stage_failed_I[where exception = \<open>Illegal_argument_exception ''AF-20: leading CR or LF''\<close>])
    (auto simp: netty_decode_read_initial_def netty_leading_crlf_rejected_assumed_fix_af_20_def netty_invalid_message_def)

text \<open>
  A bare LF in the first line: the first byte is not CR or LF (those are skipped, or rejected by AF-20, see above), the first LF has no CR before it, and the strict check
  is on.
\<close>

lemma es_decoder_rejects_bare_lf_in_first_line:
  assumes \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message st = None\<close> \<open>netty_ds_buffer st = u @ 10 # rest\<close>
    \<open>u \<noteq> []\<close> \<open>hd u \<noteq> 13\<close> \<open>hd u \<noteq> 10\<close> \<open>10 \<notin> set u\<close> \<open>last u \<noteq> 13\<close> \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close>
  shows \<open>es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
proof -
  obtain first_byte later where u: \<open>u = first_byte # later\<close> using assms(4) by (cases u) auto
  have not_af20: \<open>\<not> netty_leading_crlf_rejected_assumed_fix_af_20 variant st\<close>
    using assms(3,5,6) u by (auto simp: netty_leading_crlf_rejected_assumed_fix_af_20_def)
  have first: \<open>netty_for_each_byte netty_find_non_crlf (first_byte # later @ 10 # rest)
      (min (netty_hp_max_length (netty_ds_line_parser st)) (length (first_byte # later @ 10 # rest))) = Some 0\<close>
    using assms u by (intro es_for_each_byte_first_non_crlf) auto
  have throws: \<open>\<exists>exception. netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse (netty_ds_line_parser st) True (netty_ds_buffer st) (Some strict_exception))) = Netty_parse_throws exception\<close>
  proof (cases \<open>netty_character_is_iso_control (first_byte mod 256)\<close>)
    case True
    with first assms(3) u show ?thesis by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
  next
    case False
    have \<open>last (first_byte # later) \<noteq> 13\<close> using assms(8) u by simp
    from es_header_parser_throws_on_bare_lf[OF assms(7)[unfolded u] disjI2[OF this], of netty_line_parser_new_exception \<open>netty_header_parser_reset (netty_ds_line_parser st)\<close> rest strict_exception]
    show ?thesis using False first assms(3) u by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
  qed
  then obtain exception where outcome: \<open>netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse (netty_ds_line_parser st) True (netty_ds_buffer st) (Some strict_exception))) = Netty_parse_throws exception\<close> ..
  show ?thesis
    unfolding es_initial_stage_failed_def netty_decode_read_initial_def
    using not_af20 outcome assms(1,2,10)
    by (simp add: Let_def) (intro conjI impI; (rule exI, rule conjI, rule exI, rule refl, simp))
qed

section \<open>4. Agreement\<close>

text \<open>
  For a stream that starts with CR or LF: the strict specification classes it as malformed, and the decoder with the AF-20 fix fails the request-line stage. Without the fix
  (as-shipped) the decoder skips the bytes, which is the divergence (AF-20).
\<close>

theorem es_leading_cr_or_lf_agreement:
  assumes \<open>raw = first_octet # rest\<close> \<open>first_octet = cr_octet \<or> first_octet = lf_octet\<close>
  shows \<open>stream_malformed default_config enabled_default raw\<close>
    \<open>netty_fix_leading_crlf variant \<Longrightarrow> netty_ds_state st = Netty_skip_initial_line_chars \<Longrightarrow> netty_ds_message st = None \<Longrightarrow>
       netty_ds_buffer st = netty_bytes_of_string raw \<Longrightarrow> es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
proof -
  have len: \<open>lenient default_config = no_leniency\<close> by (simp add: default_config_def)
  from assms(2) show \<open>stream_malformed default_config enabled_default raw\<close>
    using leading_cr_stream_malformed[OF len, of raw rest] leading_lf_stream_malformed[OF len, of raw rest] assms(1) by auto
  show \<open>netty_fix_leading_crlf variant \<Longrightarrow> netty_ds_state st = Netty_skip_initial_line_chars \<Longrightarrow> netty_ds_message st = None \<Longrightarrow>
       netty_ds_buffer st = netty_bytes_of_string raw \<Longrightarrow> es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
    using assms es_decoder_rejects_leading_cr_or_lf[of variant st \<open>netty_byte_of_octet first_octet\<close> \<open>netty_bytes_of_string rest\<close> config]
    by (auto simp: netty_bytes_of_string_def es_netty_byte_cr es_netty_byte_lf)
qed

text \<open>
  For a stream whose first line (up to the first LF) is not preceded by a CR and is not empty and does not start with CR: the strict specification classes it as malformed,
  and the decoder fails the request-line stage, as shipped or with fixes.
\<close>

theorem es_bare_lf_in_first_line_agreement:
  assumes \<open>raw = u @ [lf_octet] @ b\<close> \<open>lf_octet \<notin> set u\<close> \<open>u \<noteq> []\<close> \<open>last u \<noteq> cr_octet\<close> \<open>hd u \<noteq> cr_octet\<close>
  shows \<open>stream_malformed default_config enabled_default raw\<close>
    \<open>netty_ds_state st = Netty_skip_initial_line_chars \<Longrightarrow> netty_ds_message st = None \<Longrightarrow> netty_ds_buffer st = netty_bytes_of_string raw \<Longrightarrow>
       0 < netty_hp_max_length (netty_ds_line_parser st) \<Longrightarrow> netty_default_strict_crlf_check config = Some strict_exception \<Longrightarrow>
       es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
proof -
  have len: \<open>lenient default_config = no_leniency\<close> by (simp add: default_config_def)
  show \<open>stream_malformed default_config enabled_default raw\<close>
    using bare_lf_stream_malformed[OF len assms(1,2)] assms(4) by blast
  show \<open>netty_ds_state st = Netty_skip_initial_line_chars \<Longrightarrow> netty_ds_message st = None \<Longrightarrow> netty_ds_buffer st = netty_bytes_of_string raw \<Longrightarrow>
       0 < netty_hp_max_length (netty_ds_line_parser st) \<Longrightarrow> netty_default_strict_crlf_check config = Some strict_exception \<Longrightarrow>
       es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
  proof -
    assume st: \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message st = None\<close> \<open>netty_ds_buffer st = netty_bytes_of_string raw\<close>
      \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close>
    have buffer: \<open>netty_ds_buffer st = netty_bytes_of_string u @ 10 # netty_bytes_of_string b\<close>
      using st(3) assms(1) by (simp add: netty_bytes_of_string_def es_netty_byte_lf)
    have \<open>netty_byte_of_octet lf_octet = 10\<close> by (rule es_netty_byte_of_crlf(2))
    have u: \<open>netty_bytes_of_string u \<noteq> []\<close> using assms(3) by (simp add: netty_bytes_of_string_def)
    have \<open>hd u \<noteq> lf_octet\<close> using hd_in_set[OF assms(3)] assms(2) by auto
    then have hd: \<open>hd (netty_bytes_of_string u) \<noteq> 13\<close> \<open>hd (netty_bytes_of_string u) \<noteq> 10\<close>
      using assms(3,5) by (auto simp: netty_bytes_of_string_def hd_map es_netty_byte_cr es_netty_byte_lf)
    have nolf: \<open>10 \<notin> set (netty_bytes_of_string u)\<close>
      using assms(2) by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
    have lastb: \<open>last (netty_bytes_of_string u) \<noteq> 13\<close>
      using assms(3,4) by (simp add: netty_bytes_of_string_def last_map es_netty_byte_cr)
    show \<open>es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
      by (rule es_decoder_rejects_bare_lf_in_first_line[OF st(1,2) buffer u hd nolf lastb st(4,5)])
  qed
qed

end
