theory Elasticsearch_Http_Framing_Agreement
  imports Elasticsearch_Http_Conformance_C1_Rows
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>What this theory states.\<close> Agreement, at the level of the header fields, between the framing rules of the specification
  (@{const body_framing}, RFC 9112 \<section>6.3, rows R9112-6.3-04 and R9112-6.3-05) and the decoder's framing steps at the end of the header block
  (@{const netty_read_headers_content_length}, @{const netty_read_headers_transfer_encoding}, called from @{const netty_read_headers_finish}).
  The direction proved is the one that C1 needs: \<^emph>\<open>a framing defect of the spec makes the decoder step fail\<close>.

  \<^bold>\<open>Component lemmas\<close> (each with the rule it corresponds to):

  \<^enum> Content-Length, RFC 9110 \<section>8.6 @{verbatim \<open>Content-Length = 1*DIGIT\<close>}:
    @{text es_content_length_lang_iff} (the grammar is "non-empty, all digits"),
    @{text es_normalize_content_length_returns_valid} (what @{const netty_normalize_and_get_content_length} accepts is exactly one field line of digits),
    @{text es_content_length_defect_decoder_fails} (R9112-6.3-05: an invalid Content-Length makes @{const netty_read_headers_content_length} fail).
  \<^enum> Transfer-Encoding, RFC 9112 \<section>6.1 and \<section>6.3 item 4, list syntax of RFC 9110 \<section>5.6.1.2:
    @{text es_split_quote_aware_is_split_commas_aux} (AF-24: Netty's quote-aware split under the fix is the spec's list split),
    @{text es_trim_ows_agrees} (the OWS trimming of the spec and Netty's @{const netty_trim_ows} agree),
    @{text es_te_last_chunked_implies_chunked_final} (what @{const netty_is_last_transfer_encoding_chunked} accepts is a list whose final coding is @{verbatim \<open>chunked\<close>} for the spec),
    @{text es_transfer_encoding_defect_decoder_fails} (R9112-6.3-04: a final coding other than chunked makes @{const netty_read_headers_transfer_encoding} fail).
  \<^enum> The two steps in sequence, as @{const netty_read_headers_finish} runs them: @{text es_framing_defect_fails_content_length_then_transfer_encoding}.
  \<^enum> Content-Length together with Transfer-Encoding (R9112-6.3-02), section 3b: @{text es_transfer_encoding_with_content_length_decoder_fails} and the sequence version
    @{text es_transfer_encoding_with_content_length_fails_content_length_then_transfer_encoding}.

  \<^bold>\<open>Hypotheses.\<close> @{text es_framing_hypotheses} collects them in one predicate: the strict reading of Content-Length lists (no list of equal values,
  @{text CL_list_of_equal_values} off in the specification and @{text allow_duplicate_content_lengths} off in the decoder configuration), the decoder fix AF-24 (quote-aware Transfer-Encoding lists), and the use of the RFC 9112 Transfer-Encoding rules in the decoder (so that HTTP/1.0 with Transfer-Encoding is rejected).
  The caller supplies the link between the decoder's header list and the specification's field lines (the \<^emph>\<open>field-value link\<close>: the values of the Content-Length and Transfer-Encoding
  fields are the same lists of octets on both sides).

  \<^bold>\<open>What is not covered.\<close> (a) The link between the decoder's header list and the field lines of the request, with ASCII case folding of names, is an explicit hypothesis here; it is proved at handler level in @{text Elasticsearch_Http_Header_Accumulation}. (b)
  The lifting of the step-level result through every segmentation of the stream is done in @{text Elasticsearch_Http_Framing_Lift} (with the doom locale of @{text Elasticsearch_Http_Head_Doom}): the doom invariant of
  @{text Elasticsearch_Http_Head_Phases} concerns single lines, while a framing defect is only visible once the block is complete. (c) The Transfer-Encoding/HTTP-version part (HTTP/1.0 with
  Transfer-Encoding) and R9112-6.3-02 (both fields present) are not stated. (d) Trace level: the rows are body-phase rows only in that the decoder fails at the end of the
  head, so K-EARLY does not apply, and the trace theorem is in @{text Elasticsearch_Http_Framing_Lift}. (e) Chunk syntax and trailers are not attempted. (f) Differences in the strict direction (the decoder
  rejects what the spec accepts: a Content-Length above @{text \<open>2^63 - 1\<close>}, @{verbatim \<open>chunked;x=1\<close>} as final coding, Transfer-Encoding on HTTP/1.2 or with an invalid Content-Length) are C2 matters.
\<close>

definition es_framing_hypotheses ::
  \<open>server_config \<Rightarrow> netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> bool\<close> where
  \<open>es_framing_hypotheses cfg variant config \<longleftrightarrow>
    \<not> CL_list_of_equal_values cfg \<and> \<not> netty_config_allow_duplicate_content_lengths config
    \<and> netty_fix_quoted_transfer_coding variant \<and> netty_config_use_rfc9112_transfer_encoding config\<close>

section \<open>1. Content-Length\<close>

text \<open>
  RFC 9110 \<section>8.6: @{verbatim \<open>Content-Length = 1*DIGIT\<close>}. Netty: @{verbatim \<open>HttpUtil.normalizeAndGetContentLength\<close>} rejects several field lines, a comma in the
  first field when duplicates are not allowed, an empty value, a first character that is not a digit (which excludes a sign), and anything that is not a @{verbatim \<open>long\<close>}.
\<close>

lemma es_content_length_lang_iff:
  \<open>s \<in> lang Content_Length \<longleftrightarrow> s \<noteq> [] \<and> list_all netty_character_is_digit s\<close>
proof -
  have single: \<open>w \<in> lang DIGIT \<Longrightarrow> \<exists>c. w = [c]\<close> for w by (auto simp: DIGIT_def)
  have digit: \<open>[c] \<in> lang DIGIT \<longleftrightarrow> netty_character_is_digit c\<close> for c
    by (auto simp: DIGIT_def netty_character_is_digit_def)
  show ?thesis
    using lang_Plus1_singletons[of DIGIT s, OF single] digit
    by (simp add: Content_Length_def list_all_iff)
qed

lemma es_parse_long_digits_returns_digits:
  assumes \<open>netty_parse_long_digits ds negative = Netty_returns n\<close>
  shows \<open>ds \<noteq> [] \<and> list_all netty_character_is_digit ds\<close>
  using assms by (auto simp: netty_parse_long_digits_def split: if_splits)

lemma es_normalize_content_length_returns_valid:
  assumes \<open>netty_normalize_and_get_content_length cl_fields False = Netty_returns n\<close> \<open>cl_fields \<noteq> []\<close>
  shows \<open>\<exists>v. cl_fields = [v] \<and> v \<in> lang Content_Length\<close>
proof -
  obtain first rest where cl_fields: \<open>cl_fields = first # rest\<close> using assms(2) by (cases cl_fields) auto
  have single: \<open>rest = [] \<and> CHR 0x2C \<notin> set first\<close>
  proof (rule ccontr)
    assume \<open>\<not> (rest = [] \<and> CHR 0x2C \<notin> set first)\<close>
    then have \<open>length (first # rest) > 1 \<or> CHR 0x2C \<in> set first\<close> by (cases rest) auto
    then show False
      using assms(1) cl_fields by (auto simp: netty_normalize_and_get_content_length_def Let_def)
  qed
  then have parse: \<open>netty_content_length_value_parse first = Netty_returns n\<close>
    using assms(1) cl_fields by (simp add: netty_normalize_and_get_content_length_def Let_def)
  have ne: \<open>first \<noteq> []\<close> and hd_digit: \<open>netty_character_is_digit (hd first)\<close>
    using parse by (auto simp: netty_content_length_value_parse_def split: if_splits)
  have hd_not_sign: \<open>hd first \<noteq> CHR 0x2D \<and> hd first \<noteq> CHR 0x2B\<close>
    using hd_digit by (auto simp: netty_character_is_digit_def octet_code_def)
  obtain c cs where first: \<open>first = c # cs\<close> using ne by (cases first) auto
  from parse obtain m where \<open>netty_long_parse_long first = Netty_returns m\<close>
    by (auto simp: netty_content_length_value_parse_def split: if_splits netty_result.splits)
  then have \<open>netty_parse_long_digits first False = Netty_returns m\<close>
    using hd_not_sign first by (auto simp: netty_long_parse_long_def)
  from es_parse_long_digits_returns_digits[OF this]
  show ?thesis
    using cl_fields single es_content_length_lang_iff by auto
qed

text \<open>
  R9112-6.3-05 at the level of the decoder step: when the Content-Length fields of the decoder's header list are the values of an invalid Content-Length of the specification,
  @{const netty_read_headers_content_length} fails (whatever the other headers and the version are).
\<close>

theorem es_content_length_defect_decoder_fails:
  assumes \<open>es_framing_hypotheses cfg variant config\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = field_values req ''Content-Length''\<close>
    \<open>field_values req ''Content-Length'' \<noteq> []\<close> \<open>\<not> content_length_valid cfg req\<close>
  shows \<open>\<exists>st1 e. netty_read_headers_content_length variant config st = Netty_st_fails st1 e\<close>
proof (cases \<open>netty_normalize_and_get_content_length (field_values req ''Content-Length'')
    (netty_config_allow_duplicate_content_lengths config)\<close>)
  case (Netty_throws e)
  then show ?thesis using assms(2,3)
    by (auto simp: netty_read_headers_content_length_def Let_def)
next
  case (Netty_returns n)
  have no_dup: \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close>
    using assms(1) by (simp add: es_framing_hypotheses_def)
  have returns_strict: \<open>netty_normalize_and_get_content_length (field_values req ''Content-Length'') False = Netty_returns n\<close>
    using Netty_returns no_dup by simp
  from es_normalize_content_length_returns_valid[OF returns_strict assms(3)]
  obtain v where \<open>field_values req ''Content-Length'' = [v]\<close> \<open>v \<in> lang Content_Length\<close> by blast
  then have \<open>content_length_valid cfg req\<close> by (simp add: content_length_valid_def Let_def)
  with assms(4) show ?thesis by simp
qed

section \<open>2. Transfer-Encoding\<close>

text \<open>
  RFC 9110 \<section>5.6.1.2: the list is split at commas outside quoted strings. Netty: @{verbatim \<open>value.indexOf(',', start)\<close>}, which ignores quotes (AF-24). The assumed fix
  @{const netty_split_quote_aware} is the specification's @{const split_commas_aux} (the same state machine), so with the fix the pieces are the members of the specification's list
  for every value, quoted or not.
\<close>

lemma es_split_quote_aware_is_split_commas_aux:
  \<open>netty_split_quote_aware quoted escaped current s = split_commas_aux quoted escaped current s\<close>
  by (induction s arbitrary: quoted escaped current) simp_all

lemma es_rtrim_Cons:
  \<open>rev (dropWhile P (rev (x # w))) =
    (let r = rev (dropWhile P (rev w)) in if r = [] then (if P x then [] else [x]) else x # r)\<close>
proof (cases \<open>\<forall>y \<in> set w. P y\<close>)
  case True
  then have \<open>dropWhile P (rev w) = []\<close> by (simp add: dropWhile_eq_Nil_conv)
  moreover have \<open>dropWhile P (rev w @ [x]) = dropWhile P [x]\<close>
    using True by (intro dropWhile_append2) simp
  ultimately show ?thesis by simp
next
  case False
  then obtain y where y: \<open>y \<in> set (rev w)\<close> \<open>\<not> P y\<close> by auto
  then have \<open>dropWhile P (rev w) \<noteq> []\<close> by (auto simp: dropWhile_eq_Nil_conv)
  moreover have \<open>dropWhile P (rev w @ [x]) = dropWhile P (rev w) @ [x]\<close>
    using y by (intro dropWhile_append1) simp_all
  ultimately show ?thesis by simp
qed

lemma es_trim_commute:
  \<open>dropWhile P (rev (dropWhile P (rev w))) = rev (dropWhile P (rev (dropWhile P w)))\<close>
proof (induction w)
  case Nil
  then show ?case by simp
next
  case (Cons x w)
  show ?case
  proof (cases \<open>P x\<close>)
    case True
    show ?thesis
    proof (cases \<open>rev (dropWhile P (rev w)) = []\<close>)
      case True
      then show ?thesis using \<open>P x\<close> Cons.IH by (auto simp: es_rtrim_Cons dest: set_dropWhileD simp del: rev.simps)
    next
      case False
      then show ?thesis using \<open>P x\<close> Cons.IH by (auto simp: es_rtrim_Cons dest: set_dropWhileD simp del: rev.simps)
    qed
  next
    case False
    note not_P = False
    show ?thesis
    proof (cases \<open>rev (dropWhile P (rev w)) = []\<close>)
      case True
      then show ?thesis using not_P by (simp add: es_rtrim_Cons del: rev.simps)
    next
      case False
      then show ?thesis using not_P by (simp add: es_rtrim_Cons del: rev.simps)
    qed
  qed
qed

lemma es_trim_ows_agrees: \<open>trim_ows w = netty_trim_ows w\<close>
proof -
  have \<open>ows_octet = (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09)\<close>
    by (simp add: fun_eq_iff ows_octet_def)
  then show ?thesis
    by (simp add: trim_ows_def ltrim_ows_def rtrim_ows_def netty_trim_ows_def Let_def es_trim_commute)
qed

text \<open>
  The pieces of a Transfer-Encoding value as Netty sees them (split at every comma, trimmed of SP and HTAB, empty ones skipped) and the members of the specification's list.
  Netty's @{const netty_is_last_transfer_encoding_chunked} remembers whether the last non-empty piece is @{verbatim \<open>chunked\<close>}.
\<close>

definition es_netty_te_pieces :: \<open>bool \<Rightarrow> string list \<Rightarrow> string list\<close> where
  \<open>es_netty_te_pieces quote_aware te_fields =
    concat (map (\<lambda>fv. filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split quote_aware fv))) te_fields)\<close>

lemma es_te_codings_are_netty_pieces:
  \<open>concat (map list_members te_fields) = es_netty_te_pieces True te_fields\<close>
proof -
  have trim_funs: \<open>trim_ows = netty_trim_ows\<close> by (rule ext, rule es_trim_ows_agrees)
  have member: \<open>list_members = (\<lambda>fv. filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split True fv)))\<close>
    by (rule ext) (simp add: list_members_def netty_te_split_def trim_funs es_split_quote_aware_is_split_commas_aux)
  show ?thesis by (simp add: es_netty_te_pieces_def member)
qed

lemma es_te_pieces_last_chunked:
  assumes \<open>netty_te_chunked_pieces pieces seen was_last = Netty_returns (seen', was_last')\<close>
  shows \<open>was_last' = (let ms = filter (\<lambda>piece. piece \<noteq> []) pieces in
    if ms = [] then was_last else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
  using assms
proof (induction pieces arbitrary: seen was_last)
  case Nil
  then show ?case by simp
next
  case (Cons piece pieces)
  show ?case
  proof (cases \<open>piece = []\<close>)
    case True
    then show ?thesis using Cons by simp
  next
    case nonempty: False
    show ?thesis
    proof (cases \<open>netty_content_equals_ignore_case piece netty_header_value_chunked\<close>)
      case True
      with nonempty Cons.prems have \<open>\<not> seen\<close> by (auto split: if_splits)
      with True nonempty Cons.prems have rest: \<open>netty_te_chunked_pieces pieces True True = Netty_returns (seen', was_last')\<close> by simp
      show ?thesis using Cons.IH[OF rest] True nonempty by (auto simp: Let_def)
    next
      case False
      with nonempty Cons.prems have rest: \<open>netty_te_chunked_pieces pieces seen False = Netty_returns (seen', was_last')\<close> by simp
      show ?thesis using Cons.IH[OF rest] False nonempty by (auto simp: Let_def)
    qed
  qed
qed

lemma es_te_fields_last_chunked:
  assumes \<open>netty_te_chunked_fields qa te_fields seen was_last = Netty_returns result\<close>
  shows \<open>result = (let ms = es_netty_te_pieces qa te_fields in
    if ms = [] then was_last else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
  using assms
proof (induction te_fields arbitrary: seen was_last)
  case Nil
  then show ?case by (simp add: es_netty_te_pieces_def)
next
  case (Cons fv fvs)
  obtain seen1 last1 where pieces:
    \<open>netty_te_chunked_pieces (map netty_trim_ows (netty_te_split qa fv)) seen was_last = Netty_returns (seen1, last1)\<close>
    and rest: \<open>netty_te_chunked_fields qa fvs seen1 last1 = Netty_returns result\<close>
  proof (cases \<open>netty_te_chunked_pieces (map netty_trim_ows (netty_te_split qa fv)) seen was_last\<close>)
    case (Netty_throws e)
    then show ?thesis using Cons.prems by simp
  next
    case (Netty_returns p)
    then show ?thesis using Cons.prems that[of \<open>fst p\<close> \<open>snd p\<close>] by simp
  qed
  have l1: \<open>last1 = (let ms = filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split qa fv)) in
    if ms = [] then was_last else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
    by (rule es_te_pieces_last_chunked[OF pieces])
  note IH = Cons.IH[OF rest]
  show ?case
  proof (cases \<open>filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split qa fv)) = []\<close>)
    case True
    then show ?thesis using IH l1 by (simp add: es_netty_te_pieces_def Let_def)
  next
    case False
    then show ?thesis
      using IH l1 by (cases \<open>es_netty_te_pieces qa fvs = []\<close>) (auto simp: es_netty_te_pieces_def Let_def)
  qed
qed

lemma es_chunked_piece_is_a_coding_name:
  assumes \<open>netty_content_equals_ignore_case m netty_header_value_chunked\<close>
  shows \<open>coding_name m = m\<close> \<open>ci_equal m ''chunked''\<close>
proof -
  have lower: \<open>netty_to_lower_octet = lower_octet\<close>
    by (simp add: fun_eq_iff netty_to_lower_octet_def lower_octet_def)
  have ci: \<open>map lower_octet m = map lower_octet ''chunked''\<close>
    using assms by (simp add: netty_content_equals_ignore_case_def netty_header_value_chunked_def lower)
  show \<open>ci_equal m ''chunked''\<close> using ci by (simp add: ci_equal_def)
  have lower_chunked: \<open>map lower_octet ''chunked'' = ''chunked''\<close> by eval
  have chars: \<open>\<forall>c::octet. lower_octet c \<in> set ''chunked'' \<longrightarrow> c \<noteq> CHR 0x3B \<and> \<not> ows_octet c\<close>
    by eval
  have \<open>\<forall>c \<in> set m. c \<noteq> CHR 0x3B \<and> \<not> ows_octet c\<close>
  proof
    fix c assume \<open>c \<in> set m\<close>
    then have \<open>lower_octet c \<in> set (map lower_octet m)\<close> by simp
    then have \<open>lower_octet c \<in> set (map lower_octet ''chunked'')\<close> using ci by simp
    then have \<open>lower_octet c \<in> set ''chunked''\<close> using lower_chunked by simp
    then show \<open>c \<noteq> CHR 0x3B \<and> \<not> ows_octet c\<close> using chars by blast
  qed
  then show \<open>coding_name m = m\<close> by (simp add: coding_name_def takeWhile_eq_all_conv)
qed

theorem es_te_last_chunked_implies_chunked_final:
  assumes \<open>netty_is_last_transfer_encoding_chunked_with True te_fields = Netty_returns True\<close>
  shows \<open>let ms = concat (map list_members te_fields) in ms \<noteq> [] \<and> ci_equal (coding_name (List.last ms)) ''chunked''\<close>
proof -
  have r: \<open>True = (let ms = es_netty_te_pieces True te_fields in
    if ms = [] then False else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
    by (rule es_te_fields_last_chunked[OF assms[unfolded netty_is_last_transfer_encoding_chunked_with_def]])
  then have \<open>es_netty_te_pieces True te_fields \<noteq> []\<close>
    and \<open>netty_content_equals_ignore_case (List.last (es_netty_te_pieces True te_fields)) netty_header_value_chunked\<close>
    by (auto simp: Let_def split: if_splits)
  with es_chunked_piece_is_a_coding_name[of \<open>List.last (es_netty_te_pieces True te_fields)\<close>]
  show ?thesis by (simp add: es_te_codings_are_netty_pieces Let_def)
qed

lemma es_last_in_returns_true:
  assumes \<open>netty_fix_quoted_transfer_coding variant\<close>
    \<open>netty_is_last_transfer_encoding_chunked_in variant te_fields = Netty_returns True\<close>
  shows \<open>netty_is_last_transfer_encoding_chunked_with True te_fields = Netty_returns True\<close>
  using assms
  by (auto simp: netty_is_last_transfer_encoding_chunked_in_def netty_is_last_transfer_encoding_chunked_assumed_fix_af_16_def netty_bind_def
      split: if_splits netty_result.splits)

text \<open>
  R9112-6.3-04 at the level of the decoder step: when the Transfer-Encoding fields of the decoder's header list are the values of a request whose final coding is not chunked
  (or that has no coding at all), @{const netty_read_headers_transfer_encoding} fails. Netty fails for three reasons that can be told apart: the version is not the HTTP/1.1 constant
  (@{text Transfer_encoding_not_allowed_exception}), the list does not contain @{verbatim \<open>chunked\<close>}, or chunked is not last
  (@{const netty_is_last_transfer_encoding_chunked_in}, which may also throw for chunked twice and, with AF-16, for an unknown coding).
\<close>

theorem es_transfer_encoding_defect_decoder_fails:
  assumes \<open>es_framing_hypotheses cfg variant config\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding = field_values req ''Transfer-Encoding''\<close>
    \<open>field_values req ''Transfer-Encoding'' \<noteq> []\<close> \<open>\<not> chunked_is_final req\<close>
  shows \<open>\<exists>st1 e. netty_read_headers_transfer_encoding variant config st = Netty_st_fails st1 e\<close>
proof (rule ccontr)
  assume \<open>\<not> (\<exists>st1 e. netty_read_headers_transfer_encoding variant config st = Netty_st_fails st1 e)\<close>
  then obtain st' where ok: \<open>netty_read_headers_transfer_encoding variant config st = Netty_st_ok st'\<close>
    by (cases \<open>netty_read_headers_transfer_encoding variant config st\<close>) auto
  have quote_fix: \<open>netty_fix_quoted_transfer_coding variant\<close> using assms(1) by (simp add: es_framing_hypotheses_def)
  have rfc: \<open>netty_config_use_rfc9112_transfer_encoding config\<close> using assms(1) by (simp add: es_framing_hypotheses_def)
  have has_te: \<open>netty_headers_contains (netty_ds_headers st) netty_header_name_transfer_encoding\<close>
    using assms(2,3) by (simp add: netty_headers_contains_def)
  have last_ok: \<open>netty_is_last_transfer_encoding_chunked_in variant (field_values req ''Transfer-Encoding'') = Netty_returns True\<close>
    using ok has_te rfc assms(2)
    by (auto simp: netty_read_headers_transfer_encoding_def netty_is_decoding_request_def Let_def netty_st_bind_def
        split: if_splits netty_result.splits netty_st_result.splits)
  from es_te_last_chunked_implies_chunked_final[OF es_last_in_returns_true[OF quote_fix last_ok]]
  have \<open>chunked_is_final req\<close> by (simp add: chunked_is_final_def te_codings_def Let_def)
  with assms(4) show False by simp
qed

section \<open>3. The two steps in sequence\<close>

lemma es_header_names_differ: \<open>\<not> (netty_ascii_string_equals_ignore_case x netty_header_name_transfer_encoding
    \<and> netty_ascii_string_equals_ignore_case x netty_header_name_content_length)\<close>
proof
  assume h: \<open>netty_ascii_string_equals_ignore_case x netty_header_name_transfer_encoding \<and> netty_ascii_string_equals_ignore_case x netty_header_name_content_length\<close>
  have differ: \<open>map netty_to_lower_byte netty_header_name_transfer_encoding \<noteq> map netty_to_lower_byte netty_header_name_content_length\<close>
    by eval
  from h differ show False by (auto simp: netty_ascii_string_equals_ignore_case_def)
qed

lemma es_headers_set_content_length_keeps_transfer_encoding:
  \<open>netty_headers_get_all (netty_headers_set h netty_header_name_content_length v) netty_header_name_transfer_encoding =
    netty_headers_get_all h netty_header_name_transfer_encoding\<close>
proof -
  have \<open>filter (\<lambda>nv. netty_ascii_string_equals_ignore_case (fst nv) netty_header_name_transfer_encoding)
      (filter (\<lambda>nv. \<not> netty_ascii_string_equals_ignore_case (fst nv) netty_header_name_content_length) h) =
    filter (\<lambda>nv. netty_ascii_string_equals_ignore_case (fst nv) netty_header_name_transfer_encoding) h\<close>
    using es_header_names_differ by (induction h) auto
  moreover have \<open>\<not> netty_ascii_string_equals_ignore_case netty_header_name_content_length netty_header_name_transfer_encoding\<close>
    by (simp add: netty_ascii_string_equals_ignore_case_def, eval)
  ultimately show ?thesis
    by (simp add: netty_headers_get_all_def netty_headers_set_def netty_headers_remove_def)
qed

lemma es_ds_headers_set_headers:
  \<open>netty_ds_message st = Some m \<Longrightarrow> netty_ds_headers (netty_ds_set_headers st h) = h\<close>
  by (simp add: netty_ds_headers_def netty_ds_set_headers_def)

lemma es_ds_headers_content_length_update: \<open>netty_ds_headers (st\<lparr> netty_ds_content_length := c \<rparr>) = netty_ds_headers st\<close>
  by (simp add: netty_ds_headers_def)

lemma es_content_length_step_keeps_transfer_encoding:
  assumes \<open>netty_read_headers_content_length variant config st = Netty_st_ok st3\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding \<noteq> []\<close>
  shows \<open>netty_headers_get_all (netty_ds_headers st3) netty_header_name_transfer_encoding =
    netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding\<close>
proof -
  obtain m where m: \<open>netty_ds_message st = Some m\<close>
    using assms(2) by (cases \<open>netty_ds_message st\<close>) (auto simp: netty_ds_headers_def netty_headers_get_all_def)
  have set_keeps: \<open>\<And>st1 h. netty_ds_message st1 = Some m \<Longrightarrow>
      netty_headers_get_all (netty_ds_headers (netty_ds_set_headers st1 (netty_headers_set h netty_header_name_content_length v))) netty_header_name_transfer_encoding =
      netty_headers_get_all h netty_header_name_transfer_encoding\<close> for v
    by (simp add: es_ds_headers_set_headers es_headers_set_content_length_keeps_transfer_encoding)
  let ?headers = \<open>netty_ds_headers st\<close>
  let ?cl_fields = \<open>netty_headers_get_all ?headers netty_header_name_content_length\<close>
  show ?thesis
  proof (cases \<open>?cl_fields = []\<close>)
    case True
    with assms(1) show ?thesis
      by (auto simp: netty_read_headers_content_length_def Let_def es_ds_headers_content_length_update)
  next
    case False
    note ok = assms(1)[unfolded netty_read_headers_content_length_def Let_def, simplified False]
    show ?thesis
    proof (cases \<open>netty_normalize_and_get_content_length ?cl_fields (netty_config_allow_duplicate_content_lengths config)\<close>)
      case (Netty_throws e)
      with ok show ?thesis by simp
    next
      case (Netty_returns n)
      note ok2 = ok[simplified Netty_returns, simplified]
      show ?thesis
      proof (cases \<open>n = - 1\<close>)
        case True
        with ok2 show ?thesis by (auto simp: es_ds_headers_content_length_update)
      next
        case False
        note ne = this
        show ?thesis
        proof (cases \<open>length ?cl_fields > 1 \<or> \<not> netty_is_length_equal (netty_string_trim (hd ?cl_fields)) n\<close>)
          case True
          with ok2 ne have e: \<open>st3 = netty_ds_set_headers (st\<lparr> netty_ds_content_length := n \<rparr>)
              (netty_headers_set ?headers netty_header_name_content_length (netty_decimal_of_nat (nat n)))\<close> by (simp del: netty_decimal_of_nat.simps)
          have mm: \<open>netty_ds_message (st\<lparr> netty_ds_content_length := n \<rparr>) = Some m\<close> using m by simp
          show ?thesis by (subst e) (rule set_keeps[OF mm])
        next
          case False
          with ok2 ne have \<open>st3 = st\<lparr> netty_ds_content_length := n \<rparr>\<close> by simp
          then show ?thesis by (simp add: es_ds_headers_content_length_update)
        qed
      qed
    qed
  qed
qed

text \<open>
  @{const netty_read_headers_finish} runs the Content-Length step and then the Transfer-Encoding step. A framing defect of the specification (R9112-6.3-04 or R9112-6.3-05,
  with the premises of the two theorems above) makes the sequence fail.
\<close>

theorem es_framing_defect_fails_content_length_then_transfer_encoding:
  assumes \<open>es_framing_hypotheses cfg variant config\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = field_values req ''Content-Length''\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding = field_values req ''Transfer-Encoding''\<close>
    \<open>pred_R9112_6_3_04 cfg req \<or> pred_R9112_6_3_05 cfg req\<close>
  shows \<open>\<exists>st1 e. netty_st_bind (netty_read_headers_content_length variant config st) (netty_read_headers_transfer_encoding variant config) =
    Netty_st_fails st1 e\<close>
proof (cases \<open>pred_R9112_6_3_05 cfg req\<close>)
  case True
  then have \<open>field_values req ''Content-Length'' \<noteq> []\<close> \<open>\<not> content_length_valid cfg req\<close>
    by (simp_all add: pred_R9112_6_3_05_def)
  from es_content_length_defect_decoder_fails[OF assms(1,2) this]
  show ?thesis by (auto simp: netty_st_bind_def)
next
  case False
  with assms(4) have te: \<open>pred_R9112_6_3_04 cfg req\<close> by simp
  then have ne: \<open>field_values req ''Transfer-Encoding'' \<noteq> []\<close> and defect: \<open>\<not> chunked_is_final req\<close>
    by (simp_all add: pred_R9112_6_3_04_def)
  show ?thesis
  proof (cases \<open>netty_read_headers_content_length variant config st\<close>)
    case (Netty_st_ok st3)
    from es_content_length_step_keeps_transfer_encoding[OF Netty_st_ok] assms(3) ne
    have \<open>netty_headers_get_all (netty_ds_headers st3) netty_header_name_transfer_encoding = field_values req ''Transfer-Encoding''\<close> by simp
    from es_transfer_encoding_defect_decoder_fails[OF assms(1) this ne defect]
    show ?thesis using Netty_st_ok by (simp add: netty_st_bind_def)
  next
    case (Netty_st_fails st1 e)
    then show ?thesis by (simp add: netty_st_bind_def)
  qed
qed

section \<open>3b. Content-Length together with Transfer-Encoding (R9112-6.3-02, R9112-6.1-12)\<close>

text \<open>
  The assumed-fixes configuration sets @{text use_rfc9112_transfer_encoding}, so Netty rejects a request that has both fields (Java @{verbatim \<open>handleTransferEncodingChunkedWithContentLength\<close>}
  throws @{text Content_length_not_allowed_exception}) and a Transfer-Encoding on any version other than HTTP/1.1 (@{text Transfer_encoding_not_allowed_exception}; this is also the
  HTTP/1.0 case of R9112-6.1-14: framing treated as faulty). The row R9112-6.3-02 (@{const pred_R9112_6_3_02}) is OUGHT and is not in the default selection; the lemma below is what a selection
  that enables it needs. The Content-Length step may rewrite the Content-Length field but never removes it, so the Transfer-Encoding step still sees it.
\<close>

lemma es_headers_set_content_length_present:
  \<open>netty_headers_get_all (netty_headers_set h netty_header_name_content_length v) netty_header_name_content_length \<noteq> []\<close>
  by (simp add: netty_headers_get_all_def netty_headers_set_def netty_headers_remove_def netty_ascii_string_equals_ignore_case_def)

lemma es_content_length_step_keeps_content_length_present:
  assumes \<open>netty_read_headers_content_length variant config st = Netty_st_ok st3\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length \<noteq> []\<close>
  shows \<open>netty_headers_get_all (netty_ds_headers st3) netty_header_name_content_length \<noteq> []\<close>
proof -
  obtain m where m: \<open>netty_ds_message st = Some m\<close>
    using assms(2) by (cases \<open>netty_ds_message st\<close>) (auto simp: netty_ds_headers_def netty_headers_get_all_def)
  let ?cl_fields = \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length\<close>
  note ok = assms(1)[unfolded netty_read_headers_content_length_def Let_def, simplified assms(2)]
  show ?thesis
  proof (cases \<open>netty_normalize_and_get_content_length ?cl_fields (netty_config_allow_duplicate_content_lengths config)\<close>)
    case (Netty_throws e)
    with ok show ?thesis by simp
  next
    case (Netty_returns n)
    note ok2 = ok[simplified Netty_returns, simplified]
    show ?thesis
    proof (cases \<open>length ?cl_fields > 1 \<or> \<not> netty_is_length_equal (netty_string_trim (hd ?cl_fields)) n\<close>)
      case True
      show ?thesis
      proof (cases \<open>n = - 1\<close>)
        case True
        with ok2 show ?thesis using assms(2) by (auto simp: es_ds_headers_content_length_update)
      next
        case False
        with ok2 True have e: \<open>st3 = netty_ds_set_headers (st\<lparr> netty_ds_content_length := n \<rparr>)
            (netty_headers_set (netty_ds_headers st) netty_header_name_content_length (netty_decimal_of_nat (nat n)))\<close> by (simp del: netty_decimal_of_nat.simps)
        have mm: \<open>netty_ds_message (st\<lparr> netty_ds_content_length := n \<rparr>) = Some m\<close> using m by simp
        show ?thesis by (subst e, subst es_ds_headers_set_headers[OF mm]) (rule es_headers_set_content_length_present)
      qed
    next
      case False
      with ok2 have \<open>st3 = st\<lparr> netty_ds_content_length := n \<rparr> \<or> n = - 1 \<and> st3 = st\<lparr> netty_ds_content_length := n \<rparr>\<close> by (auto split: if_splits)
      with assms(2) show ?thesis by (auto simp: es_ds_headers_content_length_update)
    qed
  qed
qed

theorem es_transfer_encoding_with_content_length_decoder_fails:
  assumes \<open>es_framing_hypotheses cfg variant config\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length \<noteq> []\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding \<noteq> []\<close>
  shows \<open>\<exists>st1 e. netty_read_headers_transfer_encoding variant config st = Netty_st_fails st1 e\<close>
proof (rule ccontr)
  assume \<open>\<not> (\<exists>st1 e. netty_read_headers_transfer_encoding variant config st = Netty_st_fails st1 e)\<close>
  then obtain st' where ok: \<open>netty_read_headers_transfer_encoding variant config st = Netty_st_ok st'\<close>
    by (cases \<open>netty_read_headers_transfer_encoding variant config st\<close>) auto
  have rfc: \<open>netty_config_use_rfc9112_transfer_encoding config\<close> using assms(1) by (simp add: es_framing_hypotheses_def)
  from ok rfc assms(2,3) show False
    by (auto simp: netty_read_headers_transfer_encoding_def netty_headers_contains_def netty_handle_transfer_encoding_chunked_with_content_length_def
        netty_is_decoding_request_def Let_def netty_st_bind_def split: if_splits netty_result.splits netty_st_result.splits)
qed

theorem es_transfer_encoding_with_content_length_fails_content_length_then_transfer_encoding:
  assumes \<open>es_framing_hypotheses cfg variant config\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = field_values req ''Content-Length''\<close>
    \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding = field_values req ''Transfer-Encoding''\<close>
    \<open>pred_R9112_6_3_02 cfg req\<close>
  shows \<open>\<exists>st1 e. netty_st_bind (netty_read_headers_content_length variant config st) (netty_read_headers_transfer_encoding variant config) =
    Netty_st_fails st1 e\<close>
proof (cases \<open>netty_read_headers_content_length variant config st\<close>)
  case (Netty_st_ok st3)
  from assms(4) have cl: \<open>field_values req ''Content-Length'' \<noteq> []\<close> and te: \<open>field_values req ''Transfer-Encoding'' \<noteq> []\<close> by (simp_all add: pred_R9112_6_3_02_def)
  from es_content_length_step_keeps_content_length_present[OF Netty_st_ok] assms(2) cl
  have \<open>netty_headers_get_all (netty_ds_headers st3) netty_header_name_content_length \<noteq> []\<close> by simp
  moreover from es_content_length_step_keeps_transfer_encoding[OF Netty_st_ok] assms(3) te have \<open>netty_headers_get_all (netty_ds_headers st3) netty_header_name_transfer_encoding \<noteq> []\<close> by simp
  ultimately show ?thesis using es_transfer_encoding_with_content_length_decoder_fails[OF assms(1)] Netty_st_ok by (simp add: netty_st_bind_def)
next
  case (Netty_st_fails st1 e)
  then show ?thesis by (simp add: netty_st_bind_def)
qed

section \<open>4. Examples\<close>

text \<open>
  The decoder with the assumed fixes rejects each framing defect (whole-buffer decoding; the first object is the request, which carries the failure).
  The Content-Length cases: a sign, a list, two fields, an empty value, a number with an inner space. The Transfer-Encoding cases: chunked not last, no chunked at all, chunked twice, a quoted comma (AF-24).
\<close>

abbreviation es_ex_post_with :: \<open>string \<Rightarrow> string\<close> where
  \<open>es_ex_post_with extra_lines \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ extra_lines @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf\<close>

abbreviation es_ex_rejected :: \<open>string \<Rightarrow> bool\<close> where
  \<open>es_ex_rejected extra_lines \<equiv> netty_ex_failure (hd (netty_ex_run_fixed (es_ex_post_with extra_lines) False)) \<noteq> None\<close>

lemma
  \<open>es_ex_rejected (''Content-Length: +5'' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Content-Length: 5,5'' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Content-Length: 5'' @ netty_ex_crlf @ ''Content-Length: 5'' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Content-Length: '' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Content-Length: 5 5'' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Transfer-Encoding: chunked, gzip'' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Transfer-Encoding: gzip'' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Transfer-Encoding: chunked, chunked'' @ netty_ex_crlf)\<close>
  \<open>es_ex_rejected (''Transfer-Encoding: x;p="a,chunked'' @ netty_ex_crlf)\<close>
  by eval+

text \<open>The well-formed counterparts are accepted: one digit string, and chunked as the only (final) coding.\<close>

lemma
  \<open>\<not> es_ex_rejected (''Content-Length: 0'' @ netty_ex_crlf)\<close>
  \<open>\<not> es_ex_rejected (''Transfer-Encoding: chunked'' @ netty_ex_crlf)\<close>
  by eval+

end
