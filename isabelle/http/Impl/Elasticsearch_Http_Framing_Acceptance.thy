theory Elasticsearch_Http_Framing_Acceptance
  imports Elasticsearch_Http_Header_Accumulation
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>What this theory states.\<close> The \<^emph>\<open>acceptance\<close> direction of the Content-Length framing: a header block whose field lines the specification parses, with exactly one Content-Length field
  that is a number @{text r} (@{text r} positive and a Java @{verbatim \<open>long\<close>}) and no Transfer-Encoding field, is framed by the decoder as a fixed-length body of @{text r} bytes. The end of
  the block (@{const netty_read_headers_finish}) succeeds if the Host check does, and leaves the decoder in @{const Netty_read_fixed_length_content} with content length @{text r}.
  This is the converse of @{text es_content_length_defect_decoder_fails} and discharges, on the specification side, the @{text framing} hypothesis of
  @{text es_c2_content_length_request_from_bytes}.

  \<^bold>\<open>Component lemmas.\<close>
  \<^enum> @{text es_content_length_value_parse_of_digits}: @{const netty_content_length_value_parse} returns the numeric value of a digit string that is within the range of a @{verbatim \<open>long\<close>}.
  \<^enum> @{text es_content_length_step_frames}: @{const netty_read_headers_content_length} succeeds with content length @{text r} for one such field and leaves the Transfer-Encoding fields
    as they were (the Java rewrites the Content-Length header only).
  \<^enum> @{text es_transfer_encoding_step_fixed}: with no Transfer-Encoding field and a content length of at least zero, @{const netty_read_headers_transfer_encoding} chooses the fixed-length state.
  \<^enum> @{text es_block_frames_content_length}: the composition for a block of field lines (with @{text es_header_block_accumulates}).

  \<^bold>\<open>What is not covered.\<close> The Host check is a hypothesis of the conclusion (a missing or duplicate Host on HTTP/1.1 is a C1 matter, AF-04). That the decoder's loop feeds
  the line handler exactly the lines of the block, starting from a state without headers, is the link that @{text es_ok_header_inv} does not carry (it tracks that the lines are
  handled without failure, not the headers they accumulate); the machine theorem therefore keeps the @{text framing} hypothesis, whose content is established here.
\<close>

section \<open>1. The Content-Length step\<close>

lemma es_digit_is_not_sign_or_comma:
  assumes \<open>netty_character_is_digit c\<close>
  shows \<open>c \<noteq> CHR 0x2D\<close> \<open>c \<noteq> CHR 0x2B\<close> \<open>c \<noteq> CHR 0x2C\<close>
  using assms by (auto simp: netty_character_is_digit_def octet_code_def)

lemma es_content_length_value_parse_of_digits:
  assumes \<open>d \<noteq> []\<close> \<open>list_all netty_character_is_digit d\<close> \<open>foldl (\<lambda>acc c. acc * 10 + int (octet_code c - 48)) 0 d = int r\<close> \<open>int r \<le> 2 ^ 63 - 1\<close>
  shows \<open>netty_content_length_value_parse d = Netty_returns (int r)\<close>
proof -
  obtain c cs where d: \<open>d = c # cs\<close> using assms(1) by (cases d) auto
  have digit: \<open>netty_character_is_digit c\<close> using assms(2) d by simp
  note signs = es_digit_is_not_sign_or_comma[OF digit]
  have range: \<open>- (2 ^ 63) \<le> int r \<and> int r \<le> 2 ^ 63 - 1\<close> using assms(4) by simp
  show ?thesis
    using assms d digit signs range
    by (simp add: netty_content_length_value_parse_def netty_long_parse_long_def netty_parse_long_digits_def Let_def)
qed

lemma es_content_length_step_frames:
  assumes \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = [d]\<close>
    \<open>d \<noteq> []\<close> \<open>list_all netty_character_is_digit d\<close> \<open>foldl (\<lambda>acc c. acc * 10 + int (octet_code c - 48)) 0 d = int r\<close> \<open>int r \<le> 2 ^ 63 - 1\<close> \<open>0 < r\<close>
  shows \<open>\<exists>st3. netty_read_headers_content_length variant config st = Netty_st_ok st3 \<and> netty_ds_content_length st3 = int r \<and>
    netty_headers_get_all (netty_ds_headers st3) netty_header_name_transfer_encoding = netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding\<close>
proof -
  obtain m where m: \<open>netty_ds_message st = Some m\<close>
    using assms(1) by (cases \<open>netty_ds_message st\<close>) (auto simp: netty_ds_headers_def netty_headers_get_all_def)
  have parse: \<open>netty_content_length_value_parse d = Netty_returns (int r)\<close> by (rule es_content_length_value_parse_of_digits[OF assms(2-5)])
  have no_comma: \<open>CHR 0x2C \<notin> set d\<close> using assms(3) es_digit_is_not_sign_or_comma(3) by (auto simp: list_all_iff)
  have normalised: \<open>netty_normalize_and_get_content_length [d] allow = Netty_returns (int r)\<close> for allow
    using parse no_comma by (simp add: netty_normalize_and_get_content_length_def Let_def)
  let ?headers = \<open>netty_ds_headers st\<close>
  have rewrite_keeps: \<open>netty_headers_get_all (netty_ds_headers (netty_ds_set_headers (st\<lparr> netty_ds_content_length := int r \<rparr>)
      (netty_headers_set ?headers netty_header_name_content_length v))) netty_header_name_transfer_encoding =
    netty_headers_get_all ?headers netty_header_name_transfer_encoding\<close> for v
    using m by (simp add: es_ds_headers_set_headers es_headers_set_content_length_keeps_transfer_encoding)
  show ?thesis
  proof (cases \<open>\<not> netty_is_length_equal (netty_string_trim d) (int r)\<close>)
    case True
    then show ?thesis
      using assms(1,6) normalised rewrite_keeps
      by (auto simp: netty_read_headers_content_length_def Let_def netty_ds_set_headers_def del: netty_decimal_of_nat.simps)
  next
    case False
    then show ?thesis
      using assms(1,6) normalised
      by (auto simp: netty_read_headers_content_length_def Let_def es_ds_headers_content_length_update)
  qed
qed

section \<open>2. The Transfer-Encoding step\<close>

lemma es_transfer_encoding_step_fixed:
  assumes \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding = []\<close> \<open>0 \<le> netty_ds_content_length st\<close>
  shows \<open>netty_read_headers_transfer_encoding variant config st = Netty_st_ok (st\<lparr> netty_ds_state := Netty_read_fixed_length_content \<rparr>)\<close>
  using assms
  by (simp add: netty_read_headers_transfer_encoding_def Let_def netty_headers_contains_def netty_is_transfer_encoding_chunked_in_def)

section \<open>3. The block\<close>

text \<open>
  \<^bold>\<open>Statement.\<close> Start from the state that the request-line stage leaves (a message, no headers, no pending header). If the lines of the block are the field lines of a request
  @{text req} that the specification parses, with Content-Length field values @{text \<open>[d]\<close>} (a digit string of numeric value @{text r}) and no Transfer-Encoding, then the lines are
  handled without failure, and whenever the Host check lets the block pass, the end of the block succeeds in the fixed-length state with content length @{text r}.
\<close>

lemma es_host_check_keeps_state:
  assumes \<open>netty_check_host_header_assumed_fix_af_04 variant st = Netty_st_ok st'\<close>
  shows \<open>st' = st\<close>
  using assms by (auto simp: netty_check_host_header_assumed_fix_af_04_def Let_def split: option.splits if_splits)

theorem es_block_frames_content_length:
  assumes \<open>list_all2 parses_field_line Ls (req_fields req)\<close> \<open>netty_ds_message st \<noteq> None\<close> \<open>netty_ds_headers st = []\<close> \<open>netty_ds_name st = None\<close>
    \<open>field_values req ''Content-Length'' = [d]\<close> \<open>d \<noteq> []\<close> \<open>list_all netty_character_is_digit d\<close>
    \<open>foldl (\<lambda>acc c. acc * 10 + int (octet_code c - 48)) 0 d = int r\<close> \<open>int r \<le> 2 ^ 63 - 1\<close> \<open>0 < r\<close> \<open>field_values req ''Transfer-Encoding'' = []\<close>
  shows \<open>\<exists>st1. es_handle_lines variant st Ls = Netty_st_ok st1 \<and>
    ((\<exists>st2. netty_add_pending_header st1 = Netty_st_ok st2 \<and> netty_check_host_header_assumed_fix_af_04 variant (st2\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>) =
        Netty_st_ok (st2\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>)) \<longrightarrow>
      (\<exists>st_end. netty_read_headers_finish variant config st1 = Netty_st_ok st_end \<and> netty_ds_state st_end = Netty_read_fixed_length_content \<and> netty_ds_content_length st_end = int r))\<close>
proof -
  from es_header_block_accumulates[OF assms(1-4), of variant]
  obtain st1 st2 where lines: \<open>es_handle_lines variant st Ls = Netty_st_ok st1\<close> and pending: \<open>netty_add_pending_header st1 = Netty_st_ok st2\<close>
    and cl: \<open>netty_headers_get_all (netty_ds_headers st2) netty_header_name_content_length = field_values req ''Content-Length''\<close>
    and te: \<open>netty_headers_get_all (netty_ds_headers st2) netty_header_name_transfer_encoding = field_values req ''Transfer-Encoding''\<close> by blast
  let ?st2 = \<open>st2\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  have cl2: \<open>netty_headers_get_all (netty_ds_headers ?st2) netty_header_name_content_length = [d]\<close> using cl assms(5) by (simp add: netty_ds_headers_def)
  have te2: \<open>netty_headers_get_all (netty_ds_headers ?st2) netty_header_name_transfer_encoding = []\<close> using te assms(11) by (simp add: netty_ds_headers_def)
  from es_content_length_step_frames[OF cl2 assms(6,7,8,9,10), of variant config] te2
  obtain st3 where step: \<open>netty_read_headers_content_length variant config ?st2 = Netty_st_ok st3\<close> \<open>netty_ds_content_length st3 = int r\<close>
    \<open>netty_headers_get_all (netty_ds_headers st3) netty_header_name_transfer_encoding = []\<close> by auto
  have \<open>netty_read_headers_transfer_encoding variant config st3 = Netty_st_ok (st3\<lparr> netty_ds_state := Netty_read_fixed_length_content \<rparr>)\<close>
    using es_transfer_encoding_step_fixed[OF step(3)] step(2) assms(10) by simp
  moreover have \<open>netty_read_headers_finish variant config st1 = netty_read_headers_transfer_encoding variant config st3\<close> if \<open>netty_check_host_header_assumed_fix_af_04 variant ?st2 = Netty_st_ok ?st2\<close>
    using pending that step(1) by (simp add: netty_read_headers_finish_def netty_st_bind_def)
  ultimately show ?thesis using lines step(2) pending by (intro exI[of _ st1]) (auto simp: netty_st_bind_def)
qed

end
