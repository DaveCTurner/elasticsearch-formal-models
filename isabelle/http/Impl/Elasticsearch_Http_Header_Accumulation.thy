theory Elasticsearch_Http_Header_Accumulation
  imports Elasticsearch_Http_Framing_Agreement
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>What this theory states.\<close> The \<^emph>\<open>field-value link\<close> that @{text Elasticsearch_Http_Framing_Agreement} takes as a hypothesis: when the header block consists of field lines that the
  specification parses (@{const parses_field_line}), the headers that @{const netty_read_headers_handle_line_checked} and @{const netty_add_pending_header} accumulate are exactly the
  field lines of the request, and for the two framing fields the decoder's lists of values are the specification's lists (@{const field_values}).

  \<^bold>\<open>Component lemmas.\<close>
  \<^enum> @{text es_netty_name_equals_iff_ci_equal}: Netty's ASCII case-insensitive comparison of header names (@{const netty_ascii_string_equals_ignore_case}, on signed bytes) is the
    specification's @{const ci_equal} (RFC 9110 \<section>5.1: field names are case-insensitive), for the two names that the framing steps look up.
  \<^enum> @{text es_get_all_of_fields}: the values that @{const netty_headers_get_all} finds in the decoder's image of a list of field lines are @{const field_values}.
  \<^enum> @{text es_handle_line_accumulates}: one field line that the specification parses extends the headers collected so far (the headers already added, plus the pending header)
    by that line. The line is not an obs-fold continuation (its first octet is a token character), and the validators of @{const netty_headers_add} accept it
    (@{text es_field_line_accepted_of_parses}).
  \<^enum> @{text es_handle_lines_accumulate}: the same for a list of lines, and @{text es_header_block_accumulates} for the block, including the final @{const netty_add_pending_header}
    of @{const netty_read_headers_finish}.

  \<^bold>\<open>What is not covered.\<close> The theorem is about the line handler (@{const netty_read_headers_handle_line_checked}) fed with the lines in order. That the loop
  @{const netty_read_headers_loop} feeds it exactly these lines, whatever the segmentation of the stream into reads, is the part that needs the buffer invariant of
  @{text Elasticsearch_Http_Head_Phases} for a block without a defect (see the Framing section of the coverage matrix): this theory is the accumulation half of the lift only.
\<close>

section \<open>1. Names: Netty's comparison of names is the specification's\<close>

lemma es_to_lower_byte_of_octet: \<open>netty_to_lower_byte (netty_byte_of_octet c) = netty_byte_of_octet (lower_octet c)\<close>
proof -
  have \<open>\<forall>c::octet. netty_to_lower_byte (netty_byte_of_octet c) = netty_byte_of_octet (lower_octet c)\<close> by eval
  then show ?thesis by blast
qed

lemma es_byte_of_octet_inj: \<open>netty_byte_of_octet a = netty_byte_of_octet b \<Longrightarrow> a = b\<close>
  by (metis es_octet_of_byte_of_octet)

lemma es_netty_name_equals_iff_ci_equal:
  \<open>netty_ascii_string_equals_ignore_case (map netty_byte_of_octet n) (netty_bytes_of_string name) \<longleftrightarrow> ci_equal n name\<close>
proof -
  have lower: \<open>map netty_to_lower_byte (map netty_byte_of_octet xs) = map netty_byte_of_octet (map lower_octet xs)\<close> for xs
    by (induction xs) (simp_all add: es_to_lower_byte_of_octet)
  have inj: \<open>inj netty_byte_of_octet\<close> by (rule injI) (rule es_byte_of_octet_inj)
  show ?thesis
    unfolding netty_ascii_string_equals_ignore_case_def netty_bytes_of_string_def ci_equal_def lower
    by (rule inj_map_eq_map[OF inj])
qed

definition es_headers_of_fields :: \<open>(octet list \<times> octet list) list \<Rightarrow> netty_headers\<close> where
  \<open>es_headers_of_fields fs = map (\<lambda>nv. (map netty_byte_of_octet (fst nv), snd nv)) fs\<close>

lemma es_get_all_of_fields:
  shows \<open>netty_headers_get_all (es_headers_of_fields fs) (netty_bytes_of_string name) = map snd (filter (\<lambda>nv. ci_equal (fst nv) name) fs)\<close>
  by (simp add: netty_headers_get_all_def es_headers_of_fields_def es_netty_name_equals_iff_ci_equal filter_map comp_def)

text \<open>
  The two names that the framing steps look up are the lower-case spellings of @{verbatim \<open>Content-Length\<close>} and @{verbatim \<open>Transfer-Encoding\<close>} (case-insensitively the same names).
\<close>

lemma es_ci_equal_lower_name: \<open>ci_equal n ''content-length'' \<longleftrightarrow> ci_equal n ''Content-Length''\<close>
  \<open>ci_equal n ''transfer-encoding'' \<longleftrightarrow> ci_equal n ''Transfer-Encoding''\<close>
proof -
  have \<open>map lower_octet ''content-length'' = map lower_octet ''Content-Length''\<close> \<open>map lower_octet ''transfer-encoding'' = map lower_octet ''Transfer-Encoding''\<close>
    by eval+
  then show \<open>ci_equal n ''content-length'' \<longleftrightarrow> ci_equal n ''Content-Length''\<close> \<open>ci_equal n ''transfer-encoding'' \<longleftrightarrow> ci_equal n ''Transfer-Encoding''\<close>
    by (simp_all add: ci_equal_def)
qed

lemma es_get_all_content_length:
  \<open>netty_headers_get_all (es_headers_of_fields (req_fields req)) netty_header_name_content_length = field_values req ''Content-Length''\<close>
  by (simp add: netty_header_name_content_length_def es_get_all_of_fields field_values_def es_ci_equal_lower_name)

lemma es_get_all_transfer_encoding:
  \<open>netty_headers_get_all (es_headers_of_fields (req_fields req)) netty_header_name_transfer_encoding = field_values req ''Transfer-Encoding''\<close>
  by (simp add: netty_header_name_transfer_encoding_def es_get_all_of_fields field_values_def es_ci_equal_lower_name)

section \<open>2. One field line, a list of lines, the block\<close>

text \<open>
  The headers collected so far are those already in the message plus the pending header (the name and value that @{verbatim \<open>readHeaders\<close>} holds in its locals until the next
  line shows that the value is complete, @{verbatim \<open>headers.add(name, value)\<close>}). @{text es_pending_valid} says that the pending header passes the validators of @{const netty_headers_add}.
\<close>

definition es_pending_header :: \<open>netty_decoder_state \<Rightarrow> netty_headers\<close> where
  \<open>es_pending_header st = (case netty_ds_name st of None \<Rightarrow> [] | Some name \<Rightarrow> [(name, netty_ds_value st)])\<close>

definition es_headers_so_far :: \<open>netty_decoder_state \<Rightarrow> netty_headers\<close> where
  \<open>es_headers_so_far st = netty_ds_headers st @ es_pending_header st\<close>

definition es_pending_valid :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>es_pending_valid st =
    (case netty_ds_name st of None \<Rightarrow> True | Some name \<Rightarrow> netty_headers_add [] name (netty_ds_value st) = Netty_returns [(name, netty_ds_value st)])\<close>

lemma es_headers_add_append:
  assumes \<open>netty_headers_add [] name value = Netty_returns [(name, value)]\<close>
  shows \<open>netty_headers_add headers name value = Netty_returns (headers @ [(name, value)])\<close>
  using assms
  by (auto simp: netty_headers_add_def netty_headers_add_with_def split: option.splits)

lemma es_add_pending_header_of_valid:
  assumes \<open>es_pending_valid st\<close> \<open>netty_ds_message st \<noteq> None\<close>
  shows \<open>\<exists>st1. netty_add_pending_header st = Netty_st_ok st1 \<and> netty_ds_headers st1 = es_headers_so_far st \<and> netty_ds_name st1 = netty_ds_name st \<and>
    netty_ds_value st1 = netty_ds_value st \<and> netty_ds_message st1 \<noteq> None\<close>
  using assms
  by (cases \<open>netty_ds_name st\<close>)
    (auto simp: es_pending_valid_def netty_add_pending_header_def es_headers_so_far_def es_pending_header_def netty_ds_set_headers_def netty_ds_headers_def
      es_headers_add_append split: option.splits)

lemma es_decoder_field_line_split:
  assumes \<open>es_decoder_field_line L = Netty_returns nv\<close>
  shows \<open>netty_split_header True (netty_bytes_of_string L) = Netty_returns nv\<close> \<open>netty_headers_add [] (fst nv) (snd nv) = Netty_returns [nv]\<close>
  using assms
  by (auto simp: es_decoder_field_line_def netty_bind_def netty_headers_add_def netty_headers_add_with_def split: netty_result.splits option.splits)

lemma es_field_line_not_continuation:
  assumes \<open>parses_field_line L (n, v)\<close>
  shows \<open>\<not> netty_is_continuation_line b (hd (netty_bytes_of_string L))\<close>
proof -
  from assms obtain rest where L: \<open>n \<in> lang field_name\<close> \<open>L = n @ colon_octet # rest\<close>
    by (auto simp: parses_field_line_def)
  obtain c cs where n: \<open>n = c # cs\<close> using es_field_name_facts(1)[OF L(1)] by (cases n) auto
  have tok: \<open>netty_is_valid_token_char (netty_byte_of_octet c)\<close> using es_field_name_facts(2)[OF L(1)] n by simp
  have \<open>\<forall>c::octet. netty_is_valid_token_char (netty_byte_of_octet c) \<longrightarrow> netty_byte_of_octet c \<noteq> 32 \<and> netty_byte_of_octet c \<noteq> 9\<close> by eval
  with tok have \<open>netty_byte_of_octet c \<noteq> 32\<close> \<open>netty_byte_of_octet c \<noteq> 9\<close> by blast+
  then show ?thesis using L(2) n by (simp add: netty_bytes_of_string_def netty_is_continuation_line_def)
qed

theorem es_handle_line_accumulates:
  assumes \<open>parses_field_line L (n, v)\<close> \<open>netty_ds_message st \<noteq> None\<close> \<open>es_pending_valid st\<close>
  shows \<open>\<exists>st1. netty_read_headers_handle_line_checked variant st (netty_bytes_of_string L) = Netty_st_ok st1 \<and>
    es_headers_so_far st1 = es_headers_so_far st @ [(map netty_byte_of_octet n, v)] \<and> es_pending_valid st1 \<and> netty_ds_message st1 \<noteq> None\<close>
proof -
  note accepted = es_field_line_accepted_of_parses[OF assms(1)]
  note split = es_decoder_field_line_split[OF accepted]
  note not_cont = es_field_line_not_continuation[OF assms(1), of \<open>netty_ds_name st \<noteq> None\<close>]
  from es_add_pending_header_of_valid[OF assms(3,2)]
  obtain st0 where pending: \<open>netty_add_pending_header st = Netty_st_ok st0\<close> \<open>netty_ds_headers st0 = es_headers_so_far st\<close> \<open>netty_ds_message st0 \<noteq> None\<close>
    by blast
  have handled: \<open>netty_read_headers_handle_line_checked variant st (netty_bytes_of_string L) =
    Netty_st_ok (st0\<lparr> netty_ds_name := Some (map netty_byte_of_octet n), netty_ds_value := v \<rparr>)\<close>
    using not_cont pending(1) split(1)
    by (simp add: netty_read_headers_handle_line_checked_def netty_read_headers_handle_line_def netty_st_bind_def netty_is_decoding_request_def)
  have valid: \<open>netty_headers_add [] (map netty_byte_of_octet n) v = Netty_returns [(map netty_byte_of_octet n, v)]\<close>
    using split(2) accepted by simp
  show ?thesis
    using handled pending(2,3) valid
    by (auto simp: es_headers_so_far_def es_pending_header_def es_pending_valid_def netty_ds_headers_def)
qed

primrec es_handle_lines ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> octet list list \<Rightarrow> netty_st_result\<close> where
  \<open>es_handle_lines variant st [] = Netty_st_ok st\<close>
| \<open>es_handle_lines variant st (L # Ls) =
    (case netty_read_headers_handle_line_checked variant st (netty_bytes_of_string L) of
       Netty_st_ok st1 \<Rightarrow> es_handle_lines variant st1 Ls
     | Netty_st_fails st1 e \<Rightarrow> Netty_st_fails st1 e)\<close>

theorem es_handle_lines_accumulate:
  assumes \<open>list_all2 parses_field_line Ls fs\<close> \<open>netty_ds_message st \<noteq> None\<close> \<open>es_pending_valid st\<close>
  shows \<open>\<exists>st1. es_handle_lines variant st Ls = Netty_st_ok st1 \<and> es_headers_so_far st1 = es_headers_so_far st @ es_headers_of_fields fs \<and>
    es_pending_valid st1 \<and> netty_ds_message st1 \<noteq> None\<close>
  using assms
proof (induction Ls fs arbitrary: st rule: list_all2_induct)
  case Nil
  then show ?case by (simp add: es_headers_of_fields_def)
next
  case (Cons L Ls nv fs)
  obtain n v where nv: \<open>nv = (n, v)\<close> by (cases nv)
  from es_handle_line_accumulates[of L n v st variant] Cons.hyps(1) Cons.prems nv
  obtain st1 where one: \<open>netty_read_headers_handle_line_checked variant st (netty_bytes_of_string L) = Netty_st_ok st1\<close>
    \<open>es_headers_so_far st1 = es_headers_so_far st @ [(map netty_byte_of_octet n, v)]\<close> \<open>es_pending_valid st1\<close> \<open>netty_ds_message st1 \<noteq> None\<close> by blast
  from Cons.IH[OF one(4,3)] obtain st2 where \<open>es_handle_lines variant st1 Ls = Netty_st_ok st2\<close> \<open>es_headers_so_far st2 = es_headers_so_far st1 @ es_headers_of_fields fs\<close>
    \<open>es_pending_valid st2\<close> \<open>netty_ds_message st2 \<noteq> None\<close> by blast
  then show ?case using one nv by (auto simp: es_headers_of_fields_def)
qed

text \<open>
  \<^bold>\<open>The block.\<close> Starting from a message without headers and without a pending header (what @{const netty_new_request} and the request-line stage leave), the lines of a request that the
  specification parses are accumulated, and the final @{const netty_add_pending_header} of @{const netty_read_headers_finish} puts them all into the message: the decoder's
  headers are @{const es_headers_of_fields} of the fields of the request, so that the lookups of the framing steps see the specification's @{const field_values}.
\<close>

theorem es_header_block_accumulates:
  assumes \<open>list_all2 parses_field_line Ls (req_fields req)\<close> \<open>netty_ds_message st \<noteq> None\<close> \<open>netty_ds_headers st = []\<close> \<open>netty_ds_name st = None\<close>
  shows \<open>\<exists>st1 st2. es_handle_lines variant st Ls = Netty_st_ok st1 \<and> netty_add_pending_header st1 = Netty_st_ok st2 \<and>
    netty_ds_headers st2 = es_headers_of_fields (req_fields req) \<and>
    netty_headers_get_all (netty_ds_headers st2) netty_header_name_content_length = field_values req ''Content-Length'' \<and>
    netty_headers_get_all (netty_ds_headers st2) netty_header_name_transfer_encoding = field_values req ''Transfer-Encoding''\<close>
proof -
  have valid: \<open>es_pending_valid st\<close> using assms(4) by (simp add: es_pending_valid_def)
  from es_handle_lines_accumulate[OF assms(1,2) valid]
  obtain st1 where lines: \<open>es_handle_lines variant st Ls = Netty_st_ok st1\<close> \<open>es_headers_so_far st1 = es_headers_so_far st @ es_headers_of_fields (req_fields req)\<close>
    \<open>es_pending_valid st1\<close> \<open>netty_ds_message st1 \<noteq> None\<close> by blast
  from es_add_pending_header_of_valid[OF lines(3,4)]
  obtain st2 where \<open>netty_add_pending_header st1 = Netty_st_ok st2\<close> \<open>netty_ds_headers st2 = es_headers_so_far st1\<close> by blast
  moreover have \<open>es_headers_so_far st = []\<close> using assms(3,4) by (simp add: es_headers_so_far_def es_pending_header_def)
  ultimately show ?thesis using lines(1,2) es_get_all_content_length es_get_all_transfer_encoding by auto
qed

end
