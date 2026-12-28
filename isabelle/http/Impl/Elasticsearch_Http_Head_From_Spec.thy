theory Elasticsearch_Http_Head_From_Spec
  imports Elasticsearch_Http_Head_Completeness Elasticsearch_Http_Header_Block_End
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>From the specification's field lines to @{const es_ok_stage_block}.\<close> The head theorem @{text es_head_accepted_for_all_segmentations} has the premise @{const es_ok_stage_block}: the
  header lines of the block are handled by the line handler of @{verbatim \<open>readHeaders\<close>} without failure, the end of the block succeeds, and the block fits the header budget.
  This theory derives the \<^emph>\<open>line part\<close> from the specification: if every line of the block is a field line of RFC 9112 (@{const parses_field_line}, the grammar that the
  request model uses) then the line handler accepts it, whatever the lines before it were. The converse of @{text es_field_line_agreement} (the C1 direction) is the
  statement that a line the decoder accepts parses; this is the other direction, used through @{text es_field_line_accepted_of_parses}.

  \<^enum> Section 1: one line. A field line is accepted by @{const netty_read_headers_handle_line_checked}: it is not taken for an obs-fold continuation (its first octet is a token character, not SP or
    HTAB), @{const netty_split_header} splits it, and the pending header that it flushes passes the validators (@{text es_handle_field_line}).
  \<^enum> Section 2: the block. By induction on the lines, @{const es_handles_ok} for the lines is the success of the end of the block on the headers that the lines contribute
    (@{text es_handles_ok_iff_block_end_ok}).
  \<^enum> Section 3: the theorem @{text es_ok_stage_block_of_field_lines}.

  \<^bold>\<open>What remains a premise.\<close> (1) The end of the block, @{text es_block_end_ok}: the Host check (AF-04), the Content-Length check and the Transfer-Encoding check
  (@{const netty_read_headers_finish}) succeed for the headers that the field lines contribute. Their derivation from the framing rules of RFC 9112 \<section>6.3 and the Host rule of \<section>3.2
  would be the converse of @{text Elasticsearch_Http_Framing_Agreement}, @{text Elasticsearch_Http_Header_Accumulation} and the Host part of @{text Elasticsearch_Http_Head_Characterisation}; it is not done.
  (2) The budget @{const es_header_budget_ok}: it is a limit of the configuration (@{const netty_config_max_header_size}), not a syntax rule. Both are named premises, not hidden in the proofs.
\<close>

section \<open>1. One field line\<close>

text \<open>
  The state after the line handler has taken a field line: the pending header (if any) has been added to the headers and the line is the new pending header.
  A header is \<^emph>\<open>pending ok\<close> if the name and value validators of @{const netty_headers_add} accept it, so that adding it will not throw.
\<close>

definition es_pending_header_ok :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>es_pending_header_ok st =
    (case netty_ds_name st of None \<Rightarrow> True | Some name \<Rightarrow> (\<exists>headers. netty_headers_add [] name (netty_ds_value st) = Netty_returns headers))\<close>

definition es_after_field_line :: \<open>netty_decoder_state \<Rightarrow> octet list \<times> octet list \<Rightarrow> netty_decoder_state\<close> where
  \<open>es_after_field_line st name_value =
    (let flushed =
           (case netty_ds_name st of
              None \<Rightarrow> st
            | Some name \<Rightarrow> netty_ds_set_headers st (netty_ds_headers st @ [(name, netty_ds_value st)]))
     in flushed\<lparr> netty_ds_name := Some (netty_bytes_of_string (fst name_value)), netty_ds_value := snd name_value \<rparr>)\<close>

lemma es_headers_add_appends:
  assumes \<open>netty_headers_add [] name field_val = Netty_returns headers\<close>
  shows \<open>netty_headers_add headers0 name field_val = Netty_returns (headers0 @ [(name, field_val)])\<close>
  using assms by (auto simp: netty_headers_add_def netty_headers_add_with_def split: option.splits)

lemma es_field_line_first_octet_is_not_blank:
  assumes \<open>parses_field_line line (name, field_val)\<close>
  shows \<open>hd (netty_bytes_of_string line) \<noteq> 32\<close> \<open>hd (netty_bytes_of_string line) \<noteq> 9\<close> \<open>line \<noteq> []\<close>
proof -
  from assms obtain ows1 ows2 where p: \<open>name \<in> lang field_name\<close> \<open>line = name @ colon_octet # ows1 @ field_val @ ows2\<close>
    by (auto elim: parses_field_line_E)
  note facts = es_field_name_facts[OF p(1)]
  from facts(1) obtain first rest where name: \<open>name = first # rest\<close> by (cases name) auto
  with facts(2) have first: \<open>netty_is_valid_token_char (netty_byte_of_octet first)\<close> by simp
  have blank: \<open>\<not> netty_is_valid_token_char 32\<close> \<open>\<not> netty_is_valid_token_char 9\<close> by eval+
  have hd: \<open>hd (netty_bytes_of_string line) = netty_byte_of_octet first\<close> using p(2) name by (simp add: netty_bytes_of_string_def)
  show \<open>hd (netty_bytes_of_string line) \<noteq> 32\<close> \<open>hd (netty_bytes_of_string line) \<noteq> 9\<close> using hd first blank by auto
  show \<open>line \<noteq> []\<close> using p(2) name by simp
qed

text \<open>
  \<^bold>\<open>One line.\<close> A field line of the grammar, after a state whose pending header is ok, is handled without failure, and the new pending header is ok. This is
  @{text es_field_line_accepted_of_parses} (the split and the validators accept it) together with the fact that the line is not a continuation line.
\<close>

lemma es_handle_field_line:
  assumes \<open>parses_field_line line (name, field_val)\<close> \<open>es_pending_header_ok st\<close>
  shows \<open>netty_read_headers_handle_line_checked variant st (netty_bytes_of_string line) = Netty_st_ok (es_after_field_line st (name, field_val))\<close>
    \<open>es_pending_header_ok (es_after_field_line st (name, field_val))\<close>
proof -
  from es_field_line_accepted_of_parses[OF assms(1)]
  obtain split_name where accepted: \<open>es_decoder_field_line line = Netty_returns (split_name, field_val)\<close> \<open>split_name = netty_bytes_of_string name\<close>
    by (simp add: netty_bytes_of_string_def)
  from accepted(1) obtain pair where split: \<open>netty_split_header True (netty_bytes_of_string line) = Netty_returns pair\<close>
    and add: \<open>netty_headers_add [] (fst pair) (snd pair) = Netty_returns [(fst pair, snd pair)]\<close>
    by (auto simp: es_decoder_field_line_def netty_bind_def netty_headers_add_def netty_headers_add_with_def
        split: netty_result.splits option.splits)
  from accepted(1) split add have pair: \<open>pair = (split_name, field_val)\<close>
    by (auto simp: es_decoder_field_line_def netty_bind_def split: netty_result.splits)
  have not_continuation: \<open>\<not> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd (netty_bytes_of_string line))\<close>
    using es_field_line_first_octet_is_not_blank[OF assms(1)] by (simp add: netty_is_continuation_line_def)
  have flush: \<open>netty_add_pending_header st = Netty_st_ok (case netty_ds_name st of None \<Rightarrow> st
      | Some name \<Rightarrow> netty_ds_set_headers st (netty_ds_headers st @ [(name, netty_ds_value st)]))\<close>
    using assms(2) es_headers_add_appends
    by (cases \<open>netty_ds_name st\<close>) (auto simp: netty_add_pending_header_def es_pending_header_ok_def)
  show \<open>netty_read_headers_handle_line_checked variant st (netty_bytes_of_string line) = Netty_st_ok (es_after_field_line st (name, field_val))\<close>
    using not_continuation flush split pair accepted(2)
    by (cases \<open>netty_ds_name st\<close>)
      (simp_all add: netty_read_headers_handle_line_checked_def netty_read_headers_handle_line_def netty_st_bind_def es_after_field_line_def
        netty_is_decoding_request_def)
  show \<open>es_pending_header_ok (es_after_field_line st (name, field_val))\<close>
    using add pair accepted(2) by (simp add: es_pending_header_ok_def es_after_field_line_def Let_def split: option.splits)
qed

section \<open>2. The block\<close>

text \<open>
  \<^bold>\<open>The end of the block.\<close> @{text es_state_after_fields} is the state of the decoder after the line handler has taken the field lines of the block in turn. The premise
  @{text es_block_end_ok} says that the end of the block (@{const netty_read_headers_finish}: flush the pending header, then the Host, Content-Length and Transfer-Encoding
  checks) succeeds in that state.
\<close>

definition es_state_after_fields :: \<open>netty_decoder_state \<Rightarrow> (octet list \<times> octet list) list \<Rightarrow> netty_decoder_state\<close> where
  \<open>es_state_after_fields st pairs = foldl es_after_field_line st pairs\<close>

definition es_block_end_ok ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> (octet list \<times> octet list) list \<Rightarrow> bool\<close> where
  \<open>es_block_end_ok variant config st pairs = (\<exists>st1. netty_read_headers_finish variant config (es_state_after_fields st pairs) = Netty_st_ok st1)\<close>

lemma es_handles_ok_of_field_lines:
  assumes \<open>list_all2 parses_field_line block pairs\<close> \<open>es_pending_header_ok st\<close> \<open>es_block_end_ok variant config st pairs\<close>
  shows \<open>es_handles_ok variant config st (map netty_bytes_of_string block)\<close>
  using assms
proof (induction block arbitrary: pairs st)
  case Nil
  then show ?case by (auto simp: es_block_end_ok_def es_state_after_fields_def)
next
  case (Cons line block)
  from Cons.prems(1) obtain name field_val rest where pairs: \<open>pairs = (name, field_val) # rest\<close> \<open>parses_field_line line (name, field_val)\<close> \<open>list_all2 parses_field_line block rest\<close>
    by (auto simp: list_all2_Cons1)
  note one = es_handle_field_line[OF pairs(2) Cons.prems(2)]
  show ?case
    using Cons.IH[OF pairs(3) one(2)] Cons.prems(3) one(1) pairs(1) by (simp add: es_block_end_ok_def es_state_after_fields_def)
qed

section \<open>3. The premise of the head theorem\<close>

text \<open>
  For a block of field lines of the grammar the line part of @{const es_ok_stage_block} is derived. What remains is stated as two named premises about the template state that the
  stage creates from the request line: @{text es_block_end_ok} (Host, Content-Length and Transfer-Encoding) and @{const es_header_budget_ok}. No header may be pending when the block starts,
  which holds in the initial state and after every message (@{const netty_ds_name} is @{const None}).
\<close>

theorem es_ok_stage_block_of_field_lines:
  assumes \<open>list_all2 parses_field_line block pairs\<close> \<open>netty_ds_name st = None\<close>
    and end_of_block: \<open>\<And>parsed_line. es_block_end_ok variant config (es_head_template st parsed_line) pairs\<close>
    and budget: \<open>\<And>parsed_line. es_header_budget_ok (es_head_template st parsed_line) (map netty_bytes_of_string block)\<close>
  shows \<open>es_ok_stage_block variant config st line (map netty_bytes_of_string block)\<close>
  unfolding es_ok_stage_block_def
  using es_handles_ok_of_field_lines[OF assms(1) _ end_of_block] budget assms(2)
  by (simp add: es_pending_header_ok_def es_head_template_def)

end
