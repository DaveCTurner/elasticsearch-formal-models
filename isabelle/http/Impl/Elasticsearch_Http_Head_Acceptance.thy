theory Elasticsearch_Http_Head_Acceptance
  imports Elasticsearch_Http_Header_Accumulation Elasticsearch_Http_Head_Phases
begin

text \<open>
  \<^bold>\<open>Head acceptance (the head half of C2), first cut: the header phase on a complete head.\<close>
  This theory is the converse of @{text Elasticsearch_Http_Head_Doom}: instead of "a defect makes the decoder fail" it proves "a head the specification accepts, and that is
  within the length budget, does not make the decoder fail". Nothing is output early and no failed head is produced. It is \<^emph>\<open>not finished\<close>:

  \<^item> Part 1 (parser): a LF-free buffer within the budget makes the header parser wait; a complete line within the budget is returned
    (@{text es_header_parser_step_waits}, @{text es_header_parser_step_returns_line}). The budget of a block of lines is the total plus one (as shipped; the total with the AF-18 fix)
    (@{text es_header_budget_ok}); as shipped, a head that exactly fills @{const netty_hp_max_length} is rejected by Netty when a read ends between CR and LF; with the AF-18 fix the plus one is not needed.
  \<^item> Part 2 (line handler): the line handler and the end of the block (@{text es_handles_ok}) do not depend on the buffer and the parser
    (@{text es_handles_ok_ignores_input}), so they can be moved across parser steps.
  \<^item> Part 3 (loop): @{text es_header_loop_accepts_complete_head}: if every line is handled and the end of the block succeeds, the loop of @{verbatim \<open>readHeaders\<close>}
    consumes the head and hands over to the next state with the rest of the stream in the buffer.

  Done in @{text Elasticsearch_Http_Head_Completeness}: the same for every cutting of the head (prefix invariant), the request-line stage on a prefix, the call loop of the decoder and the single
  theorem @{text es_head_accepted_for_all_segmentations}. Still open: deriving @{text es_handles_ok} (Host, Content-Length, Transfer-Encoding at the end of the block) from the specification.
\<close>

section \<open>Part 1. The header parser on a head within its length budget\<close>

text \<open>
  The header parser (@{const netty_header_parser_parse}) counts the bytes of the header lines in @{const netty_hp_size} and throws when a line would take the total above
  @{const netty_hp_max_length}. It also throws when no LF has arrived and the bytes waiting (which may include the CR that precedes the LF) exceed what is left of the budget.
  As shipped, the \<^emph>\<open>budget\<close> of a block of lines is therefore not the total of the lines, but the total plus one: the CR of a CRLF may arrive without its LF.
  With the AF-18 fix (netty/netty#19194, @{const netty_hp_cr_at_limit_waits}) the parser waits for the LF in that case, and the budget is just the total of the lines.
\<close>

definition es_header_budget_ok :: \<open>netty_decoder_state \<Rightarrow> int list list \<Rightarrow> bool\<close> where
  \<open>es_header_budget_ok st lines =
    (netty_hp_size (netty_ds_header_parser st) + sum_list (map length lines) + (if netty_hp_cr_at_limit_waits (netty_ds_header_parser st) then 0 else 1)
      \<le> netty_hp_max_length (netty_ds_header_parser st))\<close>

lemma es_header_parser_step_waits:
  assumes \<open>10 \<notin> set (netty_ds_buffer st)\<close> \<open>length (netty_ds_buffer st) \<le> netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)\<close>
  shows \<open>netty_header_parser_step config st = (st, Netty_parse_incomplete)\<close>
proof -
  have \<open>netty_buffer_index_of (netty_ds_buffer st) 0 to_index 10 = None\<close> for to_index
    using assms(1) by (auto simp: netty_buffer_index_of_def netty_first_index_def dest: in_set_takeD)
  then show ?thesis
    using assms(2) by (simp add: netty_header_parser_step_def netty_header_parser_parse_def Let_def)
qed

lemma es_header_parser_step_waits_at_limit:
  assumes \<open>10 \<notin> set (netty_ds_buffer st)\<close> \<open>netty_hp_cr_at_limit_waits (netty_ds_header_parser st)\<close>
    \<open>length (netty_ds_buffer st) = netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st) + 1\<close>
    \<open>last (netty_ds_buffer st) = 13\<close>
  shows \<open>netty_header_parser_step config st = (st, Netty_parse_incomplete)\<close>
proof -
  have \<open>netty_buffer_index_of (netty_ds_buffer st) 0 to_index 10 = None\<close> for to_index
    using assms(1) by (auto simp: netty_buffer_index_of_def netty_first_index_def dest: in_set_takeD)
  moreover have ne: \<open>netty_ds_buffer st \<noteq> []\<close> using assms(3) by (cases \<open>netty_ds_buffer st\<close>) auto
  moreover have \<open>netty_ds_buffer st ! (netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)) = 13\<close>
    using last_conv_nth[OF ne] assms(3,4) by simp
  ultimately show ?thesis
    using assms(2,3) by (simp add: netty_header_parser_step_def netty_header_parser_parse_def Let_def)
qed

lemma es_header_parser_step_returns_line:
  assumes \<open>10 \<notin> set line\<close> \<open>netty_ds_buffer st = line @ 13 # 10 # rest\<close>
    \<open>length line \<le> netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)\<close>
  shows \<open>netty_header_parser_step config st =
    (st\<lparr> netty_ds_buffer := rest, netty_ds_header_parser := (netty_ds_header_parser st)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st) + length line \<rparr> \<rparr>,
     Netty_parse_line line)\<close>
proof -
  let ?remaining_size = \<open>netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)\<close>
  have in_window: \<open>Suc (length line) < min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close> using assms(3) by simp
  have fits: \<open>line \<noteq> [] \<Longrightarrow> \<not> netty_hp_max_length (netty_ds_header_parser st) < netty_hp_size (netty_ds_header_parser st) + length line\<close>
    using assms(3) by (cases line) auto
  show ?thesis
    using es_buffer_index_of_line_feed[OF assms(1), of rest \<open>min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close>] in_window assms(3) fits
    by (cases \<open>line = []\<close>) (simp_all add: netty_header_parser_step_def netty_header_parser_parse_def Let_def assms(2))
qed

section \<open>Part 2. The line handler and the end of the block\<close>

text \<open>
  @{text es_handles_ok}: the lines of the block, in order, are handled without failure by the line handler of @{verbatim \<open>readHeaders\<close>}
  (@{const netty_read_headers_handle_line_checked}) and the end of the block (@{const netty_read_headers_finish}: pending header, Host, Content-Length, Transfer-Encoding) succeeds.
  This is the one place where the framing rules of the specification (RFC 9112 \<section>6.3) and the Host rule (RFC 9112 \<section>3.2) enter the acceptance of a head;
  deriving it from the specification's field lines is not yet done (the premise is carried by @{text es_ok_stage_block} in @{text Elasticsearch_Http_Head_Completeness}).
\<close>

primrec es_handles_ok :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> int list list \<Rightarrow> bool\<close> where
  \<open>es_handles_ok variant config st [] = (\<exists>st1. netty_read_headers_finish variant config st = Netty_st_ok st1)\<close>
| \<open>es_handles_ok variant config st (line # lines) =
    (case netty_read_headers_handle_line_checked variant st line of
       Netty_st_ok st1 \<Rightarrow> es_handles_ok variant config st1 lines
     | Netty_st_fails st1 exception \<Rightarrow> False)\<close>

definition es_with_input :: \<open>int list \<Rightarrow> netty_header_parser \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state\<close> where
  \<open>es_with_input b p st = st\<lparr> netty_ds_buffer := b, netty_ds_header_parser := p \<rparr>\<close>

definition es_map_st_result :: \<open>(netty_decoder_state \<Rightarrow> netty_decoder_state) \<Rightarrow> netty_st_result \<Rightarrow> netty_st_result\<close> where
  \<open>es_map_st_result f r = (case r of Netty_st_ok st \<Rightarrow> Netty_st_ok (f st) | Netty_st_fails st e \<Rightarrow> Netty_st_fails (f st) e)\<close>

lemma es_add_pending_header_ignores_input:
  \<open>netty_add_pending_header (es_with_input b p st) = es_map_st_result (es_with_input b p) (netty_add_pending_header st)\<close>
  by (cases \<open>netty_ds_name st\<close>)
    (auto simp: netty_add_pending_header_def es_map_st_result_def es_with_input_def netty_ds_set_headers_def netty_ds_headers_def split: netty_result.splits)

lemma es_host_check_ignores_input:
  \<open>netty_check_host_header_assumed_fix_af_04 variant (es_with_input b p st) = es_map_st_result (es_with_input b p) (netty_check_host_header_assumed_fix_af_04 variant st)\<close>
  by (auto simp: netty_check_host_header_assumed_fix_af_04_def es_map_st_result_def es_with_input_def Let_def split: option.splits)

lemma es_content_length_step_ignores_input:
  \<open>netty_read_headers_content_length variant config (es_with_input b p st) = es_map_st_result (es_with_input b p) (netty_read_headers_content_length variant config st)\<close>
  by (auto simp: netty_read_headers_content_length_def es_map_st_result_def es_with_input_def netty_ds_set_headers_def netty_ds_headers_def Let_def
      split: option.splits netty_result.splits)

lemma es_chunked_with_content_length_ignores_input:
  \<open>netty_handle_transfer_encoding_chunked_with_content_length config (es_with_input b p st) =
    es_map_st_result (es_with_input b p) (netty_handle_transfer_encoding_chunked_with_content_length config st)\<close>
  by (auto simp: netty_handle_transfer_encoding_chunked_with_content_length_def es_map_st_result_def es_with_input_def netty_ds_set_headers_def netty_ds_headers_def
      netty_clear_content_length_def Let_def split: option.splits)

lemma es_transfer_encoding_step_ignores_input:
  \<open>netty_read_headers_transfer_encoding variant config (es_with_input b p st) = es_map_st_result (es_with_input b p) (netty_read_headers_transfer_encoding variant config st)\<close>
proof -
  have *: \<open>netty_ds_headers (es_with_input b p st) = netty_ds_headers st\<close> \<open>netty_ds_message (es_with_input b p st) = netty_ds_message st\<close>
    \<open>netty_ds_content_length (es_with_input b p st) = netty_ds_content_length st\<close> by (simp_all add: es_with_input_def netty_ds_headers_def)
  have upd: \<open>es_with_input b p (st\<lparr> netty_ds_chunked := c \<rparr>) = (es_with_input b p st)\<lparr> netty_ds_chunked := c \<rparr>\<close>
    \<open>es_with_input b p (st\<lparr> netty_ds_state := d \<rparr>) = (es_with_input b p st)\<lparr> netty_ds_state := d \<rparr>\<close> for c d
    by (simp_all add: es_with_input_def)
  show ?thesis
    unfolding netty_read_headers_transfer_encoding_def Let_def * 
    by (auto simp: es_map_st_result_def netty_st_bind_def upd[symmetric] es_chunked_with_content_length_ignores_input
        split: if_splits netty_result.splits netty_st_result.splits)
       (simp_all add: es_with_input_def)
qed

lemma es_bind_ignores_input:
  assumes \<open>\<And>s. f (es_with_input b p s) = es_map_st_result (es_with_input b p) (f s)\<close>
  shows \<open>netty_st_bind (es_map_st_result (es_with_input b p) r) f = es_map_st_result (es_with_input b p) (netty_st_bind r f)\<close>
  by (cases r) (simp_all add: es_map_st_result_def netty_st_bind_def assms)

lemma es_finish_ignores_input:
  \<open>netty_read_headers_finish variant config (es_with_input b p st) = es_map_st_result (es_with_input b p) (netty_read_headers_finish variant config st)\<close>
proof -
  have clear: \<open>(es_with_input b p s)\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr> = es_with_input b p (s\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>)\<close> for s
    by (simp add: es_with_input_def)
  have h: \<open>\<And>s. netty_check_host_header_assumed_fix_af_04 variant (es_with_input b p s) =
      es_map_st_result (es_with_input b p) (netty_check_host_header_assumed_fix_af_04 variant s)\<close>
    by (rule es_host_check_ignores_input)
  show ?thesis
    unfolding netty_read_headers_finish_def es_add_pending_header_ignores_input
    apply (rule es_bind_ignores_input)
    apply (simp only: clear)
    apply (subst es_host_check_ignores_input)
    apply (rule es_bind_ignores_input)
    apply (subst es_content_length_step_ignores_input)
    apply (rule es_bind_ignores_input)
    apply (rule es_transfer_encoding_step_ignores_input)
    done
qed

lemma es_handle_line_ignores_input:
  \<open>netty_read_headers_handle_line (es_with_input b p st) line = es_map_st_result (es_with_input b p) (netty_read_headers_handle_line st line)\<close>
proof -
  have name: \<open>netty_ds_name (es_with_input b p st) = netty_ds_name st\<close> \<open>netty_ds_value (es_with_input b p st) = netty_ds_value st\<close>
    by (simp_all add: es_with_input_def)
  have upd: \<open>(es_with_input b p s)\<lparr> netty_ds_name := n, netty_ds_value := v \<rparr> = es_with_input b p (s\<lparr> netty_ds_name := n, netty_ds_value := v \<rparr>)\<close>
    \<open>(es_with_input b p s)\<lparr> netty_ds_value := v \<rparr> = es_with_input b p (s\<lparr> netty_ds_value := v \<rparr>)\<close> for s n v
    by (simp_all add: es_with_input_def)
  show ?thesis
    unfolding netty_read_headers_handle_line_def name es_add_pending_header_ignores_input
    apply (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
     apply (simp add: es_map_st_result_def upd)
    apply (simp only: if_False)
    apply (rule es_bind_ignores_input)
    apply (simp add: es_map_st_result_def es_with_input_def split: netty_result.splits prod.splits)
    done
qed

lemma es_handle_line_checked_ignores_input:
  \<open>netty_read_headers_handle_line_checked variant (es_with_input b p st) line = es_map_st_result (es_with_input b p) (netty_read_headers_handle_line_checked variant st line)\<close>
proof -
  have nm: \<open>netty_ds_name (es_with_input b p st) = netty_ds_name st\<close> by (simp add: es_with_input_def)
  show ?thesis
  proof (cases \<open>netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
  case True
  then show ?thesis
    by (simp add: netty_read_headers_handle_line_checked_def es_map_st_result_def nm)
next
  case False
  have False': \<open>\<not> (netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name (es_with_input b p st) \<noteq> None) (hd line))\<close>
    using False nm by simp
  show ?thesis
    unfolding netty_read_headers_handle_line_checked_def if_not_P[OF False] if_not_P[OF False']
    by (rule es_handle_line_ignores_input)
  qed
qed

lemma es_handles_ok_ignores_input:
  \<open>es_handles_ok variant config (es_with_input b p st) lines = es_handles_ok variant config st lines\<close>
proof (induction lines arbitrary: st)
  case Nil
  show ?case by (cases \<open>netty_read_headers_finish variant config st\<close>) (simp_all add: es_finish_ignores_input es_map_st_result_def)
next
  case (Cons line lines)
  show ?case
  proof (cases \<open>netty_read_headers_handle_line_checked variant st line\<close>)
    case (Netty_st_ok st1)
    then show ?thesis using Cons.IH[of st1]
      by (simp add: es_handle_line_checked_ignores_input es_map_st_result_def)
  next
    case (Netty_st_fails st1 e)
    then show ?thesis by (simp add: es_handle_line_checked_ignores_input es_map_st_result_def)
  qed
qed

section \<open>Part 3. The loop of @{verbatim \<open>readHeaders\<close>} on a complete head\<close>

text \<open>
  A function that ignores the input fields cannot change them: the line handler and the end of the block leave the buffer and the header parser as they were.
\<close>

lemma es_with_input_self: \<open>es_with_input (netty_ds_buffer st) (netty_ds_header_parser st) st = st\<close>
  by (simp add: es_with_input_def)

lemma es_handle_line_checked_keeps_input:
  assumes \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close> \<open>netty_ds_header_parser st1 = netty_ds_header_parser st\<close>
proof -
  have \<open>netty_read_headers_handle_line_checked variant st line =
    es_map_st_result (es_with_input (netty_ds_buffer st) (netty_ds_header_parser st)) (netty_read_headers_handle_line_checked variant st line)\<close>
    using es_handle_line_checked_ignores_input[of variant \<open>netty_ds_buffer st\<close> \<open>netty_ds_header_parser st\<close> st line] es_with_input_self by simp
  with assms have \<open>st1 = es_with_input (netty_ds_buffer st) (netty_ds_header_parser st) st1\<close> by (simp add: es_map_st_result_def)
  from arg_cong[OF this, of netty_ds_buffer] arg_cong[OF this, of netty_ds_header_parser]
  show \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close> \<open>netty_ds_header_parser st1 = netty_ds_header_parser st\<close> by (simp_all add: es_with_input_def)
qed

lemma es_finish_keeps_buffer:
  assumes \<open>netty_read_headers_finish variant config st = Netty_st_ok st1\<close>
  shows \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close>
proof -
  have \<open>netty_read_headers_finish variant config st =
    es_map_st_result (es_with_input (netty_ds_buffer st) (netty_ds_header_parser st)) (netty_read_headers_finish variant config st)\<close>
    using es_finish_ignores_input[of variant config \<open>netty_ds_buffer st\<close> \<open>netty_ds_header_parser st\<close> st] es_with_input_self by simp
  with assms have \<open>st1 = es_with_input (netty_ds_buffer st) (netty_ds_header_parser st) st1\<close> by (simp add: es_map_st_result_def)
  from arg_cong[OF this, of netty_ds_buffer] show ?thesis by (simp add: es_with_input_def)
qed

text \<open>
  \<^bold>\<open>The loop on a complete head.\<close> When every line of the head is handled without failure, the end of the block succeeds and the head is within the budget of the parser,
  the loop of @{verbatim \<open>readHeaders\<close>} consumes the head up to and including the empty line and hands over to the next state, with the rest of the stream still in the buffer.
\<close>

lemma es_header_parser_step_returns_line_with_input:
  assumes \<open>10 \<notin> set line\<close> \<open>netty_ds_buffer st = line @ 13 # 10 # rest\<close>
    \<open>length line \<le> netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)\<close>
  shows \<open>netty_header_parser_step config st =
    (es_with_input rest ((netty_ds_header_parser st)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st) + length line \<rparr>) st, Netty_parse_line line)\<close>
  using es_header_parser_step_returns_line[OF assms] by (simp add: es_with_input_def)

lemma es_header_loop_accepts_complete_head:
  assumes \<open>\<forall>header_line \<in> set (line # ls). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st = es_encode_header_lines ls @ 13 # 10 # tail\<close> \<open>es_handles_ok variant config st (line # ls)\<close>
    \<open>es_header_budget_ok st ls\<close> \<open>length (netty_ds_buffer st) + 1 \<le> fuel\<close>
  shows \<open>\<exists>st1. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_next (netty_ds_state st1)) \<and> netty_ds_buffer st1 = tail\<close>
  using assms
proof (induction ls arbitrary: line st fuel)
  case Nil
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  from Nil.prems(3) obtain st1 where handled: \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close>
    and ok1: \<open>es_handles_ok variant config st1 []\<close> by (cases \<open>netty_read_headers_handle_line_checked variant st line\<close>) auto
  note kept = es_handle_line_checked_keeps_input[OF handled]
  have buffer: \<open>netty_ds_buffer st1 = [] @ 13 # 10 # tail\<close> using kept(1) Nil.prems(2) by (simp add: es_encode_header_lines_def)
  have budget: \<open>length ([] :: int list) \<le> netty_hp_max_length (netty_ds_header_parser st1) - netty_hp_size (netty_ds_header_parser st1)\<close> by simp
  note step = es_header_parser_step_returns_line_with_input[of \<open>[]\<close> st1 tail config, OF _ buffer budget]
  have ok2: \<open>es_handles_ok variant config (es_with_input tail P st1) []\<close> for P by (subst es_handles_ok_ignores_input) (rule ok1)
  from ok2[of \<open>(netty_ds_header_parser st1)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st1) + length ([] :: int list) \<rparr>\<close>]
  obtain st3 where finish: \<open>netty_read_headers_finish variant config (es_with_input tail ((netty_ds_header_parser st1)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st1) + length ([] :: int list) \<rparr>) st1) = Netty_st_ok st3\<close>
    by auto
  have \<open>netty_ds_buffer st3 = tail\<close> using es_finish_keeps_buffer[OF finish] by (simp add: es_with_input_def)
  moreover have \<open>netty_read_headers_loop variant config fuel st line = (st3, Netty_headers_next (netty_ds_state st3))\<close>
  proof -
    from Nil.prems(1) have \<open>line \<noteq> []\<close> by simp
    from Nil.prems(2,5) fuel obtain fuel_rest where \<open>fuel_left = Suc fuel_rest\<close> by (cases fuel_left) (auto simp: es_encode_header_lines_def)
    with \<open>line \<noteq> []\<close> fuel handled step finish show ?thesis by simp
  qed
  ultimately show ?case by blast
next
  case (Cons next_line rest)
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  from Cons.prems(3) obtain st1 where handled: \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close>
    and ok1: \<open>es_handles_ok variant config st1 (next_line # rest)\<close> by (cases \<open>netty_read_headers_handle_line_checked variant st line\<close>) auto
  note kept = es_handle_line_checked_keeps_input[OF handled]
  have next_ok: \<open>next_line \<noteq> [] \<and> 10 \<notin> set next_line\<close> using Cons.prems(1) by simp
  have buffer: \<open>netty_ds_buffer st1 = next_line @ 13 # 10 # (es_encode_header_lines rest @ 13 # 10 # tail)\<close>
    using kept(1) Cons.prems(2) by (simp add: es_encode_header_lines_def)
  have budget: \<open>length next_line \<le> netty_hp_max_length (netty_ds_header_parser st1) - netty_hp_size (netty_ds_header_parser st1)\<close>
    using Cons.prems(4) kept(2) by (simp add: es_header_budget_ok_def)
  note step = es_header_parser_step_returns_line_with_input[of next_line st1 \<open>es_encode_header_lines rest @ 13 # 10 # tail\<close> config, OF _ buffer budget]
  let ?st2 = \<open>es_with_input (es_encode_header_lines rest @ 13 # 10 # tail) ((netty_ds_header_parser st1)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st1) + length next_line \<rparr>) st1\<close>
  have ok2: \<open>es_handles_ok variant config ?st2 (next_line # rest)\<close> by (subst es_handles_ok_ignores_input) (rule ok1)
  have budget2: \<open>es_header_budget_ok ?st2 rest\<close> using Cons.prems(4) kept(2) by (simp add: es_header_budget_ok_def es_with_input_def)
  have fuel2: \<open>length (netty_ds_buffer ?st2) + 1 \<le> fuel_left\<close> using Cons.prems(5) fuel kept(1) Cons.prems(2)
    by (simp add: es_with_input_def es_encode_header_lines_def)
  have lines2: \<open>\<forall>header_line \<in> set (next_line # rest). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close> using Cons.prems(1) by simp
  have buffer2: \<open>netty_ds_buffer ?st2 = es_encode_header_lines rest @ 13 # 10 # tail\<close> by (simp add: es_with_input_def)
  from Cons.IH[OF lines2 buffer2 ok2 budget2 fuel2]
  obtain st4 where
    st4: \<open>netty_read_headers_loop variant config fuel_left ?st2 next_line = (st4, Netty_headers_next (netty_ds_state st4)) \<and> netty_ds_buffer st4 = tail\<close>
    by blast
  have stepn: \<open>netty_header_parser_step config st1 = (?st2, Netty_parse_line next_line)\<close> using step next_ok by blast
  have \<open>line \<noteq> []\<close> using Cons.prems(1) by simp
  with fuel handled stepn st4 show ?case by auto
qed

end
