theory Elasticsearch_Http_Head_Completeness
  imports Elasticsearch_Http_Head_Acceptance Elasticsearch_Http_Head_Doom
begin

section \<open>1. The handlers keep a successful message\<close>

text \<open>
  The request that the decoder emits at the end of the head is the message that it has been building. Nothing in the line handler or in the end of the block gives it a failed
  decoder result (only @{const netty_invalid_message} does that, and it also drops the message from the state): they change its headers and nothing else. This is stated for every
  handler that succeeds, so that the head completeness theorem can conclude that the emitted request has the result @{const Netty_decoder_success}.
\<close>

definition es_message_head :: \<open>netty_decoder_state \<Rightarrow> (netty_request_line \<times> netty_decoder_result) option\<close> where
  \<open>es_message_head st = map_option (\<lambda>m. (netty_req_line m, netty_req_result m)) (netty_ds_message st)\<close>

lemma es_message_head_of_set_headers [simp]: \<open>es_message_head (netty_ds_set_headers st h) = es_message_head st\<close>
  by (cases \<open>netty_ds_message st\<close>) (simp_all add: es_message_head_def netty_ds_set_headers_def)

lemma es_message_head_of_update [simp]:
  \<open>es_message_head (st\<lparr> netty_ds_content_length := n \<rparr>) = es_message_head st\<close>
  \<open>es_message_head (st\<lparr> netty_ds_chunked := c \<rparr>) = es_message_head st\<close>
  \<open>es_message_head (st\<lparr> netty_ds_name := nm, netty_ds_value := v \<rparr>) = es_message_head st\<close>
  \<open>es_message_head (st\<lparr> netty_ds_value := v \<rparr>) = es_message_head st\<close>
  \<open>es_message_head (st\<lparr> netty_ds_name := nm \<rparr>) = es_message_head st\<close>
  \<open>es_message_head (st\<lparr> netty_ds_state := s \<rparr>) = es_message_head st\<close>
  by (simp_all add: es_message_head_def)

lemma es_add_pending_header_keeps_message_head:
  assumes \<open>netty_add_pending_header st = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
  using assms by (auto simp: netty_add_pending_header_def split: option.splits netty_result.splits)

lemma es_handle_line_keeps_message_head:
  assumes \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
proof (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd header_line)\<close>)
  case True
  with assms show ?thesis by (auto simp: netty_read_headers_handle_line_def)
next
  case False
  show ?thesis
  proof (cases \<open>netty_add_pending_header st\<close>)
    case (Netty_st_ok st2)
    then show ?thesis
      using assms False es_add_pending_header_keeps_message_head[OF Netty_st_ok]
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def split: netty_result.splits prod.splits)
  next
    case (Netty_st_fails st2 exception2)
    then show ?thesis using assms False by (simp add: netty_read_headers_handle_line_def netty_st_bind_def)
  qed
qed

lemma es_handle_line_checked_keeps_message_head:
  assumes \<open>netty_read_headers_handle_line_checked variant st header_line = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
proof (cases \<open>netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd header_line)\<close>)
  case True
  with assms show ?thesis by (simp add: netty_read_headers_handle_line_checked_def)
next
  case False
  have \<open>netty_read_headers_handle_line_checked variant st header_line = netty_read_headers_handle_line st header_line\<close>
    unfolding netty_read_headers_handle_line_checked_def by (rule if_not_P[OF False])
  with assms have \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close> by simp
  then show ?thesis by (rule es_handle_line_keeps_message_head)
qed

lemma es_handle_line_checked_keeps_state:
  assumes \<open>netty_read_headers_handle_line_checked variant st header_line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_state st1 = netty_ds_state st\<close>
proof (cases \<open>netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd header_line)\<close>)
  case True
  with assms show ?thesis by (simp add: netty_read_headers_handle_line_checked_def)
next
  case False
  have \<open>netty_read_headers_handle_line_checked variant st header_line = netty_read_headers_handle_line st header_line\<close>
    unfolding netty_read_headers_handle_line_checked_def by (rule if_not_P[OF False])
  with assms have \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close> by simp
  then show ?thesis by (rule es_handle_line_keeps_state)
qed

lemma es_host_check_keeps_message_head:
  assumes \<open>netty_check_host_header_assumed_fix_af_04 variant st = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
  using assms by (auto simp: netty_check_host_header_assumed_fix_af_04_def Let_def split: option.splits if_splits)

lemma es_content_length_step_keeps_message_head:
  assumes \<open>netty_read_headers_content_length variant config st = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
  using assms unfolding netty_read_headers_content_length_def Let_def
  apply (simp del: netty_decimal_of_nat.simps split: if_split_asm netty_result.split_asm)
  apply (metis es_message_head_of_set_headers es_message_head_of_update(1))
  apply (metis es_message_head_of_update(1))
  apply (metis es_message_head_of_update(1))
  apply (metis es_message_head_of_update(1))
  done

lemma es_chunked_with_content_length_keeps_message_head:
  assumes \<open>netty_handle_transfer_encoding_chunked_with_content_length config st = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
  using assms
  by (auto simp: netty_handle_transfer_encoding_chunked_with_content_length_def netty_clear_content_length_def Let_def split: option.splits if_splits)

lemma es_transfer_encoding_step_keeps_message_head:
  assumes \<open>netty_read_headers_transfer_encoding variant config st = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
  using assms
  by (auto simp: netty_read_headers_transfer_encoding_def netty_st_bind_def Let_def es_chunked_with_content_length_keeps_message_head
      split: netty_result.splits netty_st_result.splits if_splits)

lemma es_finish_keeps_message_head:
  assumes \<open>netty_read_headers_finish variant config st = Netty_st_ok st1\<close>
  shows \<open>es_message_head st1 = es_message_head st\<close>
proof -
  from assms obtain st0 where pending: \<open>netty_add_pending_header st = Netty_st_ok st0\<close>
    by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  let ?st0 = \<open>st0\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  from assms pending obtain st2 where host: \<open>netty_check_host_header_assumed_fix_af_04 variant ?st0 = Netty_st_ok st2\<close>
    by (cases \<open>netty_check_host_header_assumed_fix_af_04 variant ?st0\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  from assms pending host obtain st3 where length: \<open>netty_read_headers_content_length variant config st2 = Netty_st_ok st3\<close>
    by (cases \<open>netty_read_headers_content_length variant config st2\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  from assms pending host length have te: \<open>netty_read_headers_transfer_encoding variant config st3 = Netty_st_ok st1\<close>
    by (simp add: netty_read_headers_finish_def netty_st_bind_def)
  show ?thesis
    using es_transfer_encoding_step_keeps_message_head[OF te] es_content_length_step_keeps_message_head[OF length] es_host_check_keeps_message_head[OF host]
      es_add_pending_header_keeps_message_head[OF pending]
    by simp
qed


definition es_message_ok :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>es_message_ok st = (\<exists>request_line. es_message_head st = Some (request_line, Netty_decoder_success))\<close>

lemma es_message_ok_of_head: \<open>es_message_head st1 = es_message_head st \<Longrightarrow> es_message_ok st \<Longrightarrow> es_message_ok st1\<close>
  by (simp add: es_message_ok_def)

lemma es_header_parser_step_keeps_message_head: \<open>netty_header_parser_step config st = (st1, outcome) \<Longrightarrow> es_message_head st1 = es_message_head st\<close>
  by (auto simp: netty_header_parser_step_def Let_def es_message_head_def)

lemma es_with_input_keeps_message_head [simp]: \<open>es_message_head (es_with_input b p st) = es_message_head st\<close>
  by (simp add: es_with_input_def es_message_head_def)

section \<open>2. The header phase on a prefix of the head\<close>

text \<open>
  \<^bold>\<open>The invariant.\<close> The decoder is part way through the header block: @{text ls} are the lines that the parser has not yet returned, @{text tail} is what follows the empty line,
  and @{text \<open>buffer @ future\<close>} is the stream that has not been consumed, which is the lines, the empty line and the tail. The lines are acceptable to the decoder:
  they are non-empty, without LF, handled without failure by the line handler of @{verbatim \<open>readHeaders\<close>} and the end of the block succeeds (@{const es_handles_ok}), and the lines fit
  in what is left of the header parser's budget (@{const es_header_budget_ok}), which is what makes the parser wait, not throw, whenever the buffer ends in the middle of a line.
\<close>

definition es_ok_header_inv ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_ok_header_inv variant config st future ls tail =
    ((\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
     netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail \<and>
     es_handles_ok variant config st ls \<and> es_header_budget_ok st ls \<and> es_message_ok st)\<close>

lemma es_lf_free_prefix_length:
  assumes \<open>prefix @ future = line @ 13 # 10 # rest\<close> \<open>10 \<notin> set prefix\<close>
  shows \<open>length prefix \<le> length line + 1\<close>
proof (rule ccontr)
  assume \<open>\<not> length prefix \<le> length line + 1\<close>
  then have long: \<open>length line + 2 \<le> length prefix\<close> by simp
  have \<open>take (length line + 2) (prefix @ future) = take (length line + 2) prefix\<close> using long by simp
  moreover have \<open>take (length line + 2) (line @ 13 # 10 # rest) = line @ [13, 10]\<close> by simp
  ultimately have \<open>line @ [13, 10] = take (length line + 2) prefix\<close> using assms(1) by simp
  moreover have \<open>10 \<in> set (line @ [13, 10])\<close> by simp
  ultimately have \<open>10 \<in> set (take (length line + 2) prefix)\<close> by simp
  then show False using assms(2) by (auto dest: in_set_takeD)
qed

lemma es_header_parser_step_waits_on_prefix:
  assumes \<open>netty_ds_buffer st @ future = line @ 13 # 10 # rest\<close> \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    \<open>netty_hp_size (netty_ds_header_parser st) + length line + (if netty_hp_cr_at_limit_waits (netty_ds_header_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_header_parser st)\<close>
  shows \<open>netty_header_parser_step config st = (st, Netty_parse_incomplete)\<close>
proof -
  have lf_free_length: \<open>length (netty_ds_buffer st) \<le> length line + 1\<close> by (rule es_lf_free_prefix_length[OF assms(1,2)])
  show ?thesis
  proof (cases \<open>length (netty_ds_buffer st) \<le> netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)\<close>)
    case True
    with assms(2) show ?thesis by (rule es_header_parser_step_waits)
  next
    case False
    with lf_free_length assms(3) have flag: \<open>netty_hp_cr_at_limit_waits (netty_ds_header_parser st)\<close> by (cases \<open>netty_hp_cr_at_limit_waits (netty_ds_header_parser st)\<close>) auto
    with False lf_free_length assms(3) have len: \<open>length (netty_ds_buffer st) = length line + 1\<close> by auto
    have \<open>netty_ds_buffer st = take (length line + 1) (netty_ds_buffer st @ future)\<close> using len by simp
    also have \<open>\<dots> = line @ [13]\<close> using assms(1) by simp
    finally have buffer_cr: \<open>netty_ds_buffer st = line @ [13]\<close> .
    have last_cr: \<open>last (netty_ds_buffer st) = 13\<close> using buffer_cr by simp
    have at_limit: \<open>length (netty_ds_buffer st) = netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st) + 1\<close>
      using len assms(3) flag False by auto
    show ?thesis by (rule es_header_parser_step_waits_at_limit[OF assms(2) flag at_limit last_cr])
  qed
qed

text \<open>
  \<^bold>\<open>The loop of @{verbatim \<open>readHeaders\<close>} on what has arrived.\<close> The line that has just been returned by the parser is handled, then the parser is asked for the next line. Whatever the cutting
  of the stream, the loop either reaches the end of the block, with the tail in the buffer and a successful message, or it stops because the next line is not complete, in which case the
  invariant holds again for the lines that remain, the buffer has no LF and the decoder is in the same state. It never throws.
\<close>

lemma es_ok_header_loop_on_prefix:
  assumes \<open>\<forall>header_line \<in> set (line # ls). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close> \<open>length (netty_ds_buffer st) + 1 \<le> fuel\<close>
    \<open>es_handles_ok variant config st (line # ls)\<close> \<open>es_header_budget_ok st ls\<close> \<open>es_message_ok st\<close>
  shows \<open>(\<exists>st1. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_next (netty_ds_state st1)) \<and>
      netty_ds_buffer st1 @ future = tail \<and> es_message_ok st1) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_incomplete) \<and>
      netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_ok_header_inv variant config st1 future remaining_lines tail)\<close>
  using assms
proof (induction ls arbitrary: line st fuel)
  case Nil
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  have line_ne: \<open>line \<noteq> []\<close> using Nil.prems(1) by simp
  from Nil.prems(4) obtain st1 where handled: \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close>
    and ok1: \<open>es_handles_ok variant config st1 []\<close> by (cases \<open>netty_read_headers_handle_line_checked variant st line\<close>) auto
  note kept = es_handle_line_checked_keeps_input[OF handled]
  have msg1: \<open>es_message_ok st1\<close> using es_message_ok_of_head[OF es_handle_line_checked_keeps_message_head[OF handled] Nil.prems(6)] .
  have buffer: \<open>netty_ds_buffer st1 @ future = [] @ 13 # 10 # tail\<close> using kept(1) Nil.prems(2) by (simp add: es_encode_header_lines_def)
  have budget1: \<open>netty_hp_size (netty_ds_header_parser st1) + length ([] :: int list) + (if netty_hp_cr_at_limit_waits (netty_ds_header_parser st1) then 0 else 1) \<le> netty_hp_max_length (netty_ds_header_parser st1)\<close>
    using Nil.prems(5) kept(2) by (simp add: es_header_budget_ok_def es_encode_header_lines_def)
  from es_prefix_of_line[of \<open>[]\<close> \<open>netty_ds_buffer st1\<close> future tail] buffer
  have cases: \<open>10 \<notin> set (netty_ds_buffer st1) \<or> (\<exists>prefix_rest. netty_ds_buffer st1 = 13 # 10 # prefix_rest \<and> prefix_rest @ future = tail)\<close> by simp
  show ?case
  proof (cases \<open>10 \<in> set (netty_ds_buffer st1)\<close>)
    case False
    note step = es_header_parser_step_waits_on_prefix[OF buffer False budget1, of config]
    have \<open>es_ok_header_inv variant config st1 future [] tail\<close>
      using buffer ok1 msg1 Nil.prems(5) kept(2) by (simp add: es_ok_header_inv_def es_header_budget_ok_def es_encode_header_lines_def)
    then show ?thesis
      using fuel line_ne handled step False kept(1) es_handle_line_checked_keeps_state[OF handled] by (intro disjI2 exI[of _ st1] exI[of _ \<open>[]\<close>]) simp
  next
    case True
    with cases obtain prefix_rest where st1_buffer: \<open>netty_ds_buffer st1 = [] @ 13 # 10 # prefix_rest\<close> and future: \<open>prefix_rest @ future = tail\<close> by auto
    have budget: \<open>length ([] :: int list) \<le> netty_hp_max_length (netty_ds_header_parser st1) - netty_hp_size (netty_ds_header_parser st1)\<close> by simp
    have empty_no_lf: \<open>10 \<notin> set ([] :: int list)\<close> by simp
    note step = es_header_parser_step_returns_line_with_input[of \<open>[]\<close> st1 prefix_rest config, OF empty_no_lf st1_buffer budget]
    let ?P = \<open>(netty_ds_header_parser st1)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st1) + length ([] :: int list) \<rparr>\<close>
    have ok2: \<open>es_handles_ok variant config (es_with_input prefix_rest ?P st1) []\<close> by (subst es_handles_ok_ignores_input) (rule ok1)
    then obtain st3 where finish: \<open>netty_read_headers_finish variant config (es_with_input prefix_rest ?P st1) = Netty_st_ok st3\<close> by auto
    have buf3: \<open>netty_ds_buffer st3 = prefix_rest\<close> using es_finish_keeps_buffer[OF finish] by (simp add: es_with_input_def)
    have msg3: \<open>es_message_ok st3\<close>
    proof (rule es_message_ok_of_head[OF _ msg1])
      show \<open>es_message_head st3 = es_message_head st1\<close> using es_finish_keeps_message_head[OF finish] by simp
    qed
    from Nil.prems(3) fuel kept(1) Nil.prems(2) st1_buffer
    obtain fuel_rest where \<open>fuel_left = Suc fuel_rest\<close>
      by (cases fuel_left) (auto simp: es_encode_header_lines_def)
    then show ?thesis
      using fuel line_ne handled step finish buf3 msg3 future by (intro disjI1) simp
  qed
next
  case (Cons next_line rest)
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  have line_ne: \<open>line \<noteq> []\<close> using Cons.prems(1) by simp
  from Cons.prems(4) obtain st1 where handled: \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close>
    and ok1: \<open>es_handles_ok variant config st1 (next_line # rest)\<close> by (cases \<open>netty_read_headers_handle_line_checked variant st line\<close>) auto
  note kept = es_handle_line_checked_keeps_input[OF handled]
  have msg1: \<open>es_message_ok st1\<close> using es_message_ok_of_head[OF es_handle_line_checked_keeps_message_head[OF handled] Cons.prems(6)] .
  have next_ok: \<open>next_line \<noteq> [] \<and> 10 \<notin> set next_line\<close> using Cons.prems(1) by simp
  have buffer: \<open>netty_ds_buffer st1 @ future = next_line @ 13 # 10 # (es_encode_header_lines rest @ 13 # 10 # tail)\<close>
    using kept(1) Cons.prems(2) by (simp add: es_encode_header_lines_def)
  have budget1: \<open>netty_hp_size (netty_ds_header_parser st1) + length next_line + (if netty_hp_cr_at_limit_waits (netty_ds_header_parser st1) then 0 else 1) \<le> netty_hp_max_length (netty_ds_header_parser st1)\<close>
    using Cons.prems(5) kept(2) by (simp add: es_header_budget_ok_def es_encode_header_lines_def)
  have inv1: \<open>es_ok_header_inv variant config st1 future (next_line # rest) tail\<close>
    using Cons.prems(1,2,5) buffer ok1 msg1 kept(2) by (simp add: es_ok_header_inv_def es_header_budget_ok_def es_encode_header_lines_def)
  from es_prefix_of_line[of next_line \<open>netty_ds_buffer st1\<close> future \<open>es_encode_header_lines rest @ 13 # 10 # tail\<close>] buffer next_ok
  have cases: \<open>10 \<notin> set (netty_ds_buffer st1) \<or> (\<exists>prefix_rest. netty_ds_buffer st1 = next_line @ 13 # 10 # prefix_rest \<and>
      prefix_rest @ future = es_encode_header_lines rest @ 13 # 10 # tail)\<close> by simp
  show ?case
  proof (cases \<open>10 \<in> set (netty_ds_buffer st1)\<close>)
    case False
    note step = es_header_parser_step_waits_on_prefix[OF buffer False budget1, of config]
    show ?thesis
      using fuel line_ne handled step False kept(1) inv1 es_handle_line_checked_keeps_state[OF handled] by (intro disjI2 exI[of _ st1] exI[of _ \<open>next_line # rest\<close>]) simp
  next
    case True
    with cases obtain prefix_rest where st1_buffer: \<open>netty_ds_buffer st1 = next_line @ 13 # 10 # prefix_rest\<close>
      and future: \<open>prefix_rest @ future = es_encode_header_lines rest @ 13 # 10 # tail\<close> by auto
    have budget: \<open>length next_line \<le> netty_hp_max_length (netty_ds_header_parser st1) - netty_hp_size (netty_ds_header_parser st1)\<close> using budget1 by simp
    note step = es_header_parser_step_returns_line_with_input[of next_line st1 prefix_rest config, OF conjunct2[OF next_ok] st1_buffer budget]
    let ?st2 = \<open>es_with_input prefix_rest ((netty_ds_header_parser st1)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st1) + length next_line \<rparr>) st1\<close>
    have ok2: \<open>es_handles_ok variant config ?st2 (next_line # rest)\<close> by (subst es_handles_ok_ignores_input) (rule ok1)
    have budget2: \<open>es_header_budget_ok ?st2 rest\<close> using Cons.prems(5) kept(2) by (simp add: es_header_budget_ok_def es_with_input_def es_encode_header_lines_def)
    have next_len: \<open>0 < length next_line\<close> using next_ok by simp
    have l1: \<open>length (netty_ds_buffer st1) = length next_line + 2 + length prefix_rest\<close> by (simp add: st1_buffer)
    have len: \<open>length (netty_ds_buffer st) = length next_line + 2 + length prefix_rest\<close> using l1 kept(1) by simp
    have fuel2: \<open>length (netty_ds_buffer ?st2) + 1 \<le> fuel_left\<close> using Cons.prems(3) fuel len next_len by (simp add: es_with_input_def)
    have lines2: \<open>\<forall>header_line \<in> set (next_line # rest). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close> using Cons.prems(1) by simp
    have buffer2: \<open>netty_ds_buffer ?st2 @ future = es_encode_header_lines rest @ 13 # 10 # tail\<close> using future by (simp add: es_with_input_def)
    have msg2: \<open>es_message_ok ?st2\<close> using msg1 by (simp add: es_message_ok_def)
    from Cons.IH[OF lines2 buffer2 fuel2 ok2 budget2 msg2]
    show ?thesis
    proof (elim disjE exE conjE)
      fix st4
      assume \<open>netty_read_headers_loop variant config fuel_left ?st2 next_line = (st4, Netty_headers_next (netty_ds_state st4))\<close> \<open>netty_ds_buffer st4 @ future = tail\<close> \<open>es_message_ok st4\<close>
      then show ?thesis using fuel line_ne handled step by (intro disjI1) auto
    next
      fix st4 remaining_lines
      assume loop: \<open>netty_read_headers_loop variant config fuel_left ?st2 next_line = (st4, Netty_headers_incomplete)\<close> \<open>netty_ds_state st4 = netty_ds_state ?st2\<close>
        \<open>10 \<notin> set (netty_ds_buffer st4)\<close> \<open>length (netty_ds_buffer st4) \<le> length (netty_ds_buffer ?st2)\<close>
        \<open>es_ok_header_inv variant config st4 future remaining_lines tail\<close>
      have \<open>length (netty_ds_buffer ?st2) \<le> length (netty_ds_buffer st)\<close> using len by (simp add: es_with_input_def)
      then show ?thesis
        using fuel line_ne handled step loop es_handle_line_checked_keeps_state[OF handled]
        by (intro disjI2 exI[of _ st4] exI[of _ remaining_lines]) (simp add: es_with_input_def)
    qed
  qed
qed


section \<open>3. @{const netty_read_headers} and one call of @{const netty_decode} on a prefix of the head\<close>

text \<open>
  The first call of the parser of @{const netty_read_headers} (@{verbatim \<open>headerParser.parse(buffer, defaultStrictCRLFCheck)\<close>}) returns the first line of the block, or waits. For a state that
  satisfies the invariant, whatever the cutting, the result is the end of the block (with the tail in the buffer) or a wait that preserves the invariant; it is never a failure.
\<close>

lemma es_ok_read_headers_on_prefix:
  assumes \<open>es_ok_header_inv variant config st future ls tail\<close>
  shows \<open>(\<exists>st1 next_state. netty_read_headers variant config st = (st1, Netty_headers_next next_state) \<and> netty_ds_buffer st1 @ future = tail \<and> es_message_ok st1) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers variant config st = (st1, Netty_headers_incomplete) \<and>
      netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_ok_header_inv variant config st1 future remaining_lines tail)\<close>
proof -
  from assms have lines_ok: \<open>\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    and buffer: \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close>
    and handles: \<open>es_handles_ok variant config st ls\<close> and budget: \<open>es_header_budget_ok st ls\<close> and msg: \<open>es_message_ok st\<close>
    by (simp_all add: es_ok_header_inv_def)
  show ?thesis
  proof (cases ls)
    case Nil
    have buffer_nil: \<open>netty_ds_buffer st @ future = [] @ 13 # 10 # tail\<close> using buffer Nil by (simp add: es_encode_header_lines_def)
    have budget_nil: \<open>netty_hp_size (netty_ds_header_parser st) + length ([] :: int list) + (if netty_hp_cr_at_limit_waits (netty_ds_header_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_header_parser st)\<close>
      using budget Nil by (simp add: es_header_budget_ok_def)
    from es_prefix_of_line[of \<open>[]\<close> \<open>netty_ds_buffer st\<close> future tail] buffer_nil
    have cases: \<open>10 \<notin> set (netty_ds_buffer st) \<or> (\<exists>prefix_rest. netty_ds_buffer st = 13 # 10 # prefix_rest \<and> prefix_rest @ future = tail)\<close> by simp
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st)\<close>)
      case False
      note step = es_header_parser_step_waits_on_prefix[OF buffer_nil False budget_nil, of config]
      show ?thesis
        using step assms False by (intro disjI2 exI[of _ st] exI[of _ \<open>[]\<close>]) (simp add: netty_read_headers_def Nil)
    next
      case True
      with cases obtain prefix_rest where st_buffer: \<open>netty_ds_buffer st = [] @ 13 # 10 # prefix_rest\<close> and future: \<open>prefix_rest @ future = tail\<close> by auto
      have fits: \<open>length ([] :: int list) \<le> netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)\<close> by simp
      have empty_no_lf: \<open>10 \<notin> set ([] :: int list)\<close> by simp
      note step = es_header_parser_step_returns_line_with_input[of \<open>[]\<close> st prefix_rest config, OF empty_no_lf st_buffer fits]
      let ?P = \<open>(netty_ds_header_parser st)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st) + length ([] :: int list) \<rparr>\<close>
      have ok2: \<open>es_handles_ok variant config (es_with_input prefix_rest ?P st) []\<close> using handles Nil by (subst es_handles_ok_ignores_input) simp
      then obtain st3 where finish: \<open>netty_read_headers_finish variant config (es_with_input prefix_rest ?P st) = Netty_st_ok st3\<close> by auto
      have buf3: \<open>netty_ds_buffer st3 = prefix_rest\<close> using es_finish_keeps_buffer[OF finish] by (simp add: es_with_input_def)
      have msg3: \<open>es_message_ok st3\<close>
      proof (rule es_message_ok_of_head[OF _ msg])
        show \<open>es_message_head st3 = es_message_head st\<close> using es_finish_keeps_message_head[OF finish] by simp
      qed
      have fuel: \<open>length (netty_ds_buffer (es_with_input prefix_rest ?P st)) + 1 = Suc (length prefix_rest)\<close> by (simp add: es_with_input_def)
      show ?thesis
        using step finish buf3 msg3 future fuel by (intro disjI1) (simp add: netty_read_headers_def)
    qed
  next
    case (Cons first_line later_lines)
    have first_ok: \<open>first_line \<noteq> []\<close> \<open>10 \<notin> set first_line\<close> \<open>\<forall>header_line \<in> set later_lines. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
      using lines_ok Cons by auto
    have buffer_line: \<open>netty_ds_buffer st @ future = first_line @ 13 # 10 # (es_encode_header_lines later_lines @ 13 # 10 # tail)\<close>
      using buffer Cons by (simp add: es_encode_header_lines_def)
    have budget_line: \<open>netty_hp_size (netty_ds_header_parser st) + length first_line + (if netty_hp_cr_at_limit_waits (netty_ds_header_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_header_parser st)\<close>
      using budget Cons by (simp add: es_header_budget_ok_def es_encode_header_lines_def)
    from es_prefix_of_line[OF first_ok(2) buffer_line]
    have cases: \<open>10 \<notin> set (netty_ds_buffer st) \<or> (\<exists>prefix_rest. netty_ds_buffer st = first_line @ 13 # 10 # prefix_rest \<and>
      prefix_rest @ future = es_encode_header_lines later_lines @ 13 # 10 # tail)\<close> .
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st)\<close>)
      case False
      note step = es_header_parser_step_waits_on_prefix[OF buffer_line False budget_line, of config]
      show ?thesis
        using step assms Cons False by (intro disjI2 exI[of _ st] exI[of _ ls]) (simp add: netty_read_headers_def)
    next
      case True
      with cases obtain prefix_rest where st_buffer: \<open>netty_ds_buffer st = first_line @ 13 # 10 # prefix_rest\<close>
        and future: \<open>prefix_rest @ future = es_encode_header_lines later_lines @ 13 # 10 # tail\<close> by auto
      have fits: \<open>length first_line \<le> netty_hp_max_length (netty_ds_header_parser st) - netty_hp_size (netty_ds_header_parser st)\<close> using budget_line by simp
      note step = es_header_parser_step_returns_line_with_input[of first_line st prefix_rest config, OF first_ok(2) st_buffer fits]
      let ?st1 = \<open>es_with_input prefix_rest ((netty_ds_header_parser st)\<lparr> netty_hp_size := netty_hp_size (netty_ds_header_parser st) + length first_line \<rparr>) st\<close>
      have ok1: \<open>es_handles_ok variant config ?st1 (first_line # later_lines)\<close> using handles Cons by (subst es_handles_ok_ignores_input) simp
      have budget1: \<open>es_header_budget_ok ?st1 later_lines\<close> using budget Cons by (simp add: es_header_budget_ok_def es_with_input_def es_encode_header_lines_def)
      have lines1: \<open>\<forall>header_line \<in> set (first_line # later_lines). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close> using first_ok by simp
      have buffer1: \<open>netty_ds_buffer ?st1 @ future = es_encode_header_lines later_lines @ 13 # 10 # tail\<close> using future by (simp add: es_with_input_def)
      have fuel1: \<open>length (netty_ds_buffer ?st1) + 1 \<le> length (netty_ds_buffer ?st1) + 1\<close> by simp
      have msg1: \<open>es_message_ok ?st1\<close> using msg by (simp add: es_message_ok_def)
      have shrink: \<open>length (netty_ds_buffer ?st1) \<le> length (netty_ds_buffer st)\<close> using st_buffer by (simp add: es_with_input_def)
      from es_ok_header_loop_on_prefix[OF lines1 buffer1 fuel1 ok1 budget1 msg1]
      show ?thesis
        using step shrink by (elim disjE exE conjE) (auto simp: netty_read_headers_def es_with_input_def)
    qed
  qed
qed

text \<open>
  \<^bold>\<open>One call of @{const netty_decode} in the header phase.\<close> The decoder is in @{const Netty_read_header}. It either hands over the request (the first object that it emits is a request with the
  decoder result @{const Netty_decoder_success}) or waits for more bytes with the invariant preserved. The only configuration premise is that chunked requests are supported (@{const netty_config_chunked_supported}),
  without which the Java throws "Chunked messages not supported" for a chunked request.
\<close>

definition es_emits_ok_request :: \<open>netty_decoder_state \<times> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>es_emits_ok_request result =
    (\<exists>request rest. snd result = Netty_http_request_object request # rest \<and> netty_req_result request = Netty_decoder_success)\<close>

lemma es_add_current_message_emits_ok_request:
  assumes \<open>es_message_ok st\<close>
  shows \<open>\<exists>st1 request. netty_add_current_message st = (st1, [Netty_http_request_object request]) \<and> netty_req_result request = Netty_decoder_success \<and>
    netty_ds_buffer st1 = netty_ds_buffer st\<close>
  using assms by (cases \<open>netty_ds_message st\<close>) (auto simp: netty_add_current_message_def es_message_ok_def es_message_head_def)

lemma es_message_ok_of_state_update: \<open>es_message_ok (st\<lparr> netty_ds_state := s \<rparr>) = es_message_ok st\<close>
  by (simp add: es_message_ok_def)

lemma es_decode_read_header_emits_ok_request:
  assumes \<open>netty_read_headers variant config st = (st1, Netty_headers_next next_state)\<close> \<open>es_message_ok st1\<close> \<open>netty_config_chunked_supported config\<close>
  shows \<open>es_emits_ok_request (netty_decode_read_header variant config st)\<close>
proof -
  let ?st2 = \<open>st1\<lparr> netty_ds_state := next_state \<rparr>\<close>
  from es_add_current_message_emits_ok_request[of ?st2] assms(2)
  obtain st3 request where added: \<open>netty_add_current_message ?st2 = (st3, [Netty_http_request_object request])\<close> and ok: \<open>netty_req_result request = Netty_decoder_success\<close>
    by (simp add: es_message_ok_def) blast
  show ?thesis
    using assms(1,3) added ok
    by (auto simp: netty_decode_read_header_def es_emits_ok_request_def Let_def split: if_splits prod.splits)
qed

lemma es_decode_in_header_phase:
  assumes \<open>netty_ds_state st = Netty_read_header\<close> \<open>es_ok_header_inv variant config st future ls tail\<close> \<open>netty_config_chunked_supported config\<close>
  shows \<open>es_emits_ok_request (netty_decode variant config st) \<or>
    (\<exists>st1 remaining_lines. netty_decode variant config st = (st1, []) \<and> netty_ds_state st1 = Netty_read_header \<and> es_ok_header_inv variant config st1 future remaining_lines tail \<and>
      10 \<notin> set (netty_ds_buffer st1) \<and> length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
  using es_ok_read_headers_on_prefix[OF assms(2)]
proof (elim disjE exE conjE)
  fix st1 next_state
  assume \<open>netty_read_headers variant config st = (st1, Netty_headers_next next_state)\<close> \<open>es_message_ok st1\<close>
  then show ?thesis using assms(1,3) es_decode_read_header_emits_ok_request by (intro disjI1) (simp add: netty_decode_def)
next
  fix st1 remaining_lines
  assume \<open>netty_read_headers variant config st = (st1, Netty_headers_incomplete)\<close> \<open>netty_ds_state st1 = netty_ds_state st\<close>
    \<open>10 \<notin> set (netty_ds_buffer st1)\<close> \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close> \<open>es_ok_header_inv variant config st1 future remaining_lines tail\<close>
  then show ?thesis using assms(1) by (intro disjI2 exI[of _ st1] exI[of _ remaining_lines]) (simp add: netty_decode_def netty_decode_read_header_def)
qed

end
