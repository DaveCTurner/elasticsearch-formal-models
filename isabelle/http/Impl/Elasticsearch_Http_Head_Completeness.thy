theory Elasticsearch_Http_Head_Completeness
  imports Elasticsearch_Http_Head_Acceptance Elasticsearch_Http_Head_Doom
begin

text \<open>
  \<^bold>\<open>Overview.\<close> The head half of claim C2 on the decoder: a request head that the decoder accepts is accepted for \<^emph>\<open>every\<close> segmentation of the client's bytes, and nothing is emitted before the request.
  The proof follows the structure of @{text Elasticsearch_Http_Head_Doom} (where the head is doomed) with an "ok" invariant in place of the doom invariant:

  \<^enum> Sections 1\<endash>3: the header phase. The line handler keeps the message; @{text es_ok_header_inv} (the lines still to come are handled, within the header budget); one call of @{const netty_read_headers} on a prefix of
    the stream waits or hands over the request.
  \<^enum> Section 4: the handlers do not depend on the line parser (so that the invariant survives the reset of the line parser by the request-line stage).
  \<^enum> Sections 5\<endash>6: the request-line stage on a prefix (@{text es_request_line_parser_on_prefix}, @{text es_ok_read_initial_on_prefix}): it waits, or falls through to the header phase with the invariant.
  \<^enum> Section 7: the head phase over @{const netty_decode}, the loop of @{const netty_call_decode_loop} and the reads of @{const netty_channel_read_all}.
  \<^enum> Section 8: @{text es_head_accepted_for_all_segmentations}, the head theorem.

  \<^bold>\<open>What is assumed rather than derived.\<close> The single premise @{text es_ok_stage_block} says that the header lines are handled without failure and that the end of the block succeeds
  (Host, Content-Length, Transfer-Encoding) for the message created from the request line, and that the block fits the AF-18 header budget. Deriving it from the field-line syntax of
  RFC 9112 is not done: the agreement theorems of @{text Elasticsearch_Http_Head_Characterisation} give the direction needed for C1 (spec-violation implies rejection), not this converse.
\<close>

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

text \<open>
  \<^bold>\<open>What the emission leaves behind.\<close> @{text es_emits_head} strengthens @{const es_emits_ok_request} with the decoder's post-state. The request is emitted by
  @{const netty_decode_read_header} for a decoder state @{text st_pre} whose @{const netty_read_headers} ends the block (@{text st1}, @{text ns} the next state) with the tail of the head in
  the buffer. When the head has no tail (@{text "tail = []"}) nothing but the request is left to decode, and the result is exactly that of @{const netty_decode_read_header} with an empty buffer. The Content-Length
  and next-state facts about @{text st1} are then what decides the framing of the body (see @{text Elasticsearch_Http_Body_Acceptance}).
\<close>

definition es_emits_head ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> netty_decoder_state \<times> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>es_emits_head variant config future tail result =
    (\<exists>request rest st_pre st1 ns. snd result = Netty_http_request_object request # rest \<and> netty_req_result request = Netty_decoder_success \<and>
      netty_read_headers variant config st_pre = (st1, Netty_headers_next ns) \<and> es_message_ok st1 \<and> netty_ds_buffer st1 @ future = tail \<and>
      (tail = [] \<longrightarrow> result = netty_decode_read_header variant config st_pre \<and> netty_ds_buffer (fst result) = []))\<close>

lemma es_decode_read_header_keeps_buffer:
  assumes \<open>netty_read_headers variant config st = (st1, Netty_headers_next ns)\<close> \<open>netty_config_chunked_supported config\<close>
    \<open>netty_decode_read_header variant config st = (st3, out)\<close>
  shows \<open>netty_ds_buffer st3 = netty_ds_buffer st1\<close>
  using assms
  by (auto simp: netty_decode_read_header_def Let_def netty_add_current_message_def netty_reset_now_def netty_clear_content_length_def
      split: prod.splits if_splits option.splits)

lemma es_decode_read_header_emits_head:
  assumes \<open>netty_read_headers variant config st = (st1, Netty_headers_next ns)\<close> \<open>es_message_ok st1\<close> \<open>netty_config_chunked_supported config\<close>
    \<open>netty_ds_buffer st1 @ future = tail\<close>
  shows \<open>es_emits_head variant config future tail (netty_decode_read_header variant config st)\<close>
proof -
  from es_decode_read_header_emits_ok_request[OF assms(1-3)]
  obtain request rest where
    out: \<open>snd (netty_decode_read_header variant config st) = Netty_http_request_object request # rest\<close> and ok: \<open>netty_req_result request = Netty_decoder_success\<close>
    by (auto simp: es_emits_ok_request_def)
  obtain st3 out3 where res: \<open>netty_decode_read_header variant config st = (st3, out3)\<close> by (cases \<open>netty_decode_read_header variant config st\<close>) blast
  have buffer: \<open>netty_ds_buffer st3 = netty_ds_buffer st1\<close> using es_decode_read_header_keeps_buffer[OF assms(1,3) res] .
  have empty: \<open>netty_ds_buffer st1 = [] \<close> if \<open>tail = []\<close> using assms(4) that by simp
  show ?thesis
    unfolding es_emits_head_def using out ok assms(1,2,4) res buffer empty by (intro exI[of _ request] exI[of _ rest] exI[of _ st] exI[of _ st1] exI[of _ ns]) simp
qed

lemma es_decode_in_header_phase:
  assumes \<open>netty_ds_state st = Netty_read_header\<close> \<open>es_ok_header_inv variant config st future ls tail\<close> \<open>netty_config_chunked_supported config\<close>
  shows \<open>es_emits_head variant config future tail (netty_decode variant config st) \<or>
    (\<exists>st1 remaining_lines. netty_decode variant config st = (st1, []) \<and> netty_ds_state st1 = Netty_read_header \<and> es_ok_header_inv variant config st1 future remaining_lines tail \<and>
      10 \<notin> set (netty_ds_buffer st1) \<and> length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
  using es_ok_read_headers_on_prefix[OF assms(2)]
proof (elim disjE exE conjE)
  fix st1 next_state
  assume \<open>netty_read_headers variant config st = (st1, Netty_headers_next next_state)\<close> \<open>netty_ds_buffer st1 @ future = tail\<close> \<open>es_message_ok st1\<close>
  then show ?thesis using assms(1,3) es_decode_read_header_emits_head by (intro disjI1) (simp add: netty_decode_def)
next
  fix st1 remaining_lines
  assume \<open>netty_read_headers variant config st = (st1, Netty_headers_incomplete)\<close> \<open>netty_ds_state st1 = netty_ds_state st\<close>
    \<open>10 \<notin> set (netty_ds_buffer st1)\<close> \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close> \<open>es_ok_header_inv variant config st1 future remaining_lines tail\<close>
  then show ?thesis using assms(1) by (intro disjI2 exI[of _ st1] exI[of _ remaining_lines]) (simp add: netty_decode_def netty_decode_read_header_def)
qed

section \<open>4. The line handlers do not depend on the line parser\<close>

text \<open>
  The request-line stage changes the line parser (its size is reset), the buffer and the state, and nothing that the line handler of @{verbatim \<open>readHeaders\<close>} reads. The next lemmas are the
  counterpart of @{text es_handles_ok_ignores_input} (which covers the buffer and the header parser) for the line parser; they say that @{const es_handles_ok} is the same for two states
  that differ only in the line parser.
\<close>

definition es_with_line_parser :: \<open>netty_header_parser \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state\<close> where
  \<open>es_with_line_parser lp st = st\<lparr> netty_ds_line_parser := lp \<rparr>\<close>

lemma es_add_pending_header_ignores_line_parser:
  \<open>netty_add_pending_header (es_with_line_parser lp st) = es_map_st_result (es_with_line_parser lp) (netty_add_pending_header st)\<close>
  by (cases \<open>netty_ds_name st\<close>)
    (auto simp: netty_add_pending_header_def es_map_st_result_def es_with_line_parser_def netty_ds_set_headers_def netty_ds_headers_def split: netty_result.splits)

lemma es_host_check_ignores_line_parser:
  \<open>netty_check_host_header_assumed_fix_af_04 variant (es_with_line_parser lp st) = es_map_st_result (es_with_line_parser lp) (netty_check_host_header_assumed_fix_af_04 variant st)\<close>
  by (auto simp: netty_check_host_header_assumed_fix_af_04_def es_map_st_result_def es_with_line_parser_def Let_def split: option.splits)

lemma es_content_length_step_ignores_line_parser:
  \<open>netty_read_headers_content_length variant config (es_with_line_parser lp st) = es_map_st_result (es_with_line_parser lp) (netty_read_headers_content_length variant config st)\<close>
  by (auto simp: netty_read_headers_content_length_def es_map_st_result_def es_with_line_parser_def netty_ds_set_headers_def netty_ds_headers_def Let_def
      split: option.splits netty_result.splits)

lemma es_chunked_with_content_length_ignores_line_parser:
  \<open>netty_handle_transfer_encoding_chunked_with_content_length config (es_with_line_parser lp st) =
    es_map_st_result (es_with_line_parser lp) (netty_handle_transfer_encoding_chunked_with_content_length config st)\<close>
  by (auto simp: netty_handle_transfer_encoding_chunked_with_content_length_def es_map_st_result_def es_with_line_parser_def netty_ds_set_headers_def netty_ds_headers_def
      netty_clear_content_length_def Let_def split: option.splits)

lemma es_transfer_encoding_step_ignores_line_parser:
  \<open>netty_read_headers_transfer_encoding variant config (es_with_line_parser lp st) = es_map_st_result (es_with_line_parser lp) (netty_read_headers_transfer_encoding variant config st)\<close>
proof -
  have *: \<open>netty_ds_headers (es_with_line_parser lp st) = netty_ds_headers st\<close> \<open>netty_ds_message (es_with_line_parser lp st) = netty_ds_message st\<close>
    \<open>netty_ds_content_length (es_with_line_parser lp st) = netty_ds_content_length st\<close> by (simp_all add: es_with_line_parser_def netty_ds_headers_def)
  have upd: \<open>es_with_line_parser lp (st\<lparr> netty_ds_chunked := c \<rparr>) = (es_with_line_parser lp st)\<lparr> netty_ds_chunked := c \<rparr>\<close>
    \<open>es_with_line_parser lp (st\<lparr> netty_ds_state := d \<rparr>) = (es_with_line_parser lp st)\<lparr> netty_ds_state := d \<rparr>\<close> for c d
    by (simp_all add: es_with_line_parser_def)
  show ?thesis
    unfolding netty_read_headers_transfer_encoding_def Let_def *
    by (auto simp: es_map_st_result_def netty_st_bind_def upd[symmetric] es_chunked_with_content_length_ignores_line_parser
        split: if_splits netty_result.splits netty_st_result.splits)
       (simp_all add: es_with_line_parser_def)
qed

lemma es_bind_ignores_line_parser:
  assumes \<open>\<And>s. f (es_with_line_parser lp s) = es_map_st_result (es_with_line_parser lp) (f s)\<close>
  shows \<open>netty_st_bind (es_map_st_result (es_with_line_parser lp) r) f = es_map_st_result (es_with_line_parser lp) (netty_st_bind r f)\<close>
  by (cases r) (simp_all add: es_map_st_result_def netty_st_bind_def assms)

lemma es_finish_ignores_line_parser:
  \<open>netty_read_headers_finish variant config (es_with_line_parser lp st) = es_map_st_result (es_with_line_parser lp) (netty_read_headers_finish variant config st)\<close>
proof -
  have clear: \<open>(es_with_line_parser lp s)\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr> = es_with_line_parser lp (s\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>)\<close> for s
    by (simp add: es_with_line_parser_def)
  show ?thesis
    unfolding netty_read_headers_finish_def es_add_pending_header_ignores_line_parser
    apply (rule es_bind_ignores_line_parser)
    apply (simp only: clear)
    apply (subst es_host_check_ignores_line_parser)
    apply (rule es_bind_ignores_line_parser)
    apply (subst es_content_length_step_ignores_line_parser)
    apply (rule es_bind_ignores_line_parser)
    apply (rule es_transfer_encoding_step_ignores_line_parser)
    done
qed

lemma es_handle_line_ignores_line_parser:
  \<open>netty_read_headers_handle_line (es_with_line_parser lp st) line = es_map_st_result (es_with_line_parser lp) (netty_read_headers_handle_line st line)\<close>
proof -
  have name: \<open>netty_ds_name (es_with_line_parser lp st) = netty_ds_name st\<close> \<open>netty_ds_value (es_with_line_parser lp st) = netty_ds_value st\<close>
    by (simp_all add: es_with_line_parser_def)
  have upd: \<open>(es_with_line_parser lp s)\<lparr> netty_ds_name := n, netty_ds_value := v \<rparr> = es_with_line_parser lp (s\<lparr> netty_ds_name := n, netty_ds_value := v \<rparr>)\<close>
    \<open>(es_with_line_parser lp s)\<lparr> netty_ds_value := v \<rparr> = es_with_line_parser lp (s\<lparr> netty_ds_value := v \<rparr>)\<close> for s n v
    by (simp_all add: es_with_line_parser_def)
  show ?thesis
    unfolding netty_read_headers_handle_line_def name es_add_pending_header_ignores_line_parser
    apply (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
     apply (simp add: es_map_st_result_def upd)
    apply (simp only: if_False)
    apply (rule es_bind_ignores_line_parser)
    apply (simp add: es_map_st_result_def es_with_line_parser_def split: netty_result.splits prod.splits)
    done
qed

lemma es_handle_line_checked_ignores_line_parser:
  \<open>netty_read_headers_handle_line_checked variant (es_with_line_parser lp st) line = es_map_st_result (es_with_line_parser lp) (netty_read_headers_handle_line_checked variant st line)\<close>
proof -
  have nm: \<open>netty_ds_name (es_with_line_parser lp st) = netty_ds_name st\<close> by (simp add: es_with_line_parser_def)
  show ?thesis
  proof (cases \<open>netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
    case True
    then show ?thesis by (simp add: netty_read_headers_handle_line_checked_def es_map_st_result_def nm)
  next
    case False
    have False': \<open>\<not> (netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name (es_with_line_parser lp st) \<noteq> None) (hd line))\<close>
      using False nm by simp
    show ?thesis
      unfolding netty_read_headers_handle_line_checked_def if_not_P[OF False] if_not_P[OF False']
      by (rule es_handle_line_ignores_line_parser)
  qed
qed

lemma es_handles_ok_ignores_line_parser:
  \<open>es_handles_ok variant config (es_with_line_parser lp st) lines = es_handles_ok variant config st lines\<close>
proof (induction lines arbitrary: st)
  case Nil
  show ?case by (cases \<open>netty_read_headers_finish variant config st\<close>) (simp_all add: es_finish_ignores_line_parser es_map_st_result_def)
next
  case (Cons line lines)
  show ?case
  proof (cases \<open>netty_read_headers_handle_line_checked variant st line\<close>)
    case (Netty_st_ok st1)
    then show ?thesis using Cons.IH[of st1] by (simp add: es_handle_line_checked_ignores_line_parser es_map_st_result_def)
  next
    case (Netty_st_fails st1 e)
    then show ?thesis by (simp add: es_handle_line_checked_ignores_line_parser es_map_st_result_def)
  qed
qed

section \<open>5. The request-line stage on a prefix of a request line that the stage accepts\<close>

text \<open>
  \<^bold>\<open>The line parser does not throw.\<close> Request line parsing (@{const netty_line_parser_parse}) can fail for three reasons: the first byte is a control character (the strict check of
  @{verbatim \<open>skipLineChars\<close>}, HttpObjectDecoder.java:1403-1407), a LF is found and the line is longer than @{verbatim \<open>maxLength\<close>} (HttpObjectDecoder.java:1352-1357), or no LF has arrived and more
  than @{verbatim \<open>maxLength\<close>} bytes are waiting (1332-1338, with the AF-18 exception for a trailing CR). A request line that starts with a token character and fits does none of the three, whatever the
  cutting. The decoder state in the buffer is a prefix of @{text \<open>line CR LF rest\<close>}: either it has no LF (the parser waits) or it holds the whole line (the parser returns it).
\<close>

lemma es_line_parser_parse_passes_first_byte:
  assumes \<open>buffer \<noteq> []\<close> \<open>hd buffer \<noteq> 13\<close> \<open>hd buffer \<noteq> 10\<close> \<open>\<not> netty_character_is_iso_control (hd buffer mod 256)\<close> \<open>0 < netty_hp_max_length parser\<close>
  shows \<open>netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception)) =
      netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) buffer (Some strict_exception) \<and>
    \<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception))\<close>
proof -
  obtain first_byte later where buffer: \<open>buffer = first_byte # later\<close> using assms(1) by (cases buffer) auto
  show ?thesis
  proof (cases skipping)
    case False
    with buffer show ?thesis by (simp add: netty_line_parser_parse_def Let_def)
  next
    case True
    have first: \<open>netty_for_each_byte netty_find_non_crlf (first_byte # later) (min (netty_hp_max_length parser) (length (first_byte # later))) = Some 0\<close>
      using assms buffer by (intro es_for_each_byte_first_non_crlf) auto
    have not_control: \<open>\<not> netty_character_is_iso_control (first_byte mod 256)\<close> using assms(4) buffer by simp
    with first buffer True show ?thesis by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
  qed
qed

lemma es_header_parser_parse_keeps_limits:
  \<open>netty_hp_max_length (netty_pr_parser (netty_header_parser_parse new_exception parser buffer strict_crlf_check)) = netty_hp_max_length parser \<and>
   netty_hp_cr_at_limit_waits (netty_pr_parser (netty_header_parser_parse new_exception parser buffer strict_crlf_check)) = netty_hp_cr_at_limit_waits parser\<close>
  by (auto simp: netty_header_parser_parse_def Let_def split: option.splits netty_result.splits if_splits)

lemma es_header_parser_parse_waits:
  assumes \<open>10 \<notin> set buffer\<close>
    \<open>length buffer \<le> netty_hp_max_length parser - netty_hp_size parser \<or>
      (netty_hp_cr_at_limit_waits parser \<and> length buffer = netty_hp_max_length parser - netty_hp_size parser + 1 \<and> last buffer = 13)\<close>
  shows \<open>netty_pr_outcome (netty_header_parser_parse new_exception parser buffer strict_crlf_check) = Netty_parse_incomplete \<and>
    netty_pr_remaining (netty_header_parser_parse new_exception parser buffer strict_crlf_check) = buffer \<and>
    netty_pr_parser (netty_header_parser_parse new_exception parser buffer strict_crlf_check) = parser\<close>
proof -
  have none: \<open>netty_buffer_index_of buffer 0 to_index 10 = None\<close> for to_index
    using assms(1) by (auto simp: netty_buffer_index_of_def netty_first_index_def dest: in_set_takeD)
  from assms(2) show ?thesis
  proof
    assume \<open>length buffer \<le> netty_hp_max_length parser - netty_hp_size parser\<close>
    then show ?thesis using none by (simp add: netty_header_parser_parse_def Let_def)
  next
    assume at_limit: \<open>netty_hp_cr_at_limit_waits parser \<and> length buffer = netty_hp_max_length parser - netty_hp_size parser + 1 \<and> last buffer = 13\<close>
    then have ne: \<open>buffer \<noteq> []\<close> by (cases buffer) auto
    have \<open>buffer ! (netty_hp_max_length parser - netty_hp_size parser) = 13\<close> using last_conv_nth[OF ne] at_limit by simp
    then show ?thesis using none at_limit by (simp add: netty_header_parser_parse_def Let_def)
  qed
qed

lemma es_request_line_parser_on_prefix:
  assumes \<open>buffer @ future = line @ 13 # 10 # rest\<close> \<open>buffer \<noteq> []\<close> \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close>
    \<open>\<not> netty_character_is_iso_control (hd line mod 256)\<close> \<open>length line + (if netty_hp_cr_at_limit_waits parser then 0 else 1) \<le> netty_hp_max_length parser\<close>
    \<open>P = netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))\<close>
  shows \<open>(netty_pr_outcome P = Netty_parse_incomplete \<and> netty_pr_remaining P = buffer \<and> 10 \<notin> set buffer) \<or>
    (\<exists>buffer_rest. buffer = line @ 13 # 10 # buffer_rest \<and> buffer_rest @ future = rest \<and> netty_pr_outcome P = Netty_parse_line line \<and> netty_pr_remaining P = buffer_rest)\<close>
    \<open>netty_hp_max_length (netty_pr_parser P) = netty_hp_max_length parser\<close> \<open>netty_hp_cr_at_limit_waits (netty_pr_parser P) = netty_hp_cr_at_limit_waits parser\<close>
    \<open>\<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception))\<close>
proof -
  have first: \<open>hd buffer = hd line\<close> using assms(1,2,3) by (cases buffer; cases line) auto
  have max_pos: \<open>0 < netty_hp_max_length parser\<close> using assms(3,8) by (cases line) auto
  note pass = es_line_parser_parse_passes_first_byte[where parser = parser and skipping = skipping and strict_exception = strict_exception and buffer = buffer, OF assms(2) _ _ _ max_pos]
  have pass': \<open>P = netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) buffer (Some strict_exception)\<close>
    and not_skipping: \<open>\<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception))\<close>
    using pass first assms(4,5,7,9) by simp_all
  show \<open>\<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception))\<close> by (rule not_skipping)
  show \<open>netty_hp_max_length (netty_pr_parser P) = netty_hp_max_length parser\<close> \<open>netty_hp_cr_at_limit_waits (netty_pr_parser P) = netty_hp_cr_at_limit_waits parser\<close>
    using es_header_parser_parse_keeps_limits[of netty_line_parser_new_exception \<open>netty_header_parser_reset parser\<close> buffer \<open>Some strict_exception\<close>]
    by (simp_all add: pass' netty_header_parser_reset_def)
  let ?reset = \<open>netty_header_parser_reset parser\<close>
  have reset: \<open>netty_hp_size ?reset = 0\<close> \<open>netty_hp_max_length ?reset = netty_hp_max_length parser\<close> \<open>netty_hp_cr_at_limit_waits ?reset = netty_hp_cr_at_limit_waits parser\<close>
    by (simp_all add: netty_header_parser_reset_def)
  from es_prefix_of_line[OF assms(6,1)]
  show \<open>(netty_pr_outcome P = Netty_parse_incomplete \<and> netty_pr_remaining P = buffer \<and> 10 \<notin> set buffer) \<or>
    (\<exists>buffer_rest. buffer = line @ 13 # 10 # buffer_rest \<and> buffer_rest @ future = rest \<and> netty_pr_outcome P = Netty_parse_line line \<and> netty_pr_remaining P = buffer_rest)\<close>
  proof (elim disjE)
    assume no_lf: \<open>10 \<notin> set buffer\<close>
    have len: \<open>length buffer \<le> length line + 1\<close> by (rule es_lf_free_prefix_length[OF assms(1) no_lf])
    have cond: \<open>length buffer \<le> netty_hp_max_length ?reset - netty_hp_size ?reset \<or>
      (netty_hp_cr_at_limit_waits ?reset \<and> length buffer = netty_hp_max_length ?reset - netty_hp_size ?reset + 1 \<and> last buffer = 13)\<close>
    proof (cases \<open>length buffer \<le> netty_hp_max_length parser\<close>)
      case True
      then show ?thesis using reset by simp
    next
      case False
      with len assms(8) have flag: \<open>netty_hp_cr_at_limit_waits parser\<close> by (cases \<open>netty_hp_cr_at_limit_waits parser\<close>) auto
      with False len assms(8) have lens: \<open>length buffer = length line + 1\<close> \<open>length line = netty_hp_max_length parser\<close> by auto
      have \<open>buffer = take (length line + 1) (buffer @ future)\<close> using lens(1) by simp
      also have \<open>\<dots> = line @ [13]\<close> using assms(1) by simp
      finally have \<open>buffer = line @ [13]\<close> .
      then show ?thesis using reset flag lens by simp
    qed
    from es_header_parser_parse_waits[OF no_lf cond, of netty_line_parser_new_exception \<open>Some strict_exception\<close>]
    show ?thesis unfolding pass' using no_lf by (intro disjI1) simp
  next
    assume \<open>\<exists>prefix_rest. buffer = line @ 13 # 10 # prefix_rest \<and> prefix_rest @ future = rest\<close>
    then obtain buffer_rest where buffer: \<open>buffer = line @ 13 # 10 # buffer_rest\<close> and rest: \<open>buffer_rest @ future = rest\<close> by blast
    have fits: \<open>length line \<le> netty_hp_max_length ?reset - netty_hp_size ?reset\<close> using assms(8) reset by simp
    from es_header_parser_parse_crlf_line_exact[OF assms(6) fits, of netty_line_parser_new_exception buffer_rest \<open>Some strict_exception\<close>]
      es_header_parser_parse_crlf_line[OF assms(6), of netty_line_parser_new_exception ?reset buffer_rest \<open>Some strict_exception\<close>]
    show ?thesis unfolding pass' buffer using rest by (intro disjI2 exI[of _ buffer_rest]) auto
  qed
qed

section \<open>6. The request-line stage in the head phase\<close>

text \<open>
  \<^bold>\<open>The phase.\<close> @{text es_ok_initial_phase}: the decoder is reading the request line (state @{const Netty_skip_initial_line_chars} or @{const Netty_read_initial}, no message), the stream that has
  not been consumed is the request line, CRLF, the header block and its empty line, and the tail; the request line is acceptable to the stage (@{text es_ok_request_line}) and the block
  is acceptable to the line handler for the message that the stage creates from that line (@{text es_ok_stage_block}). It is the "good head" counterpart of the doomed-head initial phase of @{text Elasticsearch_Http_Head_Doom}.

  \<^bold>\<open>The request line.\<close> @{text es_ok_request_line} is the conjunction of what keeps the line parser from throwing (a first byte that is neither CR, LF nor a control character, no LF in the line, the
  line fits in @{const netty_hp_max_length} of the line parser, with the AF-18 slack for a CR at the limit) and what makes the stage accept the line (not @{const es_hd_bad_request_line}:
  the shape of AF-21, @{const netty_split_initial_line} and @{const netty_request_decoder_create_message} succeed).
\<close>

definition es_ok_request_line :: \<open>netty_decoder_variant \<Rightarrow> netty_header_parser \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_ok_request_line variant lp line =
    (line \<noteq> [] \<and> hd line \<noteq> 13 \<and> hd line \<noteq> 10 \<and> 10 \<notin> set line \<and> \<not> netty_character_is_iso_control (hd line mod 256) \<and>
     length line + (if netty_hp_cr_at_limit_waits lp then 0 else 1) \<le> netty_hp_max_length lp \<and> \<not> es_hd_bad_request_line variant line)\<close>

definition es_head_template :: \<open>netty_decoder_state \<Rightarrow> netty_request_line \<Rightarrow> netty_decoder_state\<close> where
  \<open>es_head_template st parsed_line = st\<lparr> netty_ds_message := Some (netty_new_request parsed_line), netty_ds_state := Netty_read_header \<rparr>\<close>

definition es_ok_stage_block ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> bool\<close> where
  \<open>es_ok_stage_block variant config st line block =
    (\<forall>initial_line parsed_line.
       netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line \<longrightarrow>
       netty_request_decoder_create_message variant initial_line = Netty_returns parsed_line \<longrightarrow>
       es_handles_ok variant config (es_head_template st parsed_line) block \<and> es_header_budget_ok (es_head_template st parsed_line) block)\<close>

definition es_ok_initial_phase ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_ok_initial_phase variant config st future line block tail =
    ((netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial) \<and> netty_ds_message st = None \<and>
     netty_ds_buffer st @ future = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail) \<and>
     es_ok_request_line variant (netty_ds_line_parser st) line \<and>
     (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and> es_ok_stage_block variant config st line block)\<close>

lemma es_ok_stage_block_ignores_buffer_and_line_parser:
  fixes st :: netty_decoder_state
  shows \<open>es_ok_stage_block variant config (st\<lparr> netty_ds_buffer := b, netty_ds_line_parser := lp, netty_ds_state := s \<rparr>) line block = es_ok_stage_block variant config st line block\<close>
proof -
  have template: \<open>es_head_template (st\<lparr> netty_ds_buffer := b, netty_ds_line_parser := lp, netty_ds_state := s \<rparr>) parsed_line =
    es_with_input b (netty_ds_header_parser st) (es_with_line_parser lp (es_head_template st parsed_line))\<close> for parsed_line
    by (simp add: es_head_template_def es_with_input_def es_with_line_parser_def)
  have budget: \<open>es_header_budget_ok (es_with_input b (netty_ds_header_parser st) (es_with_line_parser lp (es_head_template st parsed_line))) block = es_header_budget_ok (es_head_template st parsed_line) block\<close>
    for parsed_line by (simp add: es_header_budget_ok_def es_with_input_def es_with_line_parser_def es_head_template_def)
  show ?thesis
    unfolding es_ok_stage_block_def template budget es_handles_ok_ignores_input es_handles_ok_ignores_line_parser ..
qed

lemma es_ok_initial_phase_after_wait:
  fixes st :: netty_decoder_state
  assumes \<open>es_ok_initial_phase variant config st future line block tail\<close> \<open>s = Netty_skip_initial_line_chars \<or> s = Netty_read_initial\<close>
    \<open>netty_hp_max_length lp = netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>netty_hp_cr_at_limit_waits lp = netty_hp_cr_at_limit_waits (netty_ds_line_parser st)\<close>
  shows \<open>es_ok_initial_phase variant config (st\<lparr> netty_ds_line_parser := lp, netty_ds_state := s \<rparr>) future line block tail\<close>
proof -
  have block: \<open>es_ok_stage_block variant config (st\<lparr> netty_ds_line_parser := lp, netty_ds_state := s \<rparr>) line block = es_ok_stage_block variant config st line block\<close>
    using es_ok_stage_block_ignores_buffer_and_line_parser[where st = st and b = \<open>netty_ds_buffer st\<close> and lp = lp and s = s and variant = variant and config = config and line = line and block = block]
    by simp
  show ?thesis
    using assms block by (simp add: es_ok_initial_phase_def es_ok_request_line_def)
qed

lemma es_ok_header_inv_of_template:
  assumes \<open>es_ok_stage_block variant config st line block\<close>
    \<open>netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line\<close> \<open>netty_request_decoder_create_message variant initial_line = Netty_returns parsed_line\<close>
    \<open>b @ future = es_encode_header_lines block @ 13 # 10 # tail\<close> \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
  shows \<open>es_ok_header_inv variant config ((es_head_template st parsed_line)\<lparr> netty_ds_buffer := b, netty_ds_line_parser := lp \<rparr>) future block tail\<close>
proof -
  from assms(1,2,3) have ok: \<open>es_handles_ok variant config (es_head_template st parsed_line) block\<close> \<open>es_header_budget_ok (es_head_template st parsed_line) block\<close>
    by (auto simp: es_ok_stage_block_def)
  have same: \<open>(es_head_template st parsed_line)\<lparr> netty_ds_buffer := b, netty_ds_line_parser := lp \<rparr> =
    es_with_input b (netty_ds_header_parser st) (es_with_line_parser lp (es_head_template st parsed_line))\<close>
    by (simp add: es_head_template_def es_with_input_def es_with_line_parser_def)
  have handles: \<open>es_handles_ok variant config ((es_head_template st parsed_line)\<lparr> netty_ds_buffer := b, netty_ds_line_parser := lp \<rparr>) block\<close>
    by (subst same, subst es_handles_ok_ignores_input, subst es_handles_ok_ignores_line_parser, rule ok(1))
  have budget: \<open>es_header_budget_ok ((es_head_template st parsed_line)\<lparr> netty_ds_buffer := b, netty_ds_line_parser := lp \<rparr>) block\<close>
    using ok(2) by (simp add: es_header_budget_ok_def es_head_template_def)
  have message: \<open>es_message_ok ((es_head_template st parsed_line)\<lparr> netty_ds_buffer := b, netty_ds_line_parser := lp \<rparr>)\<close>
    by (simp add: es_message_ok_def es_message_head_def es_head_template_def netty_new_request_def)
  show ?thesis
    using handles budget message assms(4,5) by (simp add: es_ok_header_inv_def)
qed

lemma es_ok_request_line_stage_succeeds:
  assumes \<open>es_ok_request_line variant lp line\<close>
  obtains initial_line parsed_line where \<open>netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line\<close>
    \<open>netty_request_decoder_create_message variant initial_line = Netty_returns parsed_line\<close>
    \<open>\<not> (netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line)\<close>
proof -
  have not_bad: \<open>\<not> es_hd_bad_request_line variant line\<close> using assms by (simp add: es_ok_request_line_def)
  then have shape: \<open>\<not> (netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line)\<close> by (simp add: es_hd_bad_request_line_def)
  show ?thesis
  proof (cases \<open>netty_split_initial_line netty_is_decoding_request line\<close>)
    case (Netty_throws exception)
    with not_bad show ?thesis by (simp add: es_hd_bad_request_line_def es_bad_request_line_def)
  next
    case (Netty_returns initial_line)
    show ?thesis
    proof (cases \<open>netty_request_decoder_create_message variant initial_line\<close>)
      case (Netty_throws exception)
      with not_bad Netty_returns show ?thesis by (simp add: es_hd_bad_request_line_def es_bad_request_line_def)
    next
      case (Netty_returns parsed_line)
      from that[OF \<open>netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line\<close> Netty_returns shape]
      show ?thesis .
    qed
  qed
qed

text \<open>
  \<^bold>\<open>One call of the stage.\<close> For a state in the phase the stage never fails: it waits (the buffer has no LF, the phase is kept), or it falls through to the header phase with the
  invariant of Section 2 for the block. In the second case the buffer is what follows the request line.
\<close>

lemma es_ok_read_initial_on_prefix:
  assumes \<open>es_ok_initial_phase variant config st future line block tail\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close>
  shows \<open>(\<exists>st1. netty_decode_read_initial variant config st = Netty_decode_done st1 [] \<and> es_ok_initial_phase variant config st1 future line block tail \<and>
      10 \<notin> set (netty_ds_buffer st1) \<and> length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)) \<or>
    (\<exists>st1. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 [] \<and> length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and>
      netty_ds_state st1 = Netty_read_header \<and> es_ok_header_inv variant config st1 future block tail)\<close>
proof -
  from assms(1) have state: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> and message: \<open>netty_ds_message st = None\<close>
    and stream: \<open>netty_ds_buffer st @ future = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail)\<close>
    and ok_line: \<open>es_ok_request_line variant (netty_ds_line_parser st) line\<close> and block_facts: \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    and stage_block: \<open>es_ok_stage_block variant config st line block\<close>
    by (simp_all add: es_ok_initial_phase_def)
  from ok_line have line: \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close> \<open>\<not> netty_character_is_iso_control (hd line mod 256)\<close>
    and fits: \<open>length line + (if netty_hp_cr_at_limit_waits (netty_ds_line_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_line_parser st)\<close>
    by (simp_all add: es_ok_request_line_def)
  show ?thesis
  proof (cases \<open>netty_ds_buffer st = []\<close>)
    case True
    have decoded: \<open>netty_decode_read_initial variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) []\<close>
      using True by (simp add: netty_decode_read_initial_def netty_leading_crlf_rejected_assumed_fix_af_20_def netty_line_parser_parse_def Let_def)
    have \<open>es_ok_initial_phase variant config (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st), netty_ds_state := netty_ds_state st \<rparr>) future line block tail\<close>
      using es_ok_initial_phase_after_wait[OF assms(1) state, of \<open>netty_header_parser_reset (netty_ds_line_parser st)\<close>] by (simp add: netty_header_parser_reset_def)
    then show ?thesis using decoded True by (intro disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>\<close>]) simp
  next
    case False
    have not_af20: \<open>\<not> netty_leading_crlf_rejected_assumed_fix_af_20 variant st\<close>
      using stream False line by (cases \<open>netty_ds_buffer st\<close>; cases line) (auto simp: netty_leading_crlf_rejected_assumed_fix_af_20_def)
    let ?skipping = \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close>
    let ?P = \<open>netty_lpr_parse (netty_line_parser_parse (netty_ds_line_parser st) ?skipping (netty_ds_buffer st) (Some strict_exception))\<close>
    note parsed = es_request_line_parser_on_prefix[where parser = \<open>netty_ds_line_parser st\<close> and skipping = \<open>?skipping\<close> and strict_exception = strict_exception and P = \<open>?P\<close>,
      OF stream False line(1-4) line(5) fits refl]
    note not_skipping = parsed(4)
    have new_state: \<open>(if ?skipping \<and> \<not> netty_lpr_skipping (netty_line_parser_parse (netty_ds_line_parser st) ?skipping (netty_ds_buffer st) (Some strict_exception))
        then Netty_read_initial else netty_ds_state st) = Netty_read_initial\<close>
      using state not_skipping by auto
    note keeps = parsed(2,3)
    from parsed(1)
    show ?thesis
    proof (elim disjE exE conjE)
      assume waits: \<open>netty_pr_outcome ?P = Netty_parse_incomplete\<close> \<open>netty_pr_remaining ?P = netty_ds_buffer st\<close> \<open>10 \<notin> set (netty_ds_buffer st)\<close>
      have decoded: \<open>netty_decode_read_initial variant config st =
          Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_pr_parser ?P, netty_ds_state := Netty_read_initial \<rparr>) []\<close>
        using waits(1,2) not_af20 new_state assms(2) by (simp add: netty_decode_read_initial_def Let_def)
      have \<open>es_ok_initial_phase variant config (st\<lparr> netty_ds_line_parser := netty_pr_parser ?P, netty_ds_state := Netty_read_initial \<rparr>) future line block tail\<close>
        using es_ok_initial_phase_after_wait[OF assms(1), of Netty_read_initial \<open>netty_pr_parser ?P\<close>] keeps by simp
      then show ?thesis using decoded waits(3) by (intro disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_pr_parser ?P, netty_ds_state := Netty_read_initial \<rparr>\<close>]) simp
    next
      fix buffer_rest
      assume buffer_eq: \<open>netty_ds_buffer st = line @ 13 # 10 # buffer_rest\<close> and rest_eq: \<open>buffer_rest @ future = es_encode_header_lines block @ 13 # 10 # tail\<close>
        and complete: \<open>netty_pr_outcome ?P = Netty_parse_line line\<close> \<open>netty_pr_remaining ?P = buffer_rest\<close>
      from es_ok_request_line_stage_succeeds[OF ok_line]
      obtain initial_line parsed_line where split: \<open>netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line\<close>
        and created: \<open>netty_request_decoder_create_message variant initial_line = Netty_returns parsed_line\<close>
        and shape: \<open>\<not> (netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line)\<close> .
      have shape_if: \<open>\<And>A B :: netty_decode_outcome. (if netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line then A else B) = B\<close>
        by (rule if_not_P) (rule shape)
      have decoded: \<open>netty_decode_read_initial variant config st = Netty_decode_falls_through
          ((es_head_template st parsed_line)\<lparr> netty_ds_buffer := buffer_rest, netty_ds_line_parser := netty_pr_parser ?P \<rparr>) []\<close>
        using complete not_af20 new_state assms(2) shape_if split created
        by (simp add: netty_decode_read_initial_def Let_def es_head_template_def)
      have inv: \<open>es_ok_header_inv variant config ((es_head_template st parsed_line)\<lparr> netty_ds_buffer := buffer_rest, netty_ds_line_parser := netty_pr_parser ?P \<rparr>) future block tail\<close>
        by (rule es_ok_header_inv_of_template[OF stage_block split created rest_eq block_facts])
      show ?thesis
        using decoded inv buffer_eq by (intro disjI2 exI[of _ \<open>(es_head_template st parsed_line)\<lparr> netty_ds_buffer := buffer_rest, netty_ds_line_parser := netty_pr_parser ?P \<rparr>\<close>])
          (simp add: es_head_template_def)
    qed
  qed
qed

section \<open>7. The head phase: decode, call loop and reads\<close>

text \<open>
  \<^bold>\<open>The head phase.\<close> @{text es_ok_head_phase}: the decoder is still within the head of an acceptable request, either at the request line (@{text es_ok_initial_phase}) or in the header block
  (@{const es_ok_header_inv} for the remaining lines). The three lemmas below say, one level at a time, what the head phase does: a call of @{const netty_decode} emits the request or
  waits and stays in the phase (the buffer then has no LF and has not grown); so does the loop of @{const netty_call_decode_loop}, which repeats the call until the buffer stops shrinking;
  so does every sequence of reads, until the stream is exhausted. As the stream contains an LF (the end of the request line) the decoder cannot wait for ever: the first object it emits is the request, accepted.
\<close>

definition es_ok_head_phase ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_ok_head_phase variant config st future line block tail =
    (es_ok_initial_phase variant config st future line block tail \<or>
     (\<exists>remaining_lines. netty_ds_state st = Netty_read_header \<and> es_ok_header_inv variant config st future remaining_lines tail))\<close>

lemma es_ok_head_phase_stream_has_line_feed:
  assumes \<open>es_ok_head_phase variant config st future line block tail\<close>
  shows \<open>10 \<in> set (netty_ds_buffer st @ future)\<close>
proof -
  from assms have \<open>netty_ds_buffer st @ future = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail) \<or>
    (\<exists>ls. netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail)\<close>
    by (auto simp: es_ok_head_phase_def es_ok_initial_phase_def es_ok_header_inv_def)
  then show ?thesis
  proof (elim disjE exE)
    assume eq: \<open>netty_ds_buffer st @ future = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail)\<close>
    show ?thesis by (subst eq) simp
  next
    fix ls
    assume eq: \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close>
    show ?thesis by (subst eq) simp
  qed
qed

lemma es_ok_head_phase_after_read:
  assumes \<open>es_ok_head_phase variant config st future line block tail\<close> \<open>future = new_bytes @ future'\<close>
  shows \<open>es_ok_head_phase variant config (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ new_bytes \<rparr>) future' line block tail\<close>
  using assms(1)[unfolded es_ok_head_phase_def]
proof (elim disjE exE)
  assume phase: \<open>es_ok_initial_phase variant config st future line block tail\<close>
  have block: \<open>es_ok_stage_block variant config (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ new_bytes \<rparr>) line block = es_ok_stage_block variant config st line block\<close>
    using es_ok_stage_block_ignores_buffer_and_line_parser[where st = st and b = \<open>netty_ds_buffer st @ new_bytes\<close> and lp = \<open>netty_ds_line_parser st\<close> and s = \<open>netty_ds_state st\<close>
        and variant = variant and config = config and line = line and block = block]
    by simp
  from phase assms(2) block show ?thesis by (auto simp: es_ok_head_phase_def es_ok_initial_phase_def)
next
  fix remaining_lines
  assume \<open>netty_ds_state st = Netty_read_header \<and> es_ok_header_inv variant config st future remaining_lines tail\<close>
  then have state: \<open>netty_ds_state st = Netty_read_header\<close> and inv: \<open>es_ok_header_inv variant config st future remaining_lines tail\<close> by simp_all
  have same: \<open>st\<lparr> netty_ds_buffer := netty_ds_buffer st @ new_bytes \<rparr> = es_with_input (netty_ds_buffer st @ new_bytes) (netty_ds_header_parser st) st\<close>
    by (simp add: es_with_input_def)
  have \<open>es_ok_header_inv variant config (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ new_bytes \<rparr>) future' remaining_lines tail\<close>
    using inv assms(2)
    by (simp add: es_ok_header_inv_def es_header_budget_ok_def es_message_ok_def es_message_head_def)
      (subst same, subst es_handles_ok_ignores_input, simp)
  with state show ?thesis by (auto simp: es_ok_head_phase_def)
qed

lemma es_ok_decode_in_head_phase:
  assumes \<open>es_ok_head_phase variant config st future line block tail\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_config_chunked_supported config\<close>
  shows \<open>es_emits_head variant config future tail (netty_decode variant config st) \<or>
    (\<exists>st1. netty_decode variant config st = (st1, []) \<and> es_ok_head_phase variant config st1 future line block tail \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
proof (cases \<open>es_ok_initial_phase variant config st future line block tail\<close>)
  case True
  have source: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> using True by (simp add: es_ok_initial_phase_def)
  from es_ok_read_initial_on_prefix[OF True assms(2)]
  show ?thesis
  proof (elim disjE exE conjE)
    fix st1
    assume finished: \<open>netty_decode_read_initial variant config st = Netty_decode_done st1 []\<close> \<open>es_ok_initial_phase variant config st1 future line block tail\<close>
      \<open>10 \<notin> set (netty_ds_buffer st1)\<close> \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
    show ?thesis using finished source by (intro disjI2 exI[of _ st1]) (auto simp: netty_decode_def netty_decode_then_def es_ok_head_phase_def)
  next
    fix st1
    assume falls: \<open>netty_decode_read_initial variant config st = Netty_decode_falls_through st1 []\<close> and shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
      and state1: \<open>netty_ds_state st1 = Netty_read_header\<close> and inv: \<open>es_ok_header_inv variant config st1 future block tail\<close>
    from es_decode_in_header_phase[OF state1 inv assms(3)]
    show ?thesis
    proof (elim disjE exE conjE)
      assume emitted: \<open>es_emits_head variant config future tail (netty_decode variant config st1)\<close>
      have same: \<open>netty_decode variant config st = netty_decode variant config st1\<close>
        using falls source state1 by (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def)
      show ?thesis using emitted same by (intro disjI1) simp
    next
      fix st2 remaining_lines
      assume \<open>netty_decode variant config st1 = (st2, [])\<close> \<open>netty_ds_state st2 = Netty_read_header\<close> \<open>es_ok_header_inv variant config st2 future remaining_lines tail\<close>
        \<open>10 \<notin> set (netty_ds_buffer st2)\<close> \<open>length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st1)\<close>
      then show ?thesis
        using falls source shrink
        by (intro disjI2 exI[of _ st2])
          (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def state1 es_ok_head_phase_def elim: order_trans)
    qed
  qed
next
  case False
  with assms(1) obtain remaining_lines where state: \<open>netty_ds_state st = Netty_read_header\<close> and inv: \<open>es_ok_header_inv variant config st future remaining_lines tail\<close>
    by (auto simp: es_ok_head_phase_def)
  from es_decode_in_header_phase[OF state inv assms(3)]
  show ?thesis using es_ok_head_phase_def by auto
qed

lemma es_ok_call_decode_loop_in_head_phase:
  assumes \<open>es_ok_head_phase variant config st future line block tail\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_config_chunked_supported config\<close>
    \<open>length (netty_ds_buffer st) < fuel\<close>
  shows \<open>es_emits_head variant config future tail (netty_call_decode_loop variant config fuel st) \<or>
    (\<exists>st1. netty_call_decode_loop variant config fuel st = (st1, []) \<and> es_ok_head_phase variant config st1 future line block tail \<and> 10 \<notin> set (netty_ds_buffer st1))\<close>
  using assms
proof (induction fuel arbitrary: st)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>netty_ds_buffer st = []\<close>)
    case True
    then show ?thesis using Suc.prems(1) by (simp add: es_call_decode_loop_of_empty_buffer)
  next
    case False
    from es_ok_decode_in_head_phase[OF Suc.prems(1,2,3)]
    show ?thesis
    proof (elim disjE exE conjE)
      assume emitted: \<open>es_emits_head variant config future tail (netty_decode variant config st)\<close>
      obtain st3 out where decoded: \<open>netty_decode variant config st = (st3, out)\<close> by (cases \<open>netty_decode variant config st\<close>) blast
      have emitted2: \<open>es_emits_head variant config future tail (st3, out)\<close> using emitted decoded by simp
      from emitted2[unfolded es_emits_head_def] obtain request rest st_pre st2 ns where
        props0: \<open>snd (st3, out) = Netty_http_request_object request # rest \<and> netty_req_result request = Netty_decoder_success \<and>
          netty_read_headers variant config st_pre = (st2, Netty_headers_next ns) \<and> es_message_ok st2 \<and> netty_ds_buffer st2 @ future = tail \<and>
          (tail = [] \<longrightarrow> (st3, out) = netty_decode_read_header variant config st_pre \<and> netty_ds_buffer (fst (st3, out)) = [])\<close> by blast
      have props: \<open>out = Netty_http_request_object request # rest\<close> \<open>netty_req_result request = Netty_decoder_success\<close>
        \<open>netty_read_headers variant config st_pre = (st2, Netty_headers_next ns)\<close> \<open>es_message_ok st2\<close> \<open>netty_ds_buffer st2 @ future = tail\<close>
        \<open>tail = [] \<Longrightarrow> (st3, out) = netty_decode_read_header variant config st_pre \<and> netty_ds_buffer st3 = []\<close>
        using props0 by auto
      have more: \<open>\<exists>more. snd (netty_call_decode_loop variant config (Suc fuel) st) = out @ more\<close>
        using False decoded by (cases \<open>netty_call_decode_loop variant config fuel st3\<close>) (auto split: prod.splits)
      then obtain more where more: \<open>snd (netty_call_decode_loop variant config (Suc fuel) st) = out @ more\<close> ..
      have exact: \<open>tail = [] \<Longrightarrow> netty_call_decode_loop variant config (Suc fuel) st = (st3, out)\<close>
      proof -
        assume tail: \<open>tail = []\<close>
        have empty: \<open>netty_ds_buffer st3 = []\<close> using props(6) tail by simp
        have differs: \<open>length (netty_ds_buffer st3) \<noteq> length (netty_ds_buffer st)\<close> using empty False by simp
        show \<open>netty_call_decode_loop variant config (Suc fuel) st = (st3, out)\<close>
          using False decoded differs empty by (simp add: es_call_decode_loop_of_empty_buffer)
      qed
      obtain st4 out4 where lr: \<open>netty_call_decode_loop variant config (Suc fuel) st = (st4, out4)\<close> by (cases \<open>netty_call_decode_loop variant config (Suc fuel) st\<close>) blast
      have out4: \<open>out4 = out @ more\<close> using more lr by simp
      have exact4: \<open>tail = [] \<Longrightarrow> (st4, out4) = (st3, out)\<close> using exact lr by simp
      have final: \<open>es_emits_head variant config future tail (st4, out4)\<close>
        unfolding es_emits_head_def
      proof (rule exI[of _ request], rule exI[of _ \<open>rest @ more\<close>], rule exI[of _ st_pre], rule exI[of _ st2], rule exI[of _ ns], intro conjI)
        show \<open>snd (st4, out4) = Netty_http_request_object request # rest @ more\<close> using out4 props(1) by simp
        show \<open>netty_req_result request = Netty_decoder_success\<close> by (fact props(2))
        show \<open>netty_read_headers variant config st_pre = (st2, Netty_headers_next ns)\<close> by (fact props(3))
        show \<open>es_message_ok st2\<close> by (fact props(4))
        show \<open>netty_ds_buffer st2 @ future = tail\<close> by (fact props(5))
        show \<open>tail = [] \<longrightarrow> (st4, out4) = netty_decode_read_header variant config st_pre \<and> netty_ds_buffer (fst (st4, out4)) = []\<close>
        proof (intro impI)
          assume t: \<open>tail = []\<close>
          have same: \<open>(st4, out4) = (st3, out)\<close> by (fact exact4[OF t])
          have p6: \<open>(st3, out) = netty_decode_read_header variant config st_pre\<close> \<open>netty_ds_buffer st3 = []\<close> using props(6)[OF t] by simp_all
          show \<open>(st4, out4) = netty_decode_read_header variant config st_pre \<and> netty_ds_buffer (fst (st4, out4)) = []\<close>
          proof (intro conjI)
            show \<open>(st4, out4) = netty_decode_read_header variant config st_pre\<close> using same p6(1) by (rule trans)
            show \<open>netty_ds_buffer (fst (st4, out4)) = []\<close> using same p6(2) by simp
          qed
        qed
      qed
      show ?thesis using final lr by (intro disjI1) simp
    next
      fix st1
      assume decoded: \<open>netty_decode variant config st = (st1, [])\<close> and phase: \<open>es_ok_head_phase variant config st1 future line block tail\<close> and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
        and shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
      show ?thesis
      proof (cases \<open>length (netty_ds_buffer st1) = length (netty_ds_buffer st)\<close>)
        case True
        then show ?thesis using False decoded phase no_lf by (intro disjI2) simp
      next
        case False': False
        then have \<open>length (netty_ds_buffer st1) < fuel\<close> using shrink Suc.prems(4) by simp
        from Suc.IH[OF phase Suc.prems(2,3) this] show ?thesis
          using False decoded False' by (auto split: prod.splits)
      qed
    qed
  qed
qed

lemma es_ok_read_all_in_head_phase:
  assumes \<open>es_ok_head_phase variant config st (netty_bytes_of_string (concat segments)) line block tail\<close> \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_config_chunked_supported config\<close>
  shows \<open>\<exists>request rest. snd (netty_channel_read_all variant config segments st) = Netty_http_request_object request # rest \<and> netty_req_result request = Netty_decoder_success\<close>
  using assms
proof (induction segments arbitrary: st)
  case Nil
  from es_ok_head_phase_stream_has_line_feed[OF Nil.prems(1)] Nil.prems(2)
  show ?case by (simp add: netty_bytes_of_string_def)
next
  case (Cons segment segments)
  let ?st = \<open>st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string segment \<rparr>\<close>
  have phase: \<open>es_ok_head_phase variant config ?st (netty_bytes_of_string (concat segments)) line block tail\<close>
    by (rule es_ok_head_phase_after_read[OF Cons.prems(1)]) (simp add: netty_bytes_of_string_def)
  have fuel: \<open>length (netty_ds_buffer ?st) < length (netty_ds_buffer ?st) + 1\<close> by simp
  from es_ok_call_decode_loop_in_head_phase[OF phase Cons.prems(3,4) fuel]
  show ?case
  proof (elim disjE exE conjE)
    assume emitted: \<open>es_emits_head variant config (netty_bytes_of_string (concat segments)) tail (netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st)\<close>
    obtain st1 out where loop: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, out)\<close>
      by (cases \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st\<close>) blast
    with emitted obtain request rest where out: \<open>out = Netty_http_request_object request # rest\<close> \<open>netty_req_result request = Netty_decoder_success\<close>
      by (auto simp: es_emits_head_def)
    have chan: \<open>netty_channel_read variant config st segment = (st1, out)\<close>
      using loop by (simp add: netty_channel_read_def netty_call_decode_def)
    obtain st2 out2 where \<open>netty_channel_read_all variant config segments st1 = (st2, out2)\<close> by (cases \<open>netty_channel_read_all variant config segments st1\<close>) blast
    then show ?thesis using chan out by simp
  next
    fix st1
    assume loop: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, [])\<close>
      and phase1: \<open>es_ok_head_phase variant config st1 (netty_bytes_of_string (concat segments)) line block tail\<close> and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
    from Cons.IH[OF phase1 no_lf Cons.prems(3,4)] show ?thesis
      using loop by (auto simp: netty_channel_read_def netty_call_decode_def split: prod.splits)
  qed
qed

text \<open>
  \<^bold>\<open>Where the decoder is left.\<close> If the client's bytes end exactly with the head (nothing after the empty line), the head is emitted by one particular read of the segmentation: the
  reads before it only buffer and emit nothing, that read is exactly @{const netty_decode_read_header} on the state in which the header block was read, it leaves the buffer empty, and all
  later reads are empty. The post-state of the whole run is therefore the post-state of @{const netty_decode_read_header}.
\<close>

lemma es_read_all_of_empty_segments:
  assumes \<open>netty_ds_buffer st = []\<close> \<open>\<forall>segment \<in> set segments. segment = []\<close>
  shows \<open>netty_channel_read_all variant config segments st = (st, [])\<close>
proof -
  have reset: \<open>st\<lparr> netty_ds_buffer := [] \<rparr> = st\<close> using assms(1) by (cases st) simp
  from assms(2) show ?thesis
    by (induction segments) (simp_all add: netty_channel_read_def netty_call_decode_def netty_bytes_of_string_def assms(1) reset es_call_decode_loop_of_empty_buffer)
qed

lemma es_ok_read_all_head_post_state:
  assumes \<open>es_ok_head_phase variant config st (netty_bytes_of_string (concat segments)) line block []\<close> \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_config_chunked_supported config\<close>
  shows \<open>\<exists>before segment after read_state st_pre st1 ns.
    segments = before @ segment # after \<and> netty_channel_read_all variant config before st = (read_state, []) \<and>
    netty_read_headers variant config st_pre = (st1, Netty_headers_next ns) \<and> es_message_ok st1 \<and> netty_ds_buffer st1 = [] \<and>
    netty_channel_read variant config read_state segment = netty_decode_read_header variant config st_pre \<and>
    netty_channel_read_all variant config segments st = netty_decode_read_header variant config st_pre \<and> (\<forall>segment \<in> set after. segment = [])\<close>
  using assms
proof (induction segments arbitrary: st)
  case Nil
  from es_ok_head_phase_stream_has_line_feed[OF Nil.prems(1)] Nil.prems(2)
  show ?case by (simp add: netty_bytes_of_string_def)
next
  case (Cons segment segments)
  let ?st = \<open>st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string segment \<rparr>\<close>
  have phase: \<open>es_ok_head_phase variant config ?st (netty_bytes_of_string (concat segments)) line block []\<close>
    by (rule es_ok_head_phase_after_read[OF Cons.prems(1)]) (simp add: netty_bytes_of_string_def)
  have fuel: \<open>length (netty_ds_buffer ?st) < length (netty_ds_buffer ?st) + 1\<close> by simp
  from es_ok_call_decode_loop_in_head_phase[OF phase Cons.prems(3,4) fuel]
  show ?case
  proof (elim disjE exE conjE)
    assume emitted: \<open>es_emits_head variant config (netty_bytes_of_string (concat segments)) [] (netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st)\<close>
    obtain st3 out where loop: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st3, out)\<close>
      by (cases \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st\<close>) blast
    with emitted obtain request rest st_pre st1 ns where props: \<open>netty_read_headers variant config st_pre = (st1, Netty_headers_next ns)\<close> \<open>es_message_ok st1\<close>
      \<open>netty_ds_buffer st1 @ netty_bytes_of_string (concat segments) = []\<close> \<open>(st3, out) = netty_decode_read_header variant config st_pre\<close> \<open>netty_ds_buffer st3 = []\<close>
      unfolding es_emits_head_def by auto
    have chan: \<open>netty_channel_read variant config st segment = netty_decode_read_header variant config st_pre\<close>
      using loop props(4) by (simp add: netty_channel_read_def netty_call_decode_def)
    have empties: \<open>\<forall>s \<in> set segments. s = []\<close> using props(3) by (induction segments) (auto simp: netty_bytes_of_string_def)
    have rest: \<open>netty_channel_read_all variant config segments st3 = (st3, [])\<close> by (rule es_read_all_of_empty_segments[OF props(5) empties])
    show ?thesis
      apply (rule exI[of _ \<open>[]\<close>], rule exI[of _ segment], rule exI[of _ segments], rule exI[of _ st], rule exI[of _ st_pre], rule exI[of _ st1], rule exI[of _ ns])
      using props chan rest loop empties by (auto simp: netty_channel_read_def netty_call_decode_def split: prod.splits)
  next
    fix st1
    assume loop: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, [])\<close>
      and phase1: \<open>es_ok_head_phase variant config st1 (netty_bytes_of_string (concat segments)) line block []\<close> and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
    have chan: \<open>netty_channel_read variant config st segment = (st1, [])\<close> using loop by (simp add: netty_channel_read_def netty_call_decode_def)
    from Cons.IH[OF phase1 no_lf Cons.prems(3,4)] obtain before seg after read_state st_pre st2 ns where
      ih: \<open>segments = before @ seg # after\<close> \<open>netty_channel_read_all variant config before st1 = (read_state, [])\<close>
      \<open>netty_read_headers variant config st_pre = (st2, Netty_headers_next ns)\<close> \<open>es_message_ok st2\<close> \<open>netty_ds_buffer st2 = []\<close>
      \<open>netty_channel_read variant config read_state seg = netty_decode_read_header variant config st_pre\<close>
      \<open>netty_channel_read_all variant config segments st1 = netty_decode_read_header variant config st_pre\<close> \<open>\<forall>s \<in> set after. s = []\<close> by blast
    show ?thesis
      apply (rule exI[of _ \<open>segment # before\<close>], rule exI[of _ seg], rule exI[of _ after], rule exI[of _ read_state], rule exI[of _ st_pre], rule exI[of _ st2], rule exI[of _ ns])
      using ih chan by (auto split: prod.splits)
  qed
qed

section \<open>8. C2 for the head: every segmentation of an acceptable head is accepted\<close>

text \<open>
  \<^bold>\<open>Statement.\<close> Let the client's bytes be an acceptable request line (@{text es_ok_request_line}: it fits the line-length limit and the stage accepts it), CRLF, a header block whose lines
  the line handler accepts (@{text es_ok_stage_block}, which includes the end-of-block checks and the AF-18 header budget) with its empty line, and anything else. Whatever
  the segmentation into reads, the first object emitted by the decoder under the assumed fixes is the request with result success: the head is not rejected and nothing is emitted before it.

  \<^bold>\<open>Premises that are not derived from the specification here.\<close> @{text es_ok_stage_block} contains @{const es_handles_ok} for the message created by the request line. For the header lines
  that is the converse of the agreement theorems of @{text Elasticsearch_Http_Head_Characterisation}; the end of the block (Host, Content-Length, Transfer-Encoding checks) is stated
  as a premise. The decoder side is complete for all segmentations; the specification side (deriving @{const es_handles_ok} from RFC 9112 field syntax) remains.
\<close>

theorem es_head_accepted_for_all_segmentations:
  assumes \<open>netty_bytes_of_string (concat segments) = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail)\<close>
    \<open>es_ok_request_line variant (netty_ds_line_parser (netty_initial_decoder_state variant config)) line\<close>
    \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>es_ok_stage_block variant config (netty_initial_decoder_state variant config) line block\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_config_chunked_supported config\<close>
  shows \<open>\<exists>request rest. snd (netty_channel_read_all variant config segments (netty_initial_decoder_state variant config)) = Netty_http_request_object request # rest \<and>
    netty_req_result request = Netty_decoder_success\<close>
proof -
  have phase: \<open>es_ok_head_phase variant config (netty_initial_decoder_state variant config) (netty_bytes_of_string (concat segments)) line block tail\<close>
    using assms(1-4) by (simp add: es_ok_head_phase_def es_ok_initial_phase_def netty_initial_decoder_state_def)
  show ?thesis
    by (rule es_ok_read_all_in_head_phase[OF phase _ assms(5,6)]) (simp add: netty_initial_decoder_state_def)
qed

end
