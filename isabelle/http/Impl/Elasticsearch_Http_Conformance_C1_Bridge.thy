theory Elasticsearch_Http_Conformance_C1_Bridge
  imports Elasticsearch_Http_Conformance_C1
begin

section \<open>Overview\<close>

text \<open>
  Step E2, bridge from bytes to lines (work in progress). The decoder-level statement ``the head has a header line that violates row R9112-5.1-01, therefore the decoder emits a
  failed head'' is proved in @{text Elasticsearch_Http_Conformance_C1} for a line handed to @{const netty_read_headers_loop}. This theory proves the layers that connect that to
  the bytes of the buffer, for a head whose header lines are CRLF-terminated and LF-free:

  \<^enum> Section 1, \<^emph>\<open>header parser\<close>: @{const netty_header_parser_parse} on a buffer that starts with a CRLF-terminated line returns that line (or throws because it is too long); it never
    reports an incomplete line.
  \<^enum> Section 2, \<^emph>\<open>header loop\<close>: the loop of @{verbatim \<open>readHeaders\<close>} over CRLF-terminated lines, one of which is bad (@{text es_bad_header_line}), throws
    (@{text es_header_loop_throws_on_bad_line}), and so does @{const netty_read_headers} on the whole header block (@{text es_read_headers_throws_on_bad_line}).

  \<^emph>\<open>Not yet proved\<close> (what remains between this and a stream-level theorem through @{text es_c1_of_covered_streams}): the request-line stage (skipping of leading CR/LF, the line parser,
  @{const netty_split_initial_line}, @{const netty_request_decoder_create_message}), the assembly through @{const netty_decode}, @{const netty_call_decode} and @{const netty_channel_read}
  (the failure object is emitted with an empty buffer), the version of the failed head being renderable (AF-06), and the link from @{const head_lines} and the octet-level stream to
  @{text es_encode_header_lines} on signed bytes.
\<close>

section \<open>1. The header parser on CRLF-terminated lines\<close>

lemma es_buffer_index_of_line_feed:
  assumes \<open>10 \<notin> set (line :: int list)\<close>
  shows \<open>netty_buffer_index_of (line @ 13 # 10 # rest) 0 window 10 = (if Suc (length line) < window then Some (Suc (length line)) else None)\<close>
proof (cases \<open>Suc (length line) < window\<close>)
  case True
  then obtain extra where window: \<open>window = Suc (Suc (length line)) + extra\<close>
    by (rule_tac extra = \<open>window - length line - 2\<close> in that) simp
  have window_content: \<open>take window (line @ 13 # 10 # rest) = line @ 13 # 10 # take extra rest\<close>
    by (simp add: window)
  have prefix: \<open>takeWhile (\<lambda>byte. byte \<noteq> 10) (line @ 13 # 10 # take extra rest) = line @ [13]\<close>
  proof -
    have \<open>\<forall>byte \<in> set line. byte \<noteq> 10\<close> using assms by auto
    then show ?thesis by (subst takeWhile_append2) simp_all
  qed
  show ?thesis
    unfolding netty_buffer_index_of_def netty_first_index_def
    using True window_content prefix by simp
next
  case False
  then have window_content: \<open>take window (line @ 13 # 10 # rest) = take window (line @ [13])\<close>
  proof -
    have \<open>window - length line \<le> 1\<close> using False by simp
    then show ?thesis by (cases \<open>window - length line\<close>) (simp_all add: take_append)
  qed
  have \<open>10 \<notin> set (take window (line @ [13]))\<close>
    using assms by (auto dest: in_set_takeD)
  then show ?thesis
    unfolding netty_buffer_index_of_def netty_first_index_def
    using False window_content by simp
qed

text \<open>
  A buffer that starts with a CRLF-terminated line: the parser throws (the line is longer than what is left of the maximum length of the parser) or returns the line and leaves
  the rest of the buffer. It never returns @{const Netty_parse_incomplete}.
\<close>

lemma es_header_parser_parse_crlf_line:
  assumes \<open>10 \<notin> set (line :: int list)\<close>
  shows \<open>(\<exists>exception. netty_pr_outcome (netty_header_parser_parse new_exception parser (line @ 13 # 10 # rest) strict_crlf_check) = Netty_parse_throws exception) \<or>
    (netty_pr_outcome (netty_header_parser_parse new_exception parser (line @ 13 # 10 # rest) strict_crlf_check) = Netty_parse_line line \<and>
     netty_pr_remaining (netty_header_parser_parse new_exception parser (line @ 13 # 10 # rest) strict_crlf_check) = rest)\<close>
proof -
  let ?remaining_size = \<open>netty_hp_max_length parser - netty_hp_size parser\<close>
  show ?thesis
  proof (cases \<open>length line \<le> ?remaining_size\<close>)
    case True
    then have in_window: \<open>Suc (length line) < min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close> by simp
    show ?thesis
      using es_buffer_index_of_line_feed[OF assms, of rest \<open>min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close>] in_window
      by (cases \<open>line = []\<close>) (simp_all add: netty_header_parser_parse_def Let_def)
  next
    case False
    then have \<open>\<not> Suc (length line) < min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close> by simp
    with es_buffer_index_of_line_feed[OF assms, of rest \<open>min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close>] False
    show ?thesis by (simp add: netty_header_parser_parse_def Let_def)
  qed
qed

section \<open>2. The header loop over CRLF-terminated lines\<close>

text \<open>
  @{text es_encode_header_lines} is the byte sequence of the header lines as the client sends them: every line followed by CRLF. A line is \<^emph>\<open>bad\<close> (@{text es_bad_header_line})
  when the part before its first colon contains SP or HTAB, and it is not a continuation line: the shape of row R9112-5.1-01 (no whitespace between the field name and the colon)
  after the line has been decoded to bytes.
\<close>

definition es_encode_header_lines :: \<open>int list list \<Rightarrow> int list\<close> where
  \<open>es_encode_header_lines lines_to_encode = concat (map (\<lambda>header_line. header_line @ [13, 10]) lines_to_encode)\<close>

definition es_bad_header_line :: \<open>int list \<Rightarrow> bool\<close> where
  \<open>es_bad_header_line header_line =
    (\<exists>before after. header_line = before @ 58 # after \<and> 58 \<notin> set before \<and> (32 \<in> set before \<or> 9 \<in> set before) \<and>
       \<not> netty_is_continuation_line True (hd header_line))\<close>

text \<open>
  One step of the header parser on a buffer that starts with a CRLF-terminated line: it throws, or returns that line and leaves the rest.
\<close>

lemma es_header_parser_step_crlf_line:
  assumes \<open>10 \<notin> set line\<close> \<open>netty_ds_buffer st = line @ 13 # 10 # rest\<close> \<open>netty_header_parser_step config st = (st1, outcome)\<close>
  shows \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> (outcome = Netty_parse_line line \<and> netty_ds_buffer st1 = rest)\<close>
proof -
  have parse: \<open>(\<exists>exception. netty_pr_outcome (netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (line @ 13 # 10 # rest)
                 (netty_default_strict_crlf_check config)) = Netty_parse_throws exception) \<or>
    (netty_pr_outcome (netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (line @ 13 # 10 # rest)
                 (netty_default_strict_crlf_check config)) = Netty_parse_line line \<and>
     netty_pr_remaining (netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (line @ 13 # 10 # rest)
                 (netty_default_strict_crlf_check config)) = rest)\<close>
    by (rule es_header_parser_parse_crlf_line[OF assms(1)])
  from assms(3) have \<open>outcome = netty_pr_outcome (netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (line @ 13 # 10 # rest)
                 (netty_default_strict_crlf_check config))\<close>
    \<open>netty_ds_buffer st1 = netty_pr_remaining (netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (line @ 13 # 10 # rest)
                 (netty_default_strict_crlf_check config))\<close>
    by (auto simp: netty_header_parser_step_def Let_def assms(2))
  with parse show ?thesis by metis
qed

lemma es_handle_line_keeps_buffer:
  assumes \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close>
  using assms
  by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def netty_add_pending_header_def netty_ds_set_headers_def
      split: if_split_asm netty_st_result.splits option.splits netty_result.splits prod.splits)

text \<open>
  The state after a line that has been handled without failing: it keeps the buffer, and it has a rejected pending name when the line was bad or when the name was rejected before.
\<close>

lemma es_handle_line_establishes_rejected_name:
  assumes \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close>
    \<open>es_pending_name_rejected st \<or> es_bad_header_line header_line\<close>
  shows \<open>es_pending_name_rejected st1\<close>
  using assms
proof (elim disjE)
  assume rejected: \<open>es_pending_name_rejected st\<close>
  from es_handle_line_keeps_rejected_name[OF rejected assms(1)]
  show ?thesis .
next
  assume \<open>es_bad_header_line header_line\<close>
  then obtain before after where \<open>header_line = before @ 58 # after\<close> \<open>58 \<notin> set before\<close> \<open>32 \<in> set before \<or> 9 \<in> set before\<close>
    \<open>\<not> netty_is_continuation_line True (hd header_line)\<close>
    unfolding es_bad_header_line_def by blast
  with assms(1) show ?thesis
    by (auto intro: es_header_line_with_whitespace_name_rejected)
qed

lemma es_header_loop_throws_on_bad_line:
  assumes \<open>\<forall>header_line \<in> set (line # rest). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st = es_encode_header_lines rest @ 13 # 10 # tail\<close>
    \<open>length rest + 2 \<le> fuel\<close>
    \<open>es_pending_name_rejected st \<or> (\<exists>header_line \<in> set (line # rest). es_bad_header_line header_line)\<close>
  shows \<open>\<exists>st1 exception. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_throws exception)\<close>
  using assms
proof (induction rest arbitrary: line st fuel)
  case Nil
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  show ?case
  proof (cases \<open>netty_read_headers_handle_line st line\<close>)
    case (Netty_st_fails st1 exception)
    with Nil fuel show ?thesis by simp
  next
    case (Netty_st_ok st1)
    have rejected: \<open>es_pending_name_rejected st1\<close>
      using es_handle_line_establishes_rejected_name[OF Netty_st_ok] Nil.prems(4) by auto
    have buffer: \<open>netty_ds_buffer st1 = [] @ 13 # 10 # tail\<close>
      using es_handle_line_keeps_buffer[OF Netty_st_ok] Nil.prems(2) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of \<open>[]\<close> st1 _ config st2 outcome] buffer step
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line [] \<and> netty_ds_buffer st2 = tail\<close> by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      with Nil fuel Netty_st_ok step show ?thesis by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line []\<close>
      have \<open>es_pending_name_rejected st2\<close>
        using rejected es_header_parser_step_keeps_name[OF step] by (simp add: es_pending_name_rejected_def)
      from es_add_pending_header_fails[OF this] obtain st3 exception where \<open>netty_add_pending_header st2 = Netty_st_fails st3 exception\<close> by blast
      from Nil.prems(3) fuel obtain fuel_rest where \<open>fuel_left = Suc fuel_rest\<close> by (cases fuel_left) auto
      then show ?thesis
        using Nil fuel Netty_st_ok step outcome \<open>netty_add_pending_header st2 = Netty_st_fails st3 exception\<close>
        by (simp add: netty_read_headers_finish_def netty_st_bind_def)
    qed
  qed
next
  case (Cons next_line rest)
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  show ?case
  proof (cases \<open>netty_read_headers_handle_line st line\<close>)
    case (Netty_st_fails st1 exception)
    with Cons fuel show ?thesis by simp
  next
    case (Netty_st_ok st1)
    have buffer: \<open>netty_ds_buffer st1 = next_line @ 13 # 10 # (es_encode_header_lines rest @ 13 # 10 # tail)\<close>
      using es_handle_line_keeps_buffer[OF Netty_st_ok] Cons.prems(2) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of next_line st1 _ config st2 outcome] buffer step Cons.prems(1)
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line next_line \<and> netty_ds_buffer st2 = es_encode_header_lines rest @ 13 # 10 # tail\<close>
      by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      with Cons.prems(1) fuel Netty_st_ok step show ?thesis by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line next_line\<close> \<open>netty_ds_buffer st2 = es_encode_header_lines rest @ 13 # 10 # tail\<close>
      have invariant: \<open>es_pending_name_rejected st2 \<or> (\<exists>header_line \<in> set (next_line # rest). es_bad_header_line header_line)\<close>
      proof -
        have \<open>es_pending_name_rejected st1 \<or> (\<exists>header_line \<in> set (next_line # rest). es_bad_header_line header_line)\<close>
          using es_handle_line_establishes_rejected_name[OF Netty_st_ok] Cons.prems(4) by auto
        then show ?thesis
          using es_header_parser_step_keeps_name[OF step] by (auto simp: es_pending_name_rejected_def)
      qed
      have \<open>\<exists>st3 exception. netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_throws exception)\<close>
        using Cons.IH[of next_line st2 fuel_left] Cons.prems(1,3) fuel outcome(2) invariant by auto
      then show ?thesis using Cons.prems(1) fuel Netty_st_ok step outcome(1) by simp
    qed
  qed
qed

text \<open>
  The whole of @{const netty_read_headers} on a buffer that holds the header lines of the head, the empty line and whatever follows: if one header line is bad it throws. The loop
  is started with enough fuel, because every line takes at least three bytes of the buffer (one octet and CRLF) except the last.
\<close>

lemma es_encode_header_lines_length:
  assumes \<open>\<forall>header_line \<in> set lines_to_encode. header_line \<noteq> []\<close>
  shows \<open>length lines_to_encode \<le> length (es_encode_header_lines lines_to_encode)\<close>
  using assms by (induction lines_to_encode) (auto simp: es_encode_header_lines_def)

lemma es_read_headers_throws_on_bad_line:
  assumes \<open>\<forall>header_line \<in> set header_block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st = es_encode_header_lines header_block @ 13 # 10 # tail\<close>
    \<open>header_block \<noteq> []\<close> \<open>\<exists>header_line \<in> set header_block. es_bad_header_line header_line\<close>
  shows \<open>\<exists>st1 exception. netty_read_headers variant config st = (st1, Netty_headers_throws exception)\<close>
proof -
  obtain first_line rest where block: \<open>header_block = first_line # rest\<close> using assms(3) by (cases header_block) auto
  have length_bound: \<open>length rest + 2 \<le> length (es_encode_header_lines rest @ 13 # 10 # tail) + 1\<close>
    using es_encode_header_lines_length[of rest] assms(1) block by auto
  obtain st1 outcome where step: \<open>netty_header_parser_step config st = (st1, outcome)\<close> by fastforce
  from es_header_parser_step_crlf_line[of first_line st _ config st1 outcome] assms(1,2) block step
  have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line first_line \<and> netty_ds_buffer st1 = es_encode_header_lines rest @ 13 # 10 # tail\<close>
    by (simp add: es_encode_header_lines_def)
  then show ?thesis
  proof (elim disjE conjE exE)
    fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
    with step show ?thesis by (simp add: netty_read_headers_def)
  next
    assume outcome: \<open>outcome = Netty_parse_line first_line\<close> \<open>netty_ds_buffer st1 = es_encode_header_lines rest @ 13 # 10 # tail\<close>
    have \<open>\<exists>st2 exception. netty_read_headers_loop variant config (length (netty_ds_buffer st1) + 1) st1 first_line = (st2, Netty_headers_throws exception)\<close>
      using es_header_loop_throws_on_bad_line[where line = first_line and rest = rest and st = st1 and tail = tail and fuel = \<open>length (netty_ds_buffer st1) + 1\<close> and config = config and variant = variant] assms(1,4) block outcome(2)
        length_bound
      by auto
    then show ?thesis using step outcome(1) by (simp add: netty_read_headers_def)
  qed
qed

end
