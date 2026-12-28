theory Elasticsearch_Http_Conformance_C1_Bridge
  imports Elasticsearch_Http_Conformance_C1
begin

section \<open>Overview\<close>

text \<open>
  Bridge from the bytes of the stream to what the decoder's loops see; the building blocks of the head characterisation (@{text Elasticsearch_Http_Head_Characterisation}).

  \<^enum> Section 1, \<^emph>\<open>header parser\<close>: @{text netty_header_parser_parse} on a buffer that starts with a CRLF-terminated line returns that line (or throws because it is too long).
  \<^enum> Section 2, \<^emph>\<open>header loop\<close>: the loop of @{verbatim \<open>readHeaders\<close>} throws on a bad line (@{text es_bad_header_line}).
  \<^enum> Section 3, \<^emph>\<open>request line\<close>: the line parser, the AF-06 renderable version, @{text es_read_initial_of_clean_line}.
  \<^enum> Section 4, \<^emph>\<open>octets and signed bytes\<close>.
  \<^enum> Section 5, \<^emph>\<open>configuration conditions\<close> (@{text es_bridge_scope}).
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
  when it is not a continuation line, has a colon, and either the part before its first colon contains SP or HTAB (row R9112-5.1-01, no whitespace between the field name and the colon)
  or the part after it contains a control character other than HTAB, e.g. NUL or CR (row R9110-5.5-04), after the line has been decoded to bytes. Both make the pending header rejected (@{const es_pending_header_rejected}).
\<close>

definition es_encode_header_lines :: \<open>int list list \<Rightarrow> int list\<close> where
  \<open>es_encode_header_lines lines_to_encode = concat (map (\<lambda>header_line. header_line @ [13, 10]) lines_to_encode)\<close>

definition es_bad_header_line :: \<open>int list \<Rightarrow> bool\<close> where
  \<open>es_bad_header_line header_line =
    (\<exists>before after. header_line = before @ 58 # after \<and> 58 \<notin> set before \<and> (32 \<in> set before \<or> 9 \<in> set before \<or> (\<exists>b \<in> set after. es_control_byte b)) \<and>
       \<not> netty_is_continuation_line True (hd header_line))\<close>

text \<open>
  A request line is \<^emph>\<open>bad\<close> (@{text es_bad_request_line}) for a decoder variant when the decoder refuses it, at one of the two steps of @{const netty_decode_read_initial}: the split into three
  words (@{const netty_split_initial_line}) throws, or the words do not make a message (@{const netty_request_decoder_create_message}: method, request-target and HTTP-version checks, with
  AF-03 and AF-06 under the assumed fixes). It is the request-line counterpart of @{const es_bad_header_line}; a clean head is defective (@{text es_head_defect}) when its request line or one of its header lines is bad.
\<close>

definition es_bad_request_line :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_bad_request_line variant line =
    ((\<exists>exception. netty_split_initial_line netty_is_decoding_request line = Netty_throws exception) \<or>
     (\<exists>initial_line exception. netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line \<and>
        netty_request_decoder_create_message variant initial_line = Netty_throws exception))\<close>

definition es_head_defect :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> bool\<close> where
  \<open>es_head_defect variant line block = (es_bad_request_line variant line \<or> (\<exists>header_line \<in> set block. es_bad_header_line header_line))\<close>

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

lemma es_handle_line_establishes_rejected_header:
  assumes \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close>
    \<open>es_pending_header_rejected st \<or> es_bad_header_line header_line\<close>
  shows \<open>es_pending_header_rejected st1\<close>
  using assms
proof (elim disjE)
  assume rejected: \<open>es_pending_header_rejected st\<close>
  from es_handle_line_keeps_rejected_header[OF rejected assms(1)]
  show ?thesis .
next
  assume \<open>es_bad_header_line header_line\<close>
  then obtain before after where \<open>header_line = before @ 58 # after\<close> \<open>58 \<notin> set before\<close> \<open>32 \<in> set before \<or> 9 \<in> set before \<or> (\<exists>b \<in> set after. es_control_byte b)\<close>
    \<open>\<not> netty_is_continuation_line True (hd header_line)\<close>
    unfolding es_bad_header_line_def by blast
  with assms(1) show ?thesis
    by (auto intro: es_header_line_with_whitespace_name_rejected es_header_line_with_control_value_rejected)
qed

text \<open>
  The line of the request that the decoder has parsed (@{text es_message_line}) is not changed by the reading of the headers; the failed head that the header phase emits has the
  version of that line (@{verbatim \<open>invalidMessage(message, buffer, e)\<close>} takes the message that is being built).
\<close>

definition es_message_line :: \<open>netty_decoder_state \<Rightarrow> netty_request_line option\<close> where
  \<open>es_message_line st = map_option netty_req_line (netty_ds_message st)\<close>

lemma es_add_pending_header_message_line:
  \<open>netty_add_pending_header st = Netty_st_ok st1 \<Longrightarrow> es_message_line st1 = es_message_line st\<close>
  \<open>netty_add_pending_header st = Netty_st_fails st1 exception \<Longrightarrow> st1 = st\<close>
  by (auto simp: netty_add_pending_header_def es_message_line_def netty_ds_set_headers_def split: option.splits netty_result.splits)

lemma es_handle_line_message_line:
  assumes \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1 \<or> netty_read_headers_handle_line st header_line = Netty_st_fails st1 exception\<close>
  shows \<open>es_message_line st1 = es_message_line st\<close>
proof (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd header_line)\<close>)
  case True
  with assms show ?thesis by (auto simp: netty_read_headers_handle_line_def es_message_line_def)
next
  case False
  show ?thesis
  proof (cases \<open>netty_add_pending_header st\<close>)
    case (Netty_st_ok st2)
    then show ?thesis
      using assms False es_add_pending_header_message_line(1)[OF Netty_st_ok]
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def es_message_line_def split: netty_result.splits)
  next
    case (Netty_st_fails st2 exception2)
    then show ?thesis
      using assms False es_add_pending_header_message_line(2)[OF Netty_st_fails]
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def)
  qed
qed

lemma es_handle_line_checked_message_line:
  assumes \<open>netty_read_headers_handle_line_checked variant st header_line = Netty_st_fails st1 exception\<close>
  shows \<open>es_message_line st1 = es_message_line st\<close>
  using assms es_handle_line_message_line[of st header_line st1 exception]
  by (cases rule: netty_read_headers_handle_line_checked_cases[of variant st header_line]) auto

lemma es_header_parser_step_message_line:
  \<open>netty_header_parser_step config st = (st1, outcome) \<Longrightarrow> es_message_line st1 = es_message_line st\<close>
  by (auto simp: netty_header_parser_step_def Let_def es_message_line_def)

lemma es_header_loop_throws_on_bad_line:
  assumes \<open>\<forall>header_line \<in> set (line # rest). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st = es_encode_header_lines rest @ 13 # 10 # tail\<close>
    \<open>length rest + 2 \<le> fuel\<close>
    \<open>es_pending_header_rejected st \<or> (\<exists>header_line \<in> set (line # rest). es_bad_header_line header_line)\<close>
  shows \<open>\<exists>st1 exception. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_throws exception) \<and> es_message_line st1 = es_message_line st\<close>
  using assms
proof (induction rest arbitrary: line st fuel)
  case Nil
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  show ?case
  proof (cases rule: netty_read_headers_handle_line_checked_cases[of variant st line])
    case (fails st1 exception)
    with Nil fuel es_handle_line_checked_message_line[of variant st line st1 exception]
    show ?thesis by simp
  next
    case (ok st1)
    then have Netty_st_ok: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close> by simp
    note ok_checked = ok(1)
    have rejected: \<open>es_pending_header_rejected st1\<close>
      using es_handle_line_establishes_rejected_header[OF Netty_st_ok] Nil.prems(4) by auto
    have buffer: \<open>netty_ds_buffer st1 = [] @ 13 # 10 # tail\<close>
      using es_handle_line_keeps_buffer[OF Netty_st_ok] Nil.prems(2) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of \<open>[]\<close> st1 _ config st2 outcome] buffer step
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line [] \<and> netty_ds_buffer st2 = tail\<close> by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      with Nil fuel ok_checked Netty_st_ok step es_handle_line_message_line[of st line st1] es_header_parser_step_message_line[OF step]
      show ?thesis by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line []\<close>
      have \<open>es_pending_header_rejected st2\<close>
        using rejected es_header_parser_step_keeps_name_and_value[OF step] by (simp add: es_pending_header_rejected_def)
      from es_add_pending_header_fails[OF this] obtain st3 exception where finish_fails: \<open>netty_add_pending_header st2 = Netty_st_fails st3 exception\<close> by blast
      have \<open>es_message_line st3 = es_message_line st\<close>
        using es_add_pending_header_message_line(2)[OF finish_fails] es_header_parser_step_message_line[OF step] es_handle_line_message_line[of st line st1] Netty_st_ok by simp
      from Nil.prems(3) fuel obtain fuel_rest where \<open>fuel_left = Suc fuel_rest\<close> by (cases fuel_left) auto
      then show ?thesis
        using Nil fuel ok_checked Netty_st_ok step outcome finish_fails \<open>es_message_line st3 = es_message_line st\<close>
        by (auto simp: netty_read_headers_finish_def netty_st_bind_def)
    qed
  qed
next
  case (Cons next_line rest)
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  show ?case
  proof (cases rule: netty_read_headers_handle_line_checked_cases[of variant st line])
    case (fails st1 exception)
    with Cons fuel es_handle_line_checked_message_line[of variant st line st1 exception]
    show ?thesis by simp
  next
    case (ok st1)
    then have Netty_st_ok: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close> by simp
    note ok_checked = ok(1)
    have buffer: \<open>netty_ds_buffer st1 = next_line @ 13 # 10 # (es_encode_header_lines rest @ 13 # 10 # tail)\<close>
      using es_handle_line_keeps_buffer[OF Netty_st_ok] Cons.prems(2) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of next_line st1 _ config st2 outcome] buffer step Cons.prems(1)
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line next_line \<and> netty_ds_buffer st2 = es_encode_header_lines rest @ 13 # 10 # tail\<close>
      by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      with Cons.prems(1) fuel ok_checked Netty_st_ok step es_handle_line_message_line[of st line st1] es_header_parser_step_message_line[OF step]
      show ?thesis by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line next_line\<close> \<open>netty_ds_buffer st2 = es_encode_header_lines rest @ 13 # 10 # tail\<close>
      have invariant: \<open>es_pending_header_rejected st2 \<or> (\<exists>header_line \<in> set (next_line # rest). es_bad_header_line header_line)\<close>
      proof -
        have \<open>es_pending_header_rejected st1 \<or> (\<exists>header_line \<in> set (next_line # rest). es_bad_header_line header_line)\<close>
          using es_handle_line_establishes_rejected_header[OF Netty_st_ok] Cons.prems(4) by auto
        then show ?thesis
          using es_header_parser_step_keeps_name_and_value[OF step] by (auto simp: es_pending_header_rejected_def)
      qed
      obtain st3 exception where recursive: \<open>netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_throws exception)\<close>
        \<open>es_message_line st3 = es_message_line st2\<close>
        using Cons.IH[of next_line st2 fuel_left] Cons.prems(1,3) fuel outcome(2) invariant by auto
      show ?thesis
        using Cons.prems(1) fuel ok_checked Netty_st_ok step outcome(1) recursive es_handle_line_message_line[of st line st1] es_header_parser_step_message_line[OF step] by auto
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
  shows \<open>\<exists>st1 exception. netty_read_headers variant config st = (st1, Netty_headers_throws exception) \<and> es_message_line st1 = es_message_line st\<close>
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
    with step es_header_parser_step_message_line[OF step]
    show ?thesis by (auto simp: netty_read_headers_def)
  next
    assume outcome: \<open>outcome = Netty_parse_line first_line\<close> \<open>netty_ds_buffer st1 = es_encode_header_lines rest @ 13 # 10 # tail\<close>
    have \<open>\<exists>st2 exception. netty_read_headers_loop variant config (length (netty_ds_buffer st1) + 1) st1 first_line = (st2, Netty_headers_throws exception) \<and>
        es_message_line st2 = es_message_line st1\<close>
      using es_header_loop_throws_on_bad_line[where line = first_line and rest = rest and st = st1 and tail = tail and fuel = \<open>length (netty_ds_buffer st1) + 1\<close> and config = config and variant = variant] assms(1,4) block outcome(2)
        length_bound
      by auto
    then show ?thesis using step outcome(1) es_header_parser_step_message_line[OF step] by (auto simp: netty_read_headers_def)
  qed
qed

section \<open>3. The request line: the first line of the head\<close>

text \<open>
  \<^bold>\<open>What the decoder emits.\<close> @{text es_failed_head_emitted} says that a call of the decoder has emitted exactly one object, a request with a failed decoder result whose version can be
  rendered in the response (HTTP/1.0 or HTTP/1.1; the response uses the version of the request, @{verbatim \<open>createResponse\<close>}), and has consumed the whole buffer
  (@{verbatim \<open>invalidMessage\<close>} calls @{verbatim \<open>in.skipBytes(in.readableBytes())\<close>}).
\<close>

definition es_answerable_version :: \<open>netty_request_line \<Rightarrow> bool\<close> where
  \<open>es_answerable_version parsed_line = (netty_hv_text (netty_rl_version parsed_line) \<in> {''HTTP/1.0'', ''HTTP/1.1''})\<close>

definition es_failed_head_emitted :: \<open>netty_decoder_state \<times> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>es_failed_head_emitted result =
    (\<exists>request exception. snd result = [Netty_http_request_object request] \<and> netty_req_result request = Netty_decoder_failure exception \<and>
       es_answerable_version (netty_req_line request) \<and> netty_ds_buffer (fst result) = [])\<close>

lemma es_invalid_message_emitted:
  assumes \<open>\<And>message. netty_ds_message st = Some message \<Longrightarrow> es_answerable_version (netty_req_line message)\<close>
  shows \<open>es_failed_head_emitted (netty_invalid_message st exception)\<close>
  using assms
  by (cases \<open>netty_ds_message st\<close>)
    (auto simp: es_failed_head_emitted_def netty_invalid_message_def netty_create_invalid_message_def es_answerable_version_def netty_http_1_0_def)

text \<open>
  \<^bold>\<open>AF-06 makes the version renderable.\<close> With the assumed fix the version of a parsed request line is HTTP/1.0 or HTTP/1.1 (@{const netty_http_version_value_of_assumed_fix_af_06}),
  so the failed head of the header phase, which carries the request line, is answerable. As shipped, Netty accepts any @{verbatim \<open>HTTP/<digits>.<digits>\<close>}-like version text and the
  response would have to render it.
\<close>

lemma es_http_version_value_of_answerable:
  assumes \<open>netty_fix_http_version variant\<close> \<open>netty_http_version_value_of variant version_text = Netty_returns version\<close>
  shows \<open>version = netty_http_1_0 \<or> version = netty_http_1_1\<close>
  using assms
  by (auto simp: netty_http_version_value_of_def netty_http_version_value_of_assumed_fix_af_06_def split: if_splits)

lemma es_create_message_answerable:
  assumes \<open>netty_fix_http_version variant\<close> \<open>netty_request_decoder_create_message variant initial_line = Netty_returns parsed_line\<close>
  shows \<open>es_answerable_version parsed_line\<close>
proof -
  obtain word0 word1 word2 where initial_line: \<open>initial_line = (word0, word1, word2)\<close> by (cases initial_line)
  from assms(2) obtain created where created: \<open>netty_create_message variant initial_line = Netty_returns created\<close> and
    same: \<open>parsed_line = created\<close>
    by (auto simp: netty_request_decoder_create_message_def netty_bind_def split: netty_result.splits if_splits)
  from created initial_line obtain version where returned: \<open>netty_http_version_value_of variant word2 = Netty_returns version\<close> \<open>netty_rl_version created = version\<close>
    by (auto simp: netty_create_message_def netty_bind_def split: netty_result.splits option.splits)
  from es_http_version_value_of_answerable[OF assms(1) returned(1)] returned(2) same
  show ?thesis
    by (auto simp: es_answerable_version_def netty_http_1_0_def netty_http_1_1_def)
qed

subsection \<open>The line parser at the start of the stream\<close>

lemma es_for_each_byte_first_non_crlf:
  assumes \<open>first_byte \<noteq> 13\<close> \<open>first_byte \<noteq> 10\<close> \<open>0 < max_to_skip\<close>
  shows \<open>netty_for_each_byte netty_find_non_crlf (first_byte # others) max_to_skip = Some 0\<close>
proof -
  obtain count where \<open>max_to_skip = Suc count\<close> using assms(3) by (cases max_to_skip) auto
  with assms show ?thesis by (simp add: netty_for_each_byte_def netty_first_index_def netty_find_non_crlf_def)
qed

text \<open>
  The first line of a stream that does not start with CR or LF, with strict line parsing: the line parser throws (the first byte is a control character, or the line is too long)
  or returns the line and leaves the rest. It never waits for more bytes, since the line feed is in the buffer.
\<close>

lemma es_line_parser_parse_clean_line:
  assumes \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close> \<open>0 < netty_hp_max_length parser\<close>
  shows \<open>(\<exists>exception. netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser True (line @ 13 # 10 # rest) (Some strict_exception))) = Netty_parse_throws exception) \<or>
    (netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser True (line @ 13 # 10 # rest) (Some strict_exception))) = Netty_parse_line line \<and>
     netty_pr_remaining (netty_lpr_parse (netty_line_parser_parse parser True (line @ 13 # 10 # rest) (Some strict_exception))) = rest \<and>
     \<not> netty_lpr_skipping (netty_line_parser_parse parser True (line @ 13 # 10 # rest) (Some strict_exception)))\<close>
proof -
  obtain first_byte later where line: \<open>line = first_byte # later\<close> using assms(1) by (cases line) auto
  have first: \<open>netty_for_each_byte netty_find_non_crlf (first_byte # later @ 13 # 10 # rest) (min (netty_hp_max_length parser) (length (first_byte # later @ 13 # 10 # rest))) = Some 0\<close>
    using assms line by (intro es_for_each_byte_first_non_crlf) auto
  show ?thesis
  proof (cases \<open>netty_character_is_iso_control (first_byte mod 256)\<close>)
    case True
    with first line show ?thesis by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
  next
    case False
    have parse: \<open>netty_line_parser_parse parser True (line @ 13 # 10 # rest) (Some strict_exception) =
        \<lparr> netty_lpr_parse = netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) (line @ 13 # 10 # rest) (Some strict_exception),
          netty_lpr_skipping = False \<rparr>\<close>
      using False first line
      by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
    show ?thesis
      using es_header_parser_parse_crlf_line[OF assms(4), where rest = rest and new_exception = netty_line_parser_new_exception and parser = \<open>netty_header_parser_reset parser\<close> and strict_crlf_check = \<open>Some strict_exception\<close>] parse
      by simp
  qed
qed

subsection \<open>The request-line stage of the decoder\<close>

text \<open>
  For a decoder that has just started (state @{const Netty_skip_initial_line_chars}, no message) and a buffer that starts with a request line that is CRLF-terminated and does not
  start with CR or LF, the stage @{const netty_decode_read_initial} fails the message (with no message pending, so that the failed head is HTTP/1.0) or falls through to the
  header phase with the request line parsed and the buffer reduced to what follows the line.
\<close>

definition es_initial_stage_failed :: \<open>netty_decode_outcome \<Rightarrow> bool\<close> where
  \<open>es_initial_stage_failed result =
    (\<exists>st1 exception. result = netty_decode_failed (netty_invalid_message st1 exception) \<and> netty_ds_message st1 = None)\<close>

lemma es_initial_stage_failed_I:
  \<open>result = netty_decode_failed (netty_invalid_message st1 exception) \<Longrightarrow> netty_ds_message st1 = None \<Longrightarrow> es_initial_stage_failed result\<close>
  unfolding es_initial_stage_failed_def by blast

lemma es_read_initial_of_clean_line:
  assumes \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_message st = None\<close> \<open>netty_ds_buffer st = line @ 13 # 10 # rest\<close>
    \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close> \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_initial_stage_failed (netty_decode_read_initial variant config st) \<or>
    (\<exists>st1 parsed_line. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 [] \<and> netty_ds_buffer st1 = rest \<and>
       netty_ds_message st1 = Some (netty_new_request parsed_line) \<and> netty_ds_state st1 = Netty_read_header \<and> es_answerable_version parsed_line)\<close>
proof -
  have not_af20: \<open>\<not> netty_leading_crlf_rejected_assumed_fix_af_20 variant st\<close>
    using assms(3,4,5,6) by (cases line) (auto simp: netty_leading_crlf_rejected_assumed_fix_af_20_def)
  note parse = es_line_parser_parse_clean_line[OF assms(4,5,6,7,8), where rest = rest and strict_exception = strict_exception]
  let ?parsed = \<open>netty_line_parser_parse (netty_ds_line_parser st) True (line @ 13 # 10 # rest) (Some strict_exception)\<close>
  show ?thesis
  proof (cases \<open>netty_pr_outcome (netty_lpr_parse ?parsed)\<close>)
    case Netty_parse_incomplete
    with parse show ?thesis by simp
  next
    case (Netty_parse_line parsed_line)
    with parse have line: \<open>parsed_line = line\<close> and remaining: \<open>netty_pr_remaining (netty_lpr_parse ?parsed) = rest\<close>
      and not_skipping: \<open>\<not> netty_lpr_skipping ?parsed\<close> by auto
    show ?thesis
    proof (cases \<open>netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line\<close>)
      case True
      then show ?thesis
        using assms not_af20 Netty_parse_line line remaining not_skipping
        apply (simp add: netty_decode_read_initial_def Let_def)
        apply (rule disjI1)
        apply (unfold es_initial_stage_failed_def)
        apply fastforce
        done
    next
      case shape: False
      have shape_if: \<open>\<And>A B :: netty_decode_outcome. (if netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line then A else B) = B\<close>
        by (rule if_not_P) (rule shape)
    show ?thesis
    proof (cases \<open>netty_split_initial_line netty_is_decoding_request line\<close>)
      case (Netty_throws exception)
      show ?thesis
        using assms not_af20 shape_if Netty_parse_line line remaining not_skipping Netty_throws
        apply (simp add: netty_decode_read_initial_def Let_def)
        apply (rule disjI1)
        apply (unfold es_initial_stage_failed_def)
        apply fastforce
        done
    next
      case (Netty_returns initial_line)
      show ?thesis
      proof (cases \<open>netty_request_decoder_create_message variant initial_line\<close>)
        case (Netty_throws exception)
        show ?thesis
          using assms not_af20 shape_if Netty_parse_line line remaining not_skipping Netty_returns Netty_throws
          apply (simp add: netty_decode_read_initial_def Let_def)
          apply (rule disjI1)
          apply (unfold es_initial_stage_failed_def)
          apply fastforce
          done
      next
        case (Netty_returns created_line)
        have \<open>netty_decode_read_initial variant config st =
            Netty_decode_falls_through (st\<lparr> netty_ds_buffer := rest, netty_ds_line_parser := netty_pr_parser (netty_lpr_parse ?parsed),
              netty_ds_message := Some (netty_new_request created_line), netty_ds_state := Netty_read_header \<rparr>) []\<close>
          using assms not_af20 shape_if Netty_parse_line line remaining not_skipping \<open>netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line\<close>
            Netty_returns
          by (simp add: netty_decode_read_initial_def Let_def)
        then show ?thesis
          using es_create_message_answerable[OF assms(10) Netty_returns] by (intro disjI2 exI) auto
      qed
    qed
    qed
  next
    case (Netty_parse_throws exception)
    show ?thesis
      using assms not_af20 Netty_parse_throws
      apply (simp add: netty_decode_read_initial_def Let_def)
      apply (intro conjI impI disjI1)
      apply (unfold es_initial_stage_failed_def)
      apply (fastforce | fastforce)+
      done
  qed
qed

section \<open>4. From the octets of the stream to the signed bytes of the buffer\<close>

text \<open>
  The requirement rows speak about octets (@{type char}); the decoder's cumulation is a list of signed bytes (@{const netty_bytes_of_string}). The lemmas below relate the two for the octets that matter
  (CR, LF, SP, HTAB, colon).
\<close>

subsection \<open>Signed bytes of the octets that matter\<close>

lemma es_netty_byte_of_octet_iff:
  assumes \<open>octet_code target < 128\<close>
  shows \<open>netty_byte_of_octet c = netty_byte_of_octet target \<longleftrightarrow> c = target\<close>
proof
  assume \<open>netty_byte_of_octet c = netty_byte_of_octet target\<close>
  moreover have \<open>octet_code c < 256\<close> unfolding octet_code_def by (cases c) (auto simp: of_char_def)
  ultimately have \<open>octet_code c = octet_code target\<close>
    using assms by (auto simp: netty_byte_of_octet_def split: if_splits)
  then show \<open>c = target\<close> unfolding octet_code_def by (simp add: of_char_eq_iff)
qed simp

lemma es_netty_byte_cr: \<open>netty_byte_of_octet c = 13 \<longleftrightarrow> c = cr_octet\<close>
  using es_netty_byte_of_octet_iff[of cr_octet c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma es_netty_byte_lf: \<open>netty_byte_of_octet c = 10 \<longleftrightarrow> c = lf_octet\<close>
  using es_netty_byte_of_octet_iff[of lf_octet c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma es_netty_byte_sp: \<open>netty_byte_of_octet c = 32 \<longleftrightarrow> c = sp_octet\<close>
  using es_netty_byte_of_octet_iff[of sp_octet c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma es_netty_byte_htab: \<open>netty_byte_of_octet c = 9 \<longleftrightarrow> c = htab_octet\<close>
  using es_netty_byte_of_octet_iff[of htab_octet c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma es_netty_byte_colon: \<open>netty_byte_of_octet c = 58 \<longleftrightarrow> c = colon_octet\<close>
  using es_netty_byte_of_octet_iff[of colon_octet c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma es_netty_byte_of_crlf: \<open>netty_byte_of_octet cr_octet = 13\<close> \<open>netty_byte_of_octet lf_octet = 10\<close>
  using es_netty_byte_cr[of cr_octet] es_netty_byte_lf[of lf_octet] by simp_all

section \<open>5. Configuration conditions\<close>

text \<open>
  @{text es_bridge_scope}: the configuration conditions that the lemmas of the head phase need (strict line parsing, a positive maximum initial line, the AF-06 fix).
\<close>

definition es_bridge_scope :: \<open>es_machine_config \<Rightarrow> bool\<close> where
  \<open>es_bridge_scope config =
    (netty_config_strict_line_parsing (es_mc_decoder_config config) \<and> netty_fix_http_version (es_mc_decoder_variant config) \<and>
     0 < netty_config_max_initial_line_length (es_mc_decoder_config config))\<close>

lemma es_bridge_scope_assumed_fixes: \<open>es_bridge_scope es_machine_assumed_fixes\<close>
  by (simp add: es_bridge_scope_def es_machine_assumed_fixes_def netty_elasticsearch_decoder_config_def netty_default_decoder_config_def
      netty_variant_assumed_fixes_def)

end
