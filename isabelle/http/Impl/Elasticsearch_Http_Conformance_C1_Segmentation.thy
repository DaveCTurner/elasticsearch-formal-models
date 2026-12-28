theory Elasticsearch_Http_Conformance_C1_Segmentation
  imports Elasticsearch_Http_Conformance_C1_Bridge
begin

section \<open>1. The header parser on a prefix of the stream\<close>

text \<open>
  The header parser is fed the bytes that have arrived so far, a prefix of the lines of the head. The decoder only has to be shown to fail, and every limit of the parser makes it fail
  (a line that is too long throws), so no limit needs to be assumed below: at every call of the parser the cases are that it throws, which is a failure, or that it behaves as the parser without limits.
  Two cases of that parser are enough, because the buffer is cut anywhere:
  \<^item> the buffer starts with a CRLF-terminated line: the line is returned and the buffer drops it (@{text es_header_parser_step_crlf_line});
  \<^item> the buffer has no LF (@{text es_header_parser_step_no_line_feed}): the parser waits and nothing changes.
\<close>

lemma es_header_parser_step_no_line_feed:
  assumes \<open>10 \<notin> set (netty_ds_buffer st)\<close> \<open>netty_header_parser_step config st = (st1, outcome)\<close>
  shows \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> (outcome = Netty_parse_incomplete \<and> st1 = st)\<close>
proof -
  have \<open>netty_buffer_index_of (netty_ds_buffer st) 0 to_index 10 = None\<close> for to_index
    using assms(1) by (auto simp: netty_buffer_index_of_def netty_first_index_def dest: in_set_takeD)
  with assms(2) show ?thesis
    by (auto simp: netty_header_parser_step_def netty_header_parser_parse_def Let_def split: if_split_asm)
qed

lemma es_header_parser_step_keeps_state:
  \<open>netty_header_parser_step config st = (st1, outcome) \<Longrightarrow> netty_ds_state st1 = netty_ds_state st\<close>
  by (auto simp: netty_header_parser_step_def Let_def)

text \<open>
  A buffer that is a prefix of a CRLF-terminated line followed by more: either the buffer has no LF, or it starts with the line and its CRLF.
\<close>

lemma es_prefix_of_line:
  assumes \<open>10 \<notin> set (line :: int list)\<close> \<open>prefix @ future = line @ 13 # 10 # rest\<close>
  shows \<open>10 \<notin> set prefix \<or> (\<exists>prefix_rest. prefix = line @ 13 # 10 # prefix_rest \<and> prefix_rest @ future = rest)\<close>
  using assms
proof (induction line arbitrary: prefix)
  case Nil
  show ?case
  proof (cases prefix)
    case Nil
    then show ?thesis by simp
  next
    case (Cons first_byte prefix_tail)
    with Nil.prems have first: \<open>first_byte = 13\<close> and tail: \<open>prefix_tail @ future = 10 # rest\<close> by simp_all
    show ?thesis
    proof (cases prefix_tail)
      case Nil
      then show ?thesis using Cons first by simp
    next
      case (Cons second_byte prefix_rest)
      with tail have \<open>second_byte = 10\<close> \<open>prefix_rest @ future = rest\<close> by simp_all
      then show ?thesis using \<open>prefix = first_byte # prefix_tail\<close> first Cons by (intro disjI2 exI[of _ prefix_rest]) simp
    qed
  qed
next
  case (Cons head_byte line)
  show ?case
  proof (cases prefix)
    case Nil
    then show ?thesis by simp
  next
    case (Cons first_byte prefix_tail)
    with Cons.prems have \<open>first_byte = head_byte\<close> \<open>prefix_tail @ future = line @ 13 # 10 # rest\<close> by simp_all
    from Cons.IH[OF _ this(2)] Cons.prems(1) this(1)
    show ?thesis using \<open>prefix = first_byte # prefix_tail\<close> by auto
  qed
qed

section \<open>2. The header loop on a prefix of the head\<close>

text \<open>
  \<^bold>\<open>The invariant of the header phase.\<close> While the decoder is reading headers of a clean head with a bad line, the stream that has not been consumed is the buffer followed by the
  bytes that have not arrived yet (@{text future}). @{text es_header_phase_inv} says that this stream is the remaining header lines (@{text ls}, each followed by CRLF), the empty line
  and the @{text tail}; and that the bad line is still ahead or has already made the pending name rejected (@{const es_pending_header_rejected}), so that the pending header will not be accepted.
\<close>

definition es_header_phase_inv :: \<open>netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_header_phase_inv st future ls tail =
    ((\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
     netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail \<and>
     (es_pending_header_rejected st \<or> (\<exists>header_line \<in> set ls. es_bad_header_line header_line)))\<close>

lemma es_handle_line_keeps_state:
  assumes \<open>netty_read_headers_handle_line st header_line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_state st1 = netty_ds_state st\<close>
  using assms
  by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def netty_add_pending_header_def netty_ds_set_headers_def
      split: if_split_asm netty_st_result.splits option.splits netty_result.splits prod.splits)

lemma es_handle_line_keeps_or_gets_rejected:
  assumes \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close>
    \<open>es_pending_header_rejected st \<or> (\<exists>header_line \<in> set (line # ls). es_bad_header_line header_line)\<close>
  shows \<open>es_pending_header_rejected st1 \<or> (\<exists>header_line \<in> set ls. es_bad_header_line header_line)\<close>
proof (cases \<open>es_pending_header_rejected st \<or> es_bad_header_line line\<close>)
  case True
  from es_handle_line_establishes_rejected_header[OF assms(1) True]
  show ?thesis by simp
next
  case False
  with assms(2) show ?thesis by auto
qed

text \<open>
  \<^bold>\<open>The loop of @{verbatim \<open>readHeaders\<close>} on what has arrived.\<close> The line that has just been returned is handled (@{verbatim \<open>headers.add(name, value)\<close>} of the previous header,
  which throws when its name was rejected), then the parser is asked for the next line. Whatever the cutting of the stream, the loop either throws or stops because the next line is not
  complete (@{const Netty_headers_incomplete}); in the second case the invariant holds again for the remaining lines, the buffer has no LF and the decoder is in the same phase.
  The fuel of the Java loop is the number of bytes in the buffer plus one, which is enough because every line takes at least two bytes.
\<close>

lemma es_header_loop_on_prefix:
  assumes \<open>\<forall>header_line \<in> set (line # ls). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close> \<open>length (netty_ds_buffer st) + 1 \<le> fuel\<close>
    \<open>es_pending_header_rejected st \<or> (\<exists>header_line \<in> set (line # ls). es_bad_header_line header_line)\<close>
  shows \<open>(\<exists>st1 exception. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_throws exception) \<and>
      es_message_line st1 = es_message_line st) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_incomplete) \<and>
      es_message_line st1 = es_message_line st \<and> netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_header_phase_inv st1 future remaining_lines tail)\<close>
  using assms
proof (induction ls arbitrary: line st fuel)
  case Nil
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  have line_ne: \<open>line \<noteq> []\<close> using Nil.prems(1) by simp
  show ?case
  proof (cases rule: netty_read_headers_handle_line_checked_cases[of variant st line])
    case (fails st1 exception)
    with Nil fuel line_ne es_handle_line_checked_message_line[of variant st line st1 exception]
    show ?thesis by simp
  next
    case (ok st1)
    then have Netty_st_ok: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close> by simp
    note ok_checked = ok(1)
    note kept = es_handle_line_keeps_buffer[OF Netty_st_ok] es_handle_line_keeps_state[OF Netty_st_ok]
    have rejected: \<open>es_pending_header_rejected st1\<close>
      using es_handle_line_keeps_or_gets_rejected[OF Netty_st_ok Nil.prems(4)] by simp
    have same_message: \<open>es_message_line st1 = es_message_line st\<close> using es_handle_line_message_line[of st line st1] Netty_st_ok by simp
    have buffer: \<open>netty_ds_buffer st1 @ future = [] @ 13 # 10 # tail\<close> using kept(1) Nil.prems(2) by (simp add: es_encode_header_lines_def)
    from es_prefix_of_line[of \<open>[]\<close> \<open>netty_ds_buffer st1\<close> future tail] buffer
    have cases: \<open>10 \<notin> set (netty_ds_buffer st1) \<or>
      (\<exists>prefix_rest. netty_ds_buffer st1 = 13 # 10 # prefix_rest \<and> prefix_rest @ future = tail)\<close> by simp
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    note step_facts = es_header_parser_step_message_line[OF step] es_header_parser_step_keeps_state[OF step] es_header_parser_step_keeps_name_and_value[OF step]
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st1)\<close>)
      case False
      from es_header_parser_step_no_line_feed[OF False step]
      show ?thesis
        using fuel ok_checked Netty_st_ok step False kept same_message rejected buffer line_ne step_facts
        by (elim disjE exE conjE) (auto intro!: exI[of _ \<open>[]\<close>] simp: es_header_phase_inv_def es_encode_header_lines_def)
    next
      case True
      with cases obtain prefix_rest where st1_buffer: \<open>netty_ds_buffer st1 = [] @ 13 # 10 # prefix_rest\<close> and future: \<open>prefix_rest @ future = tail\<close> by auto
      from es_header_parser_step_crlf_line[of \<open>[]\<close> st1 prefix_rest config st2 outcome] st1_buffer step
      have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line [] \<and> netty_ds_buffer st2 = prefix_rest\<close> by simp
      then show ?thesis
      proof (elim disjE conjE exE)
        fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
        then show ?thesis using fuel ok_checked Netty_st_ok step line_ne same_message step_facts by (intro disjI1) auto
      next
        assume outcome: \<open>outcome = Netty_parse_line []\<close>
        have rejected2: \<open>es_pending_header_rejected st2\<close> using rejected step_facts(3) by (simp add: es_pending_header_rejected_def)
        from es_add_pending_header_fails[OF rejected2]
        obtain st3 exception where finish_fails: \<open>netty_add_pending_header st2 = Netty_st_fails st3 exception\<close> by blast
        have \<open>st3 = st2\<close> using es_add_pending_header_message_line(2)[OF finish_fails] .
        from Nil.prems(3) fuel st1_buffer kept obtain fuel_rest where \<open>fuel_left = Suc fuel_rest\<close> by (cases fuel_left) auto
        then show ?thesis
          using fuel ok_checked Netty_st_ok step outcome finish_fails \<open>st3 = st2\<close> line_ne same_message step_facts
          by (intro disjI1) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
      qed
    qed
  qed
next
  case (Cons next_line rest)
  then obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> by (cases fuel) auto
  have line_ne: \<open>line \<noteq> []\<close> using Cons.prems(1) by simp
  show ?case
  proof (cases rule: netty_read_headers_handle_line_checked_cases[of variant st line])
    case (fails st1 exception)
    with Cons fuel line_ne es_handle_line_checked_message_line[of variant st line st1 exception]
    show ?thesis by simp
  next
    case (ok st1)
    then have Netty_st_ok: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close> by simp
    note ok_checked = ok(1)
    note kept = es_handle_line_keeps_buffer[OF Netty_st_ok] es_handle_line_keeps_state[OF Netty_st_ok]
    have same_message: \<open>es_message_line st1 = es_message_line st\<close> using es_handle_line_message_line[of st line st1] Netty_st_ok by simp
    have remaining_bad: \<open>es_pending_header_rejected st1 \<or> (\<exists>header_line \<in> set (next_line # rest). es_bad_header_line header_line)\<close>
      using es_handle_line_keeps_or_gets_rejected[OF Netty_st_ok Cons.prems(4)] by simp
    have next_ok: \<open>next_line \<noteq> []\<close> \<open>10 \<notin> set next_line\<close> \<open>\<forall>header_line \<in> set rest. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close> using Cons.prems(1) by auto
    have buffer: \<open>netty_ds_buffer st1 @ future = next_line @ 13 # 10 # (es_encode_header_lines rest @ 13 # 10 # tail)\<close>
      using kept(1) Cons.prems(2) by (simp add: es_encode_header_lines_def)
    from es_prefix_of_line[OF next_ok(2) buffer]
    have cases: \<open>10 \<notin> set (netty_ds_buffer st1) \<or> (\<exists>prefix_rest. netty_ds_buffer st1 = next_line @ 13 # 10 # prefix_rest \<and>
      prefix_rest @ future = es_encode_header_lines rest @ 13 # 10 # tail)\<close> .
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    note step_facts = es_header_parser_step_message_line[OF step] es_header_parser_step_keeps_state[OF step] es_header_parser_step_keeps_name_and_value[OF step]
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st1)\<close>)
      case False
      from es_header_parser_step_no_line_feed[OF False step]
      show ?thesis
        using fuel ok_checked Netty_st_ok step False kept same_message remaining_bad buffer next_ok line_ne step_facts
        by (elim disjE exE conjE)
          (auto intro!: exI[of _ \<open>next_line # rest\<close>] simp: es_header_phase_inv_def es_encode_header_lines_def)
    next
      case True
      with cases obtain prefix_rest where st1_buffer: \<open>netty_ds_buffer st1 = next_line @ 13 # 10 # prefix_rest\<close>
        and future: \<open>prefix_rest @ future = es_encode_header_lines rest @ 13 # 10 # tail\<close> by auto
      from es_header_parser_step_crlf_line[OF next_ok(2) st1_buffer step]
      have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line next_line \<and> netty_ds_buffer st2 = prefix_rest\<close> .
      then show ?thesis
      proof (elim disjE conjE exE)
        fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
        then show ?thesis using fuel ok_checked Netty_st_ok step line_ne same_message step_facts by (intro disjI1) auto
      next
        assume outcome: \<open>outcome = Netty_parse_line next_line\<close> \<open>netty_ds_buffer st2 = prefix_rest\<close>
        have lengths: \<open>length (netty_ds_buffer st1) = length next_line + 2 + length prefix_rest\<close> using st1_buffer by simp
        have bad2: \<open>es_pending_header_rejected st2 \<or> (\<exists>header_line \<in> set (next_line # rest). es_bad_header_line header_line)\<close>
          using remaining_bad step_facts(3) by (auto simp: es_pending_header_rejected_def)
        from Cons.IH[of next_line st2 fuel_left]
        have IH: \<open>(\<exists>st3 exception. netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_throws exception) \<and> es_message_line st3 = es_message_line st2) \<or>
          (\<exists>st3 remaining_lines. netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_incomplete) \<and>
            es_message_line st3 = es_message_line st2 \<and> netty_ds_state st3 = netty_ds_state st2 \<and> 10 \<notin> set (netty_ds_buffer st3) \<and>
            length (netty_ds_buffer st3) \<le> length (netty_ds_buffer st2) \<and> es_header_phase_inv st3 future remaining_lines tail)\<close>
          using Cons.prems(1,3) fuel next_ok future lengths kept outcome(2) bad2 by auto
        have shrink: \<open>length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st)\<close> using lengths outcome(2) kept(1) by simp
        then show ?thesis
          using fuel ok_checked Netty_st_ok step outcome(1) same_message kept line_ne step_facts shrink IH by (auto elim: order_trans)
      qed
    qed
  qed
qed

section \<open>3. @{const netty_read_headers} on what has arrived\<close>

text \<open>
  The header phase of one call of @{const netty_decode}: the first line is requested from the parser (@{verbatim \<open>headerParser.parse(buffer, defaultStrictCRLFCheck)\<close>}); if it is not complete the
  call returns without a result, otherwise the loop of the previous section takes over. For a state that satisfies @{const es_header_phase_inv}, whatever the cutting of the stream,
  @{const netty_read_headers} throws or waits, and when it waits the invariant holds again for the remaining lines.
\<close>

lemma es_read_headers_on_prefix:
  assumes \<open>es_header_phase_inv st future ls tail\<close>
  shows \<open>(\<exists>st1 exception. netty_read_headers variant config st = (st1, Netty_headers_throws exception) \<and> es_message_line st1 = es_message_line st) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers variant config st = (st1, Netty_headers_incomplete) \<and>
      es_message_line st1 = es_message_line st \<and> netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_header_phase_inv st1 future remaining_lines tail)\<close>
proof -
  from assms have lines_ok: \<open>\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    and buffer: \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close>
    and bad: \<open>es_pending_header_rejected st \<or> (\<exists>header_line \<in> set ls. es_bad_header_line header_line)\<close>
    by (simp_all add: es_header_phase_inv_def)
  obtain st1 outcome where step: \<open>netty_header_parser_step config st = (st1, outcome)\<close> by fastforce
  note step_facts = es_header_parser_step_message_line[OF step] es_header_parser_step_keeps_state[OF step] es_header_parser_step_keeps_name_and_value[OF step]
  have waits: \<open>10 \<notin> set (netty_ds_buffer st) \<Longrightarrow> ?thesis\<close>
  proof -
    assume no_lf: \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    from es_header_parser_step_no_line_feed[OF no_lf step]
    show ?thesis
      using assms no_lf step step_facts by (elim disjE exE conjE) (auto intro!: exI[of _ ls] simp: netty_read_headers_def)
  qed
  show ?thesis
  proof (cases ls)
    case Nil
    from es_prefix_of_line[of \<open>[]\<close> \<open>netty_ds_buffer st\<close> future tail] buffer Nil
    have cases: \<open>10 \<notin> set (netty_ds_buffer st) \<or> (\<exists>prefix_rest. netty_ds_buffer st = 13 # 10 # prefix_rest \<and> prefix_rest @ future = tail)\<close>
      by (simp add: es_encode_header_lines_def)
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st)\<close>)
      case False
      then show ?thesis by (rule waits)
    next
      case True
      with cases obtain prefix_rest where st_buffer: \<open>netty_ds_buffer st = [] @ 13 # 10 # prefix_rest\<close> by auto
      from es_header_parser_step_crlf_line[of \<open>[]\<close> st prefix_rest config st1 outcome] st_buffer step
      have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line [] \<and> netty_ds_buffer st1 = prefix_rest\<close> by simp
      then show ?thesis
      proof (elim disjE conjE exE)
        fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
        then show ?thesis using step step_facts by (intro disjI1) (auto simp: netty_read_headers_def)
      next
        assume outcome: \<open>outcome = Netty_parse_line []\<close> \<open>netty_ds_buffer st1 = prefix_rest\<close>
        have rejected: \<open>es_pending_header_rejected st1\<close> using bad Nil step_facts(3) by (simp add: es_pending_header_rejected_def)
        from es_add_pending_header_fails[OF rejected]
        obtain st3 exception where finish_fails: \<open>netty_add_pending_header st1 = Netty_st_fails st3 exception\<close> by blast
        have \<open>st3 = st1\<close> using es_add_pending_header_message_line(2)[OF finish_fails] .
        then show ?thesis
          using step outcome finish_fails step_facts by (intro disjI1) (auto simp: netty_read_headers_def netty_read_headers_finish_def netty_st_bind_def)
      qed
    qed
  next
    case (Cons first_line later_lines)
    have first_ok: \<open>first_line \<noteq> []\<close> \<open>10 \<notin> set first_line\<close> \<open>\<forall>header_line \<in> set later_lines. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
      using lines_ok Cons by auto
    have buffer_line: \<open>netty_ds_buffer st @ future = first_line @ 13 # 10 # (es_encode_header_lines later_lines @ 13 # 10 # tail)\<close>
      using buffer Cons by (simp add: es_encode_header_lines_def)
    from es_prefix_of_line[OF first_ok(2) buffer_line]
    have cases: \<open>10 \<notin> set (netty_ds_buffer st) \<or> (\<exists>prefix_rest. netty_ds_buffer st = first_line @ 13 # 10 # prefix_rest \<and>
      prefix_rest @ future = es_encode_header_lines later_lines @ 13 # 10 # tail)\<close> .
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st)\<close>)
      case False
      then show ?thesis by (rule waits)
    next
      case True
      with cases obtain prefix_rest where st_buffer: \<open>netty_ds_buffer st = first_line @ 13 # 10 # prefix_rest\<close>
        and future: \<open>prefix_rest @ future = es_encode_header_lines later_lines @ 13 # 10 # tail\<close> by auto
      from es_header_parser_step_crlf_line[OF first_ok(2) st_buffer step]
      have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line first_line \<and> netty_ds_buffer st1 = prefix_rest\<close> .
      then show ?thesis
      proof (elim disjE conjE exE)
        fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
        then show ?thesis using step step_facts by (intro disjI1) (auto simp: netty_read_headers_def)
      next
        assume outcome: \<open>outcome = Netty_parse_line first_line\<close> \<open>netty_ds_buffer st1 = prefix_rest\<close>
        have bad1: \<open>es_pending_header_rejected st1 \<or> (\<exists>header_line \<in> set (first_line # later_lines). es_bad_header_line header_line)\<close>
          using bad Cons step_facts(3) by (auto simp: es_pending_header_rejected_def)
        have shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close> using st_buffer outcome(2) by simp
        from es_header_loop_on_prefix[of first_line later_lines st1 future tail \<open>length prefix_rest + 1\<close> variant config]
        have \<open>(\<exists>st2 exception. netty_read_headers_loop variant config (length prefix_rest + 1) st1 first_line = (st2, Netty_headers_throws exception) \<and>
            es_message_line st2 = es_message_line st1) \<or>
          (\<exists>st2 remaining_lines. netty_read_headers_loop variant config (length prefix_rest + 1) st1 first_line = (st2, Netty_headers_incomplete) \<and>
            es_message_line st2 = es_message_line st1 \<and> netty_ds_state st2 = netty_ds_state st1 \<and> 10 \<notin> set (netty_ds_buffer st2) \<and>
            length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st) \<and> es_header_phase_inv st2 future remaining_lines tail)\<close>
          using first_ok future outcome(2) bad1 Cons shrink by (auto intro: order_trans)
        then show ?thesis
          using step outcome step_facts by (auto simp: netty_read_headers_def)
      qed
    qed
  qed
qed

section \<open>4. One call of @{const netty_decode} in the header phase\<close>

text \<open>
  @{text es_read_header_phase} is the state of the decoder once the request line has been parsed (@{verbatim \<open>currentState = READ_HEADER\<close>}, the message is the request line with a version that
  the response can render, AF-06) and the invariant of the header phase holds. One call of @{const netty_decode} emits a failed head (the buffer is emptied, @{const es_failed_head_emitted}) or
  returns no object and leaves a state of the same phase whose buffer has no LF.
\<close>

definition es_read_header_phase :: \<open>netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_read_header_phase st future ls tail =
    (netty_ds_state st = Netty_read_header \<and> (\<exists>parsed_line. es_message_line st = Some parsed_line \<and> es_answerable_version parsed_line) \<and>
     es_header_phase_inv st future ls tail)\<close>

lemma es_decode_in_header_phase:
  assumes \<open>es_read_header_phase st future ls tail\<close>
  shows \<open>es_failed_head_emitted (netty_decode variant config st) \<or>
    (\<exists>st1 remaining_lines. netty_decode variant config st = (st1, []) \<and> es_read_header_phase st1 future remaining_lines tail \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
proof -
  from assms obtain parsed_line where state: \<open>netty_ds_state st = Netty_read_header\<close> and message: \<open>es_message_line st = Some parsed_line\<close>
    and answerable: \<open>es_answerable_version parsed_line\<close> and inv: \<open>es_header_phase_inv st future ls tail\<close> by (auto simp: es_read_header_phase_def)
  from es_read_headers_on_prefix[OF inv, of variant config]
  show ?thesis
  proof (elim disjE exE conjE)
    fix st1 exception
    assume throws: \<open>netty_read_headers variant config st = (st1, Netty_headers_throws exception)\<close> and kept: \<open>es_message_line st1 = es_message_line st\<close>
    have \<open>es_failed_head_emitted (netty_invalid_message st1 exception)\<close>
      using kept message answerable by (intro es_invalid_message_emitted) (auto simp: es_message_line_def)
    then show ?thesis using throws state by (intro disjI1) (simp add: netty_decode_def netty_decode_read_header_def)
  next
    fix st1 remaining_lines
    assume waits: \<open>netty_read_headers variant config st = (st1, Netty_headers_incomplete)\<close> and kept: \<open>es_message_line st1 = es_message_line st\<close>
      \<open>netty_ds_state st1 = netty_ds_state st\<close> \<open>10 \<notin> set (netty_ds_buffer st1)\<close> \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
      \<open>es_header_phase_inv st1 future remaining_lines tail\<close>
    then show ?thesis
      using state message answerable by (intro disjI2 exI[of _ st1] exI[of _ remaining_lines])
        (auto simp: netty_decode_def netty_decode_read_header_def es_read_header_phase_def)
  qed
qed

section \<open>5. The request-line stage on a prefix of the stream\<close>

text \<open>
  The request-line stage reads a prefix of the request line, which does not start with CR or LF. Its line parser either throws, or behaves as the header parser on the same buffer
  (the leading CRLFs of the skip state are absent, and the strict check passes on the first byte), which waits when the buffer has no LF.
\<close>

lemma es_header_parser_parse_no_line_feed:
  assumes \<open>10 \<notin> set buffer\<close>
  shows \<open>(\<exists>exception. netty_pr_outcome (netty_header_parser_parse new_exception parser buffer strict_crlf_check) = Netty_parse_throws exception) \<or>
    (netty_pr_outcome (netty_header_parser_parse new_exception parser buffer strict_crlf_check) = Netty_parse_incomplete \<and>
     netty_pr_remaining (netty_header_parser_parse new_exception parser buffer strict_crlf_check) = buffer \<and>
     netty_pr_parser (netty_header_parser_parse new_exception parser buffer strict_crlf_check) = parser)\<close>
proof -
  have \<open>netty_buffer_index_of buffer 0 to_index 10 = None\<close> for to_index
    using assms by (auto simp: netty_buffer_index_of_def netty_first_index_def dest: in_set_takeD)
  then show ?thesis
    by (auto simp: netty_header_parser_parse_def Let_def split: if_split_asm)
qed

lemma es_line_parser_parse_nonblank:
  assumes \<open>buffer \<noteq> []\<close> \<open>hd buffer \<noteq> 13\<close> \<open>hd buffer \<noteq> 10\<close> \<open>0 < netty_hp_max_length parser\<close>
  shows \<open>(\<exists>exception. netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))) = Netty_parse_throws exception) \<or>
    (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception)) =
       netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) buffer (Some strict_exception) \<and>
     \<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception)))\<close>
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
    show ?thesis
    proof (cases \<open>netty_character_is_iso_control (first_byte mod 256)\<close>)
      case True
      with first buffer \<open>skipping\<close> show ?thesis by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
    next
      case False
      with first buffer \<open>skipping\<close> show ?thesis by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
    qed
  qed
qed

lemma es_initial_parse_summary:
  assumes \<open>buffer @ future = line @ 13 # 10 # rest\<close> \<open>buffer \<noteq> []\<close> \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close>
    \<open>0 < netty_hp_max_length parser\<close>
  shows \<open>(\<exists>exception. netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))) = Netty_parse_throws exception) \<or>
    (netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))) = Netty_parse_incomplete \<and>
     netty_pr_remaining (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))) = buffer \<and>
     netty_hp_max_length (netty_pr_parser (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception)))) = netty_hp_max_length parser \<and>
     \<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception)) \<and> 10 \<notin> set buffer) \<or>
    (\<exists>buffer_rest. buffer = line @ 13 # 10 # buffer_rest \<and> buffer_rest @ future = rest \<and>
       netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))) = Netty_parse_line line \<and>
       netty_pr_remaining (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))) = buffer_rest \<and>
       \<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception)))\<close>
proof -
  have first: \<open>hd buffer = hd line\<close>
    using assms(1,2,3) by (cases buffer; cases line) auto
  have not_cr: \<open>hd buffer \<noteq> 13\<close> and not_lf: \<open>hd buffer \<noteq> 10\<close> using first assms(4,5) by simp_all
  note nonblank = es_line_parser_parse_nonblank[OF assms(2) not_cr not_lf assms(7), of skipping strict_exception]
  show ?thesis
  proof (cases \<open>\<exists>exception. netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception))) = Netty_parse_throws exception\<close>)
    case True
    then show ?thesis by blast
  next
    case False
    with nonblank have same: \<open>netty_lpr_parse (netty_line_parser_parse parser skipping buffer (Some strict_exception)) =
      netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) buffer (Some strict_exception)\<close>
      and not_skipping: \<open>\<not> netty_lpr_skipping (netty_line_parser_parse parser skipping buffer (Some strict_exception))\<close> by blast+
    from es_prefix_of_line[OF assms(6) assms(1)]
    show ?thesis
    proof (elim disjE exE conjE)
      assume no_lf: \<open>10 \<notin> set buffer\<close>
      note no_lf_parse = es_header_parser_parse_no_line_feed[OF no_lf, of netty_line_parser_new_exception \<open>netty_header_parser_reset parser\<close> \<open>Some strict_exception\<close>]
      show ?thesis using no_lf_parse False same not_skipping no_lf by (auto simp: netty_header_parser_reset_def)
    next
      fix buffer_rest
      assume buffer: \<open>buffer = line @ 13 # 10 # buffer_rest\<close> and rest: \<open>buffer_rest @ future = rest\<close>
      note crlf = es_header_parser_parse_crlf_line[OF assms(6), where rest = buffer_rest and new_exception = netty_line_parser_new_exception
        and parser = \<open>netty_header_parser_reset parser\<close> and strict_crlf_check = \<open>Some strict_exception\<close>]
      show ?thesis using crlf False same not_skipping buffer rest by auto
    qed
  qed
qed

text \<open>
  @{text es_initial_phase} is the state of a decoder that is still reading the request line of a clean head with a bad header line: skipping or reading the initial line, no message, a line
  parser with a positive limit, and the not yet consumed stream (@{text \<open>buffer @ future\<close>}) is the request line (which does not start with CR or LF and has no LF), CRLF, the header block and the empty line.
\<close>

definition es_initial_phase :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_initial_phase variant st future line block tail =
    ((netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial) \<and> netty_ds_message st = None \<and>
     netty_ds_buffer st @ future = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail) \<and>
     line \<noteq> [] \<and> hd line \<noteq> 13 \<and> hd line \<noteq> 10 \<and> 10 \<notin> set line \<and> 0 < netty_hp_max_length (netty_ds_line_parser st) \<and>
     (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and> block \<noteq> [] \<and> es_head_defect variant line block)\<close>

lemma es_read_initial_on_prefix:
  assumes \<open>es_initial_phase variant st future line block tail\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_initial_stage_failed (netty_decode_read_initial variant config st) \<or>
    (\<exists>st1. netty_decode_read_initial variant config st = Netty_decode_done st1 [] \<and> es_initial_phase variant st1 future line block tail \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)) \<or>
    (\<exists>st1 parsed_line. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 [] \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> netty_ds_buffer st1 @ future = es_encode_header_lines block @ 13 # 10 # tail \<and>
       netty_ds_message st1 = Some (netty_new_request parsed_line) \<and> netty_ds_state st1 = Netty_read_header \<and> es_answerable_version parsed_line \<and>
       (\<exists>header_line \<in> set block. es_bad_header_line header_line))\<close>
proof -
  from assms(1) have state: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> and message: \<open>netty_ds_message st = None\<close>
    and stream: \<open>netty_ds_buffer st @ future = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail)\<close>
    and line: \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close> and limit: \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close>
    by (simp_all add: es_initial_phase_def)
  show ?thesis
  proof (cases \<open>netty_ds_buffer st = []\<close>)
    case True
    have \<open>netty_decode_read_initial variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) []\<close>
      using True by (simp add: netty_decode_read_initial_def netty_leading_crlf_rejected_assumed_fix_af_20_def netty_line_parser_parse_def Let_def)
    then show ?thesis
      using assms(1) True by (intro disjI2 disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>\<close>])
        (simp add: es_initial_phase_def netty_header_parser_reset_def)
  next
    case False
    note summary = es_initial_parse_summary[OF stream False line limit, of \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> strict_exception]
    have not_af20: \<open>\<not> netty_leading_crlf_rejected_assumed_fix_af_20 variant st\<close>
      using stream False line state by (cases \<open>netty_ds_buffer st\<close>; cases line) (auto simp: netty_leading_crlf_rejected_assumed_fix_af_20_def)
    from state consider (skipping) \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> | (reading) \<open>netty_ds_state st = Netty_read_initial\<close> by blast
    then show ?thesis
    proof cases
      case skipping
      note state_eq = skipping
      note summary = es_initial_parse_summary[OF stream False line limit, of True strict_exception]
      let ?parsed = \<open>netty_line_parser_parse (netty_ds_line_parser st) True (netty_ds_buffer st) (Some strict_exception)\<close>
      from summary show ?thesis
      proof (elim disjE exE conjE)
        fix exception
        assume throws: \<open>netty_pr_outcome (netty_lpr_parse ?parsed) = Netty_parse_throws exception\<close>
        show ?thesis
          apply (intro disjI1)
          apply (unfold es_initial_stage_failed_def)
          apply (rule exI, rule exI, rule conjI)
          apply (simp add: netty_decode_read_initial_def not_af20 Let_def state_eq assms(2) message throws)
          apply (simp add: message)
          done
      next
        assume waits: \<open>netty_pr_outcome (netty_lpr_parse ?parsed) = Netty_parse_incomplete\<close> \<open>netty_pr_remaining (netty_lpr_parse ?parsed) = netty_ds_buffer st\<close>
          \<open>netty_hp_max_length (netty_pr_parser (netty_lpr_parse ?parsed)) = netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>\<not> netty_lpr_skipping ?parsed\<close>
          \<open>10 \<notin> set (netty_ds_buffer st)\<close>
        show ?thesis
          apply (rule disjI2, rule disjI1)
          apply (rule exI, rule conjI)
           apply (simp add: netty_decode_read_initial_def not_af20 Let_def state_eq assms(2) waits)
          apply (rule conjI)
           apply (simp add: es_initial_phase_def state_eq message waits assms(1)[unfolded es_initial_phase_def])
          apply (simp add: waits)
          done
      next
        fix buffer_rest
        assume buffer_eq: \<open>netty_ds_buffer st = line @ 13 # 10 # buffer_rest\<close> and rest_eq: \<open>buffer_rest @ future = es_encode_header_lines block @ 13 # 10 # tail\<close>
          and complete: \<open>netty_pr_outcome (netty_lpr_parse ?parsed) = Netty_parse_line line\<close> \<open>netty_pr_remaining (netty_lpr_parse ?parsed) = buffer_rest\<close>
          \<open>\<not> netty_lpr_skipping ?parsed\<close>
        show ?thesis
        proof (cases \<open>netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line\<close>)
          case True
          show ?thesis
            apply (intro disjI1)
            apply (unfold es_initial_stage_failed_def)
            apply (rule exI, rule exI, rule conjI)
            apply (simp add: netty_decode_read_initial_def not_af20 Let_def state_eq assms(2) message complete True)
            apply (simp add: message)
            done
        next
          case shape: False
          have shape_if: \<open>\<And>A B :: netty_decode_outcome. (if netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line then A else B) = B\<close>
            by (rule if_not_P) (rule shape)
          show ?thesis
        proof (cases \<open>netty_split_initial_line netty_is_decoding_request line\<close>)
          case (Netty_throws exception)
          show ?thesis
            apply (intro disjI1)
            apply (unfold es_initial_stage_failed_def)
            apply (rule exI, rule exI, rule conjI)
            apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete Netty_throws)
            apply (simp add: message)
            done
        next
          case (Netty_returns initial_line)
          show ?thesis
          proof (cases \<open>netty_request_decoder_create_message variant initial_line\<close>)
            case (Netty_throws exception)
            show ?thesis
              apply (intro disjI1)
              apply (unfold es_initial_stage_failed_def)
              apply (rule exI, rule exI, rule conjI)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete Netty_returns Netty_throws)
              apply (simp add: message)
              done
          next
            case (Netty_returns created_line)
            note split_returns = \<open>netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line\<close>
            note answerable = es_create_message_answerable[OF assms(3) Netty_returns]
            have len: \<open>length buffer_rest \<le> length (netty_ds_buffer st)\<close> using buffer_eq by simp
            from assms(1) have \<open>es_head_defect variant line block\<close> by (simp add: es_initial_phase_def)
            then have bad: \<open>\<exists>header_line \<in> set block. es_bad_header_line header_line\<close>
              using split_returns Netty_returns by (auto simp: es_head_defect_def es_bad_request_line_def)
            show ?thesis
              apply (rule disjI2, rule disjI2)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete rest_eq split_returns Netty_returns answerable len)
              apply (rule exI[of _ created_line])
              apply (simp add: answerable bad)
              done
          qed
        qed
        qed
      qed
    next
      case reading
      note state_eq = reading
      note summary = es_initial_parse_summary[OF stream False line limit, of False strict_exception]
      let ?parsed = \<open>netty_line_parser_parse (netty_ds_line_parser st) False (netty_ds_buffer st) (Some strict_exception)\<close>
      from summary show ?thesis
      proof (elim disjE exE conjE)
        fix exception
        assume throws: \<open>netty_pr_outcome (netty_lpr_parse ?parsed) = Netty_parse_throws exception\<close>
        show ?thesis
          apply (intro disjI1)
          apply (unfold es_initial_stage_failed_def)
          apply (rule exI, rule exI, rule conjI)
          apply (simp add: netty_decode_read_initial_def not_af20 Let_def state_eq assms(2) message throws)
          apply (simp add: message)
          done
      next
        assume waits: \<open>netty_pr_outcome (netty_lpr_parse ?parsed) = Netty_parse_incomplete\<close> \<open>netty_pr_remaining (netty_lpr_parse ?parsed) = netty_ds_buffer st\<close>
          \<open>netty_hp_max_length (netty_pr_parser (netty_lpr_parse ?parsed)) = netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>\<not> netty_lpr_skipping ?parsed\<close>
          \<open>10 \<notin> set (netty_ds_buffer st)\<close>
        show ?thesis
          apply (rule disjI2, rule disjI1)
          apply (rule exI, rule conjI)
           apply (simp add: netty_decode_read_initial_def not_af20 Let_def state_eq assms(2) waits)
          apply (rule conjI)
           apply (simp add: es_initial_phase_def state_eq message waits assms(1)[unfolded es_initial_phase_def])
          apply (simp add: waits)
          done
      next
        fix buffer_rest
        assume buffer_eq: \<open>netty_ds_buffer st = line @ 13 # 10 # buffer_rest\<close> and rest_eq: \<open>buffer_rest @ future = es_encode_header_lines block @ 13 # 10 # tail\<close>
          and complete: \<open>netty_pr_outcome (netty_lpr_parse ?parsed) = Netty_parse_line line\<close> \<open>netty_pr_remaining (netty_lpr_parse ?parsed) = buffer_rest\<close>
          \<open>\<not> netty_lpr_skipping ?parsed\<close>
        show ?thesis
        proof (cases \<open>netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line\<close>)
          case True
          show ?thesis
            apply (intro disjI1)
            apply (unfold es_initial_stage_failed_def)
            apply (rule exI, rule exI, rule conjI)
            apply (simp add: netty_decode_read_initial_def not_af20 Let_def state_eq assms(2) message complete True)
            apply (simp add: message)
            done
        next
          case shape: False
          have shape_if: \<open>\<And>A B :: netty_decode_outcome. (if netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line then A else B) = B\<close>
            by (rule if_not_P) (rule shape)
          show ?thesis
        proof (cases \<open>netty_split_initial_line netty_is_decoding_request line\<close>)
          case (Netty_throws exception)
          show ?thesis
            apply (intro disjI1)
            apply (unfold es_initial_stage_failed_def)
            apply (rule exI, rule exI, rule conjI)
            apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete Netty_throws)
            apply (simp add: message)
            done
        next
          case (Netty_returns initial_line)
          show ?thesis
          proof (cases \<open>netty_request_decoder_create_message variant initial_line\<close>)
            case (Netty_throws exception)
            show ?thesis
              apply (intro disjI1)
              apply (unfold es_initial_stage_failed_def)
              apply (rule exI, rule exI, rule conjI)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete Netty_returns Netty_throws)
              apply (simp add: message)
              done
          next
            case (Netty_returns created_line)
            note split_returns = \<open>netty_split_initial_line netty_is_decoding_request line = Netty_returns initial_line\<close>
            note answerable = es_create_message_answerable[OF assms(3) Netty_returns]
            have len: \<open>length buffer_rest \<le> length (netty_ds_buffer st)\<close> using buffer_eq by simp
            from assms(1) have \<open>es_head_defect variant line block\<close> by (simp add: es_initial_phase_def)
            then have bad: \<open>\<exists>header_line \<in> set block. es_bad_header_line header_line\<close>
              using split_returns Netty_returns by (auto simp: es_head_defect_def es_bad_request_line_def)
            show ?thesis
              apply (rule disjI2, rule disjI2)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete rest_eq split_returns Netty_returns answerable len)
              apply (rule exI[of _ created_line])
              apply (simp add: answerable bad)
              done
          qed
        qed
        qed
      qed
    qed
  qed
qed

section \<open>6. The decoder in the head phase, call by call and read by read\<close>

text \<open>
  \<^bold>\<open>The head phase.\<close> Before the head of the request has been answered the decoder is in one of the two phases of Sections 4 and 5: reading the request line (@{const es_initial_phase}) or reading the
  header lines (@{const es_read_header_phase}). @{text es_head_phase} is their disjunction. One call of @{const netty_decode} either emits a failed head or stays in the head phase without
  producing an object (and then the buffer has no LF and has not grown). Because every call does so, the loop of @{const netty_call_decode_loop} (which runs until the buffer stops shrinking),
  and the sequence of reads that cut the stream anywhere, do too. Since the stream contains an LF the decoder cannot stay in the head phase for ever: it emits the failed head.
\<close>

definition es_head_phase :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_head_phase variant st future line block tail =
    (es_initial_phase variant st future line block tail \<or> (\<exists>remaining_lines. es_read_header_phase st future remaining_lines tail))\<close>

lemma es_head_phase_stream_has_line_feed:
  assumes \<open>es_head_phase variant st future line block tail\<close>
  shows \<open>10 \<in> set (netty_ds_buffer st @ future)\<close>
proof -
  from assms have \<open>netty_ds_buffer st @ future = line @ 13 # 10 # (es_encode_header_lines block @ 13 # 10 # tail) \<or>
    (\<exists>ls. netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail)\<close>
    by (auto simp: es_head_phase_def es_initial_phase_def es_read_header_phase_def es_header_phase_inv_def)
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

lemma es_head_phase_after_read:
  assumes \<open>es_head_phase variant st future line block tail\<close> \<open>future = new_bytes @ future'\<close>
  shows \<open>es_head_phase variant (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ new_bytes \<rparr>) future' line block tail\<close>
  using assms
  by (auto simp: es_head_phase_def es_initial_phase_def es_read_header_phase_def es_header_phase_inv_def es_pending_header_rejected_def es_message_line_def)

lemma es_decode_in_head_phase:
  assumes \<open>es_head_phase variant st future line block tail\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_failed_head_emitted (netty_decode variant config st) \<or>
    (\<exists>st1. netty_decode variant config st = (st1, []) \<and> es_head_phase variant st1 future line block tail \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
proof (cases \<open>es_initial_phase variant st future line block tail\<close>)
  case True
  from es_read_initial_on_prefix[OF True assms(2,3)]
  show ?thesis
  proof (elim disjE exE conjE)
    assume \<open>es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
    then obtain st1 exception where failed: \<open>netty_decode_read_initial variant config st = netty_decode_failed (netty_invalid_message st1 exception)\<close>
      and \<open>netty_ds_message st1 = None\<close> by (auto simp: es_initial_stage_failed_def)
    moreover from True have \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> by (simp add: es_initial_phase_def)
    ultimately show ?thesis
      using es_invalid_message_emitted[of st1 exception] by (intro disjI1) (auto simp: netty_decode_def netty_decode_then_def netty_decode_failed_def)
  next
    fix st1
    assume finished: \<open>netty_decode_read_initial variant config st = Netty_decode_done st1 []\<close> \<open>es_initial_phase variant st1 future line block tail\<close> \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
      \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
    moreover from True have \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> by (simp add: es_initial_phase_def)
    ultimately show ?thesis by (intro disjI2 exI[of _ st1]) (auto simp: netty_decode_def netty_decode_then_def es_head_phase_def)
  next
    fix st1 parsed_line
    assume falls: \<open>netty_decode_read_initial variant config st = Netty_decode_falls_through st1 []\<close> and shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
      and stream: \<open>netty_ds_buffer st1 @ future = es_encode_header_lines block @ 13 # 10 # tail\<close>
      and message: \<open>netty_ds_message st1 = Some (netty_new_request parsed_line)\<close> and state1: \<open>netty_ds_state st1 = Netty_read_header\<close>
      and answerable: \<open>es_answerable_version parsed_line\<close> and bad: \<open>\<exists>header_line \<in> set block. es_bad_header_line header_line\<close>
    from True have source: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
      and facts: \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
      by (simp_all add: es_initial_phase_def)
    have phase: \<open>es_read_header_phase st1 future block tail\<close>
      using state1 message answerable stream facts bad
      by (auto simp: es_read_header_phase_def es_header_phase_inv_def es_message_line_def netty_new_request_def)
    from es_decode_in_header_phase[OF phase, of variant config]
    show ?thesis
    proof (elim disjE exE conjE)
      assume \<open>es_failed_head_emitted (netty_decode variant config st1)\<close>
      then show ?thesis using falls source by (intro disjI1) (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def state1)
    next
      fix st2 remaining_lines
      assume \<open>netty_decode variant config st1 = (st2, [])\<close> \<open>es_read_header_phase st2 future remaining_lines tail\<close> \<open>10 \<notin> set (netty_ds_buffer st2)\<close>
        \<open>length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st1)\<close>
      then show ?thesis
        using falls source shrink
        by (intro disjI2 exI[of _ st2])
          (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def state1 es_head_phase_def elim: order_trans)
    qed
  qed
next
  case False
  with assms(1) obtain remaining_lines where \<open>es_read_header_phase st future remaining_lines tail\<close> by (auto simp: es_head_phase_def)
  from es_decode_in_header_phase[OF this, of variant config]
  show ?thesis
    using False by (auto simp: es_head_phase_def)
qed

lemma es_call_decode_loop_of_empty_buffer: \<open>netty_ds_buffer st = [] \<Longrightarrow> netty_call_decode_loop variant config fuel st = (st, [])\<close>
  by (cases fuel) simp_all

lemma es_call_decode_loop_in_head_phase:
  assumes \<open>es_head_phase variant st future line block tail\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
    \<open>length (netty_ds_buffer st) < fuel\<close>
  shows \<open>es_failed_head_emitted (netty_call_decode_loop variant config fuel st) \<or>
    (\<exists>st1. netty_call_decode_loop variant config fuel st = (st1, []) \<and> es_head_phase variant st1 future line block tail \<and> 10 \<notin> set (netty_ds_buffer st1))\<close>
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
    from es_decode_in_head_phase[OF Suc.prems(1,2,3)]
    show ?thesis
    proof (elim disjE exE conjE)
      assume emitted: \<open>es_failed_head_emitted (netty_decode variant config st)\<close>
      obtain st1 out where decoded: \<open>netty_decode variant config st = (st1, out)\<close> by (cases \<open>netty_decode variant config st\<close>)
      with emitted have \<open>es_failed_head_emitted (st1, out)\<close> \<open>netty_ds_buffer st1 = []\<close> by (auto simp: es_failed_head_emitted_def)
      then show ?thesis using False decoded by (intro disjI1) (simp add: es_call_decode_loop_of_empty_buffer)
    next
      fix st1
      assume decoded: \<open>netty_decode variant config st = (st1, [])\<close> and phase: \<open>es_head_phase variant st1 future line block tail\<close> and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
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

lemma es_read_all_in_head_phase:
  assumes \<open>es_head_phase variant st (netty_bytes_of_string (concat segments)) line block tail\<close> \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>\<exists>obj rest. snd (netty_channel_read_all variant config segments st) = obj # rest \<and> es_object_answerable_failed_head obj\<close>
  using assms
proof (induction segments arbitrary: st)
  case Nil
  from es_head_phase_stream_has_line_feed[OF Nil.prems(1)] Nil.prems(2)
  show ?case by (simp add: netty_bytes_of_string_def)
next
  case (Cons segment segments)
  let ?st = \<open>st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string segment \<rparr>\<close>
  have phase: \<open>es_head_phase variant ?st (netty_bytes_of_string (concat segments)) line block tail\<close>
    by (rule es_head_phase_after_read[OF Cons.prems(1)]) (simp add: netty_bytes_of_string_def)
  have fuel: \<open>length (netty_ds_buffer ?st) < length (netty_ds_buffer ?st) + 1\<close> by simp
  from es_call_decode_loop_in_head_phase[OF phase Cons.prems(3,4) fuel]
  show ?case
  proof (elim disjE exE conjE)
    assume emitted: \<open>es_failed_head_emitted (netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st)\<close>
    then obtain st1 out request exception where \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, out)\<close>
      \<open>out = [Netty_http_request_object request]\<close> \<open>netty_req_result request = Netty_decoder_failure exception\<close> \<open>es_answerable_version (netty_req_line request)\<close>
      by (cases \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st\<close>) (auto simp: es_failed_head_emitted_def)
    then show ?thesis
      by (auto simp: netty_channel_read_def netty_call_decode_def es_object_answerable_failed_head_def es_is_failed_head_def es_answerable_version_def
          split: prod.splits)
  next
    fix st1
    assume loop: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, [])\<close> and phase1: \<open>es_head_phase variant st1 (netty_bytes_of_string (concat segments)) line block tail\<close>
      and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
    from Cons.IH[OF phase1 no_lf Cons.prems(3,4)] show ?thesis
      using loop by (auto simp: netty_channel_read_def netty_call_decode_def split: prod.splits)
  qed
qed

section \<open>7. The decoder fails the first head of a clean head with a bad header line, however the stream is cut\<close>

text \<open>
  The segmentation-independent form of @{thm es_decoder_reads_first_head_of_clean_bad_head}: for \<^emph>\<open>every\<close> cutting of the stream into reads the first object that the decoder emits is a failed head that the
  response can render. No limit needs to be assumed (a limit only turns a read into a failure, Section 1) and neither does the absence of leading empty content: the scope of the clean head
  (no leading CR or LF) already entails it.
\<close>

theorem es_decoder_fails_first_head_of_clean_defective_head:
  assumes \<open>es_bridge_scope config\<close> \<open>es_clean_head raw first_line header_block tail\<close>
    \<open>es_head_defect (es_mc_decoder_variant config) (netty_bytes_of_string first_line) (map netty_bytes_of_string header_block)\<close>
  shows \<open>es_decoder_fails_first_head config raw\<close>
proof -
  from assms(1) have strict: \<open>netty_default_strict_crlf_check (es_mc_decoder_config config) = Some Invalid_line_separator_exception\<close>
    and fixed: \<open>netty_fix_http_version (es_mc_decoder_variant config)\<close> and positive: \<open>0 < netty_config_max_initial_line_length (es_mc_decoder_config config)\<close>
    by (simp_all add: es_bridge_scope_def netty_default_strict_crlf_check_def)
  from assms(2) have clean: \<open>first_line \<noteq> []\<close> \<open>hd first_line \<noteq> cr_octet\<close> \<open>hd first_line \<noteq> lf_octet\<close> \<open>lf_octet \<notin> set first_line\<close> \<open>header_block \<noteq> []\<close>
    \<open>\<forall>header_line \<in> set header_block. header_line \<noteq> [] \<and> lf_octet \<notin> set header_line\<close> by (simp_all add: es_clean_head_def)
  have \<open>raw \<noteq> []\<close> using clean(1) assms(2) by (auto simp: es_clean_head_def)
  moreover have \<open>\<exists>obj rest. snd (es_decoder_reads config pieces) = obj # rest \<and> es_object_answerable_failed_head obj\<close> if pieces: \<open>concat pieces = raw\<close> for pieces
  proof -
    let ?initial = \<open>netty_initial_decoder_state (es_mc_decoder_config config)\<close>
    have phase: \<open>es_head_phase (es_mc_decoder_variant config) ?initial (netty_bytes_of_string (concat pieces)) (netty_bytes_of_string first_line) (map netty_bytes_of_string header_block)
        (netty_bytes_of_string tail)\<close>
      unfolding es_head_phase_def es_initial_phase_def
      using es_bytes_of_clean_head[OF assms(2)] pieces clean positive assms(3)
      by (auto simp: netty_initial_decoder_state_def netty_bytes_of_string_def hd_map es_netty_byte_cr es_netty_byte_lf)
    show ?thesis
      using es_read_all_in_head_phase[OF phase _ strict fixed] by (simp add: es_decoder_reads_def netty_initial_decoder_state_def)
  qed
  ultimately show ?thesis by (simp add: es_decoder_fails_first_head_def)
qed

text \<open>The header-line form: a bad header line makes the head defective.\<close>

theorem es_decoder_fails_first_head_of_clean_bad_head:
  assumes \<open>es_bridge_scope config\<close> \<open>es_clean_head raw first_line header_block tail\<close>
    \<open>\<exists>header_line \<in> set header_block. es_bad_header_line (netty_bytes_of_string header_line)\<close>
  shows \<open>es_decoder_fails_first_head config raw\<close>
  using assms(3) by (intro es_decoder_fails_first_head_of_clean_defective_head[OF assms(1,2)]) (auto simp: es_head_defect_def)

section \<open>8. Row R9112-5.1-01 without the transfer hypotheses\<close>

text \<open>
  @{text es_c1_trace_of_ws_before_colon_row} of the Bridge theory with @{const es_limits_hypothesis} and @{const es_no_leading_empty_content} removed. What remains is the scope:
  the configuration (@{const es_bridge_scope}), the requirement table read without leniency (@{const no_leniency}: the strict-parser policy), the closing origin of the row, and the stream being a clean head with a line that has whitespace before the colon.
\<close>

theorem es_c1_trace_of_ws_before_colon_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_5_1_01\<close> \<open>rq_close rq_R9112_5_1_01 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) first_line header_block tail\<close> \<open>\<exists>header_line \<in> set header_block. ws_before_colon header_line\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof (rule es_c1_trace_of_violated_row[OF assms(1,2)])
  show \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close>
    unfolding es_row_prescribes_rejection_def
    by (rule exI[of _ rq_R9112_5_1_01], rule exI[of _ \<open>Lexical pred_R9112_5_1_01\<close>],
        intro conjI space_before_colon_row_in_table assms(5) es_fires_ws_before_colon_row[OF assms(4,7,8)] assms(6))
      (simp add: rq_R9112_5_1_01_def mkreq_def requirement_template_def)
  from assms(8) have \<open>\<exists>header_line \<in> set header_block. es_bad_header_line (netty_bytes_of_string header_line)\<close>
    using es_ws_before_colon_is_bad_header_line by (auto simp: netty_bytes_of_string_def)
  then show \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
    by (rule es_decoder_fails_first_head_of_clean_bad_head[OF assms(3,7)])
qed

section \<open>9. Row R9110-5.5-04: a NUL or a CR in a field value\<close>

text \<open>
  Row R9110-5.5-04 (@{const pred_R9110_5_5_04}) is violated by a CR, an LF or a NUL in the value part of a header line. In the scope of a clean head (Section 7) there is no LF. The decoder rejects a header
  line with any control character other than HTAB after the colon: @{const netty_split_header} either throws (a leading control character other than SP and HTAB makes @{const netty_find_non_whitespace} throw) or
  puts the character inside the value, and the value validator refuses it (@{thm es_header_line_with_control_value_rejected}). The theorem below is therefore stated once for any such character; the two
  instances (NUL, CR) differ only in the witness. Under the policy ``strict parser'' (@{const no_leniency}) both fire, because no replacement option is taken.

  Scope: the line is not a continuation line, i.e. it does not start with SP or HTAB. A continuation line is trimmed with Java's @{verbatim \<open>String.trim()\<close>} (AF-19), which strips control characters at its ends, so
  such a character can escape the validator; under the assumed fixes AF-22 rejects every continuation line before the trim, but this theory does not yet use that (see Section 10).
\<close>

definition es_control_octet :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>es_control_octet c = ((octet_code c < 32 \<and> octet_code c \<noteq> 9) \<or> octet_code c = 127)\<close>

lemma nul_in_value_row_in_table:
  \<open>(rq_R9110_5_5_04, Lexical pred_R9110_5_5_04) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma es_not_continuation_value_text:
  assumes \<open>c \<in> set (after_colon header_line)\<close> \<open>hd header_line \<noteq> sp_octet\<close> \<open>hd header_line \<noteq> htab_octet\<close>
  shows \<open>field_value_text header_line = after_colon header_line\<close>
proof (cases header_line)
  case Nil
  with assms(1) show ?thesis by (simp add: after_colon_def)
next
  case (Cons h t)
  with assms show ?thesis by (simp add: field_value_text_def starts_ws_def ows_octet_def)
qed

lemma es_fires_nul_in_value_row:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>es_clean_head raw first_line header_block tail\<close>
    \<open>header_line \<in> set header_block\<close> \<open>nul_octet \<in> set (after_colon header_line)\<close>
    \<open>hd header_line \<noteq> sp_octet\<close> \<open>hd header_line \<noteq> htab_octet\<close>
  shows \<open>fires cfg raw (Lexical pred_R9110_5_5_04)\<close>
  using assms(3,4) es_head_lines_of_clean_head[OF assms(2)] es_not_continuation_value_text[OF assms(4,5,6)]
  by (auto simp: assms(1) pred_R9110_5_5_04_def no_leniency_def intro!: bexI[of _ header_line])

lemma es_fires_cr_in_value_row:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>es_clean_head raw first_line header_block tail\<close>
    \<open>header_line \<in> set header_block\<close> \<open>cr_octet \<in> set (after_colon header_line)\<close>
    \<open>hd header_line \<noteq> sp_octet\<close> \<open>hd header_line \<noteq> htab_octet\<close>
  shows \<open>fires cfg raw (Lexical pred_R9110_5_5_04)\<close>
  using assms(3,4) es_head_lines_of_clean_head[OF assms(2)] es_not_continuation_value_text[OF assms(4,5,6)]
  by (auto simp: assms(1) pred_R9110_5_5_04_def no_leniency_def intro!: bexI[of _ header_line])

lemma es_control_after_colon_is_bad_header_line:
  assumes \<open>c \<in> set (after_colon header_line)\<close> \<open>es_control_octet c\<close> \<open>hd header_line \<noteq> sp_octet\<close> \<open>hd header_line \<noteq> htab_octet\<close>
  shows \<open>es_bad_header_line (map netty_byte_of_octet header_line)\<close>
proof -
  let ?name = \<open>takeWhile (\<lambda>c. c \<noteq> colon_octet) header_line\<close>
  let ?tail = \<open>dropWhile (\<lambda>c. c \<noteq> colon_octet) header_line\<close>
  from assms(1) have tail_nonempty: \<open>?tail \<noteq> []\<close> by (cases ?tail) (auto simp: after_colon_def)
  then obtain after where tail: \<open>?tail = colon_octet # after\<close>
  proof -
    have \<open>\<not> (hd ?tail \<noteq> colon_octet)\<close> using tail_nonempty by (rule hd_dropWhile)
    then show ?thesis using tail_nonempty that by (cases ?tail) auto
  qed
  have after_is: \<open>after_colon header_line = after\<close> using tail by (simp add: after_colon_def)
  have split: \<open>header_line = ?name @ colon_octet # after\<close>
    using takeWhile_dropWhile_id[of \<open>\<lambda>c. c \<noteq> colon_octet\<close> header_line] tail by simp
  have no_colon: \<open>colon_octet \<notin> set ?name\<close> by (auto dest: set_takeWhileD)
  have bytes: \<open>map netty_byte_of_octet header_line = map netty_byte_of_octet ?name @ 58 # map netty_byte_of_octet after\<close>
    using split by (metis list.simps(9) map_append es_netty_byte_colon)
  have control_byte: \<open>netty_byte_of_octet c \<in> set (map netty_byte_of_octet after) \<and> es_control_byte (netty_byte_of_octet c)\<close>
  proof -
    have \<open>octet_code c < 256\<close> unfolding octet_code_def by (rule nat_of_char_less_256)
    with assms(2) show ?thesis
      using assms(1) after_is by (auto simp: es_control_octet_def es_control_byte_def netty_byte_of_octet_def)
  qed
  have not_continuation: \<open>\<not> netty_is_continuation_line True (hd (map netty_byte_of_octet header_line))\<close>
    using assms(3,4) split by (cases header_line) (auto simp: netty_is_continuation_line_def es_netty_byte_sp es_netty_byte_htab)
  show ?thesis
    unfolding es_bad_header_line_def
    using bytes no_colon control_byte not_continuation
    by (intro exI[of _ \<open>map netty_byte_of_octet ?name\<close>] exI[of _ \<open>map netty_byte_of_octet after\<close>])
      (auto simp: es_netty_byte_colon)
qed

theorem es_c1_trace_of_control_in_value_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>sel rq_R9110_5_5_04\<close> \<open>rq_close rq_R9110_5_5_04 \<in> closing_origins\<close> \<open>fires cfg (received_bytes trace) (Lexical pred_R9110_5_5_04)\<close>
    \<open>es_clean_head (received_bytes trace) first_line header_block tail\<close>
    \<open>header_line \<in> set header_block\<close> \<open>c \<in> set (after_colon header_line)\<close> \<open>es_control_octet c\<close> \<open>hd header_line \<noteq> sp_octet\<close> \<open>hd header_line \<noteq> htab_octet\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof (rule es_c1_trace_of_violated_row[OF assms(1,2)])
  show \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close>
    unfolding es_row_prescribes_rejection_def
    by (rule exI[of _ rq_R9110_5_5_04], rule exI[of _ \<open>Lexical pred_R9110_5_5_04\<close>],
        intro conjI nul_in_value_row_in_table assms(4,6,5))
      (simp add: rq_R9110_5_5_04_def mkreq_def requirement_template_def enabled_default_def)
  from es_control_after_colon_is_bad_header_line[OF assms(9,10,11,12)] assms(8)
  have \<open>\<exists>header_line \<in> set header_block. es_bad_header_line (netty_bytes_of_string header_line)\<close>
    by (auto simp: netty_bytes_of_string_def)
  then show \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
    by (rule es_decoder_fails_first_head_of_clean_bad_head[OF assms(3,7)])
qed

corollary es_c1_trace_of_nul_in_value_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9110_5_5_04\<close> \<open>rq_close rq_R9110_5_5_04 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) first_line header_block tail\<close>
    \<open>header_line \<in> set header_block\<close> \<open>nul_octet \<in> set (after_colon header_line)\<close> \<open>hd header_line \<noteq> sp_octet\<close> \<open>hd header_line \<noteq> htab_octet\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof -
  have control: \<open>es_control_octet nul_octet\<close> by (simp add: es_control_octet_def octet_code_def)
  show ?thesis
    using assms(1,2,3,5,6) es_fires_nul_in_value_row[OF assms(4,7,8,9,10,11)] assms(7,8,9) control assms(10,11)
    by (rule es_c1_trace_of_control_in_value_row_for_all_segmentations[where sel = sel and closing_origins = closing_origins and cfg = cfg and c = nul_octet])
qed

corollary es_c1_trace_of_cr_in_value_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9110_5_5_04\<close> \<open>rq_close rq_R9110_5_5_04 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) first_line header_block tail\<close>
    \<open>header_line \<in> set header_block\<close> \<open>cr_octet \<in> set (after_colon header_line)\<close> \<open>hd header_line \<noteq> sp_octet\<close> \<open>hd header_line \<noteq> htab_octet\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof -
  have control: \<open>es_control_octet cr_octet\<close> by (simp add: es_control_octet_def octet_code_def)
  show ?thesis
    using assms(1,2,3,5,6) es_fires_cr_in_value_row[OF assms(4,7,8,9,10,11)] assms(7,8,9) control assms(10,11)
    by (rule es_c1_trace_of_control_in_value_row_for_all_segmentations[where sel = sel and closing_origins = closing_origins and cfg = cfg and c = cr_octet])
qed

section \<open>10. Rows that Netty satisfies only by leniency: bare CR (R9112-2.2-04) and obs-fold (R9112-5.2-02)\<close>

text \<open>
  Both rows offer the server a choice (reject, or replace by SP). The target is a \<^emph>\<open>strict\<close> parser, so the choice taken is ``reject'' and the rows are read with @{const no_leniency}, where they fire. As shipped, Netty takes the
  replacement option in the request line (a bare CR separates the words, @{verbatim \<open>isSPLenient\<close>}) and for every continuation line (the continuation branch of @{const netty_append_continuation_line}), so for these
  constructs C1 fails for the as-shipped decoder; the assumed fixes AF-21 (request line: exactly two single SP) and AF-22 (no obs-fold) make the decoder reject them
  (@{const netty_strict_request_line_shape_assumed_fix_af_21}, @{const netty_read_headers_handle_line_checked}; the examples at the end of @{text Netty_Http_Object_Decoder} show the as-shipped and the fixed outcome).

  \<^emph>\<open>Status.\<close> The \<^emph>\<open>trace\<close> theorems for these two rows are not proved yet: a bare CR in a header value is covered by Section 9 (the value validator); a bare CR in the request line and an obs-fold need the head-phase
  invariants of Section 3 to carry the AF-21 shape and the ``a header is pending'' state, which is part of the planned characterisation of the accepted heads (see @{text es_c1_row_exceptions}).

  \<^emph>\<open>Finding (AF-19).\<close> As shipped, the continuation branch trims the line with Java's @{verbatim \<open>String.trim()\<close>}, which deletes every character up to U+0020 at both ends. A NUL or a CR at the start (after the folding
  whitespace) or at the end of a continuation line is therefore neither rejected nor replaced by SP but silently dropped, which violates R9110-5.5-04. AF-22 removes the branch, which makes the finding moot under the fixes.
\<close>

lemma es_continuation_line_drops_nul:
  \<open>netty_append_continuation_line ''a'' [32, 0, 98, 0] = ''a b''\<close>
  \<open>netty_default_value_validator (netty_append_continuation_line ''a'' [32, 0, 98, 0]) = None\<close>
  by (eval)+

end
