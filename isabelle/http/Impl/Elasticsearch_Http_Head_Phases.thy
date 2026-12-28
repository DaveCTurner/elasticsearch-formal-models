theory Elasticsearch_Http_Head_Phases
  imports Elasticsearch_Http_Header_Block_End
begin

section \<open>Overview\<close>

text \<open>
  The decoder in the head phase, for \<^emph>\<open>every\<close> cutting of the stream into reads, with the verdict on the header lines taken from the decoder itself (the validators of
  @{verbatim \<open>DefaultHttpHeadersFactory\<close>}) and not from a hand-picked class of bad lines. This theory re-proves, for the semantic notions of @{text Elasticsearch_Http_Header_Block_End}
  (@{const es_unacceptable_header_line}, @{const es_pending_header_unacceptable}) the segmentation lemmas of @{text Elasticsearch_Http_Conformance_C1_Segmentation}, which were proved for the
  shape-based @{const es_bad_header_line}; that theory stays until the corollaries of @{text Elasticsearch_Http_Head_Characterisation} replace its per-row theorems.

  \<^enum> Section 1, \<^emph>\<open>the header loop\<close> and @{const netty_read_headers}: a prefix of the lines of the block has arrived; the loop throws, or waits with the invariant @{text es_hc_header_phase_inv} intact.
  \<^enum> Section 2, one call of @{const netty_decode} in the header phase (@{text es_hc_read_header_phase}).
  \<^enum> Section 3, \<^emph>\<open>the request-line stage\<close> (@{text es_hc_initial_phase}): the stage fails, waits, or hands over a request line that it accepts; in the last case the defect is in the header block.
  \<^enum> Section 4, \<^emph>\<open>the head phase\<close> (@{text es_hc_head_phase}): one call of @{const netty_decode}, then the loop of calls, then every sequence of reads, emits a failed head.

  \<^bold>\<open>Scope: delimited defects.\<close> The request line is CRLF-terminated; a request-line defect is a line the stage refuses (@{text es_hc_bad_request_line}); a header defect is an unacceptable line of the
  block that is followed by the empty line that ends the block. The empty line forces the validation of a pending header, which is why the decoder fails whatever line is the unacceptable one.
\<close>

definition es_hc_bad_request_line :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hc_bad_request_line variant line =
    ((netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line) \<or> es_bad_request_line variant line)\<close>

definition es_hc_header_defect :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hc_header_defect variant rest =
    (\<exists>block tail. rest = es_encode_header_lines block @ 13 # 10 # tail \<and> (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
       (\<exists>header_line \<in> set block. es_unacceptable_header_line variant header_line))\<close>

lemma es_hc_handle_line_keeps_or_gets_unacceptable:
  assumes \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close>
    \<open>es_pending_header_unacceptable st \<or> (\<exists>header_line \<in> set (line # ls). es_unacceptable_header_line variant header_line)\<close>
  shows \<open>es_pending_header_unacceptable st1 \<or> (\<exists>header_line \<in> set ls. es_unacceptable_header_line variant header_line)\<close>
proof (cases \<open>es_pending_header_unacceptable st\<close>)
  case True
  from assms(1) have ok: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close>
    by (cases rule: netty_read_headers_handle_line_checked_cases[of variant st line]) auto
  from es_handle_line_keeps_unacceptable[OF True ok]
  show ?thesis by simp
next
  case False
  show ?thesis
  proof (cases \<open>es_unacceptable_header_line variant line\<close>)
    case True
    from es_handle_line_checked_unacceptable_line[OF True assms(1)]
    show ?thesis by simp
  next
    case no: False
    with False assms(2) show ?thesis by auto
  qed
qed

section \<open>1. The header loop and @{const netty_read_headers} on a prefix of the head\<close>

definition es_hc_header_phase_inv :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hc_header_phase_inv variant st future ls tail =
    ((\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
     netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail \<and>
     (es_pending_header_unacceptable st \<or> (\<exists>header_line \<in> set ls. es_unacceptable_header_line variant header_line)))\<close>

text \<open>
  \<^bold>\<open>The loop of @{verbatim \<open>readHeaders\<close>} on what has arrived.\<close> The line that has just been returned is handled (@{verbatim \<open>headers.add(name, value)\<close>} of the previous header,
  which throws when its name was rejected), then the parser is asked for the next line. Whatever the cutting of the stream, the loop either throws or stops because the next line is not
  complete (@{const Netty_headers_incomplete}); in the second case the invariant holds again for the remaining lines, the buffer has no LF and the decoder is in the same phase.
  The fuel of the Java loop is the number of bytes in the buffer plus one, which is enough because every line takes at least two bytes.
\<close>

lemma es_hc_header_loop_on_prefix:
  assumes \<open>\<forall>header_line \<in> set (line # ls). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close> \<open>length (netty_ds_buffer st) + 1 \<le> fuel\<close>
    \<open>es_pending_header_unacceptable st \<or> (\<exists>header_line \<in> set (line # ls). es_unacceptable_header_line variant header_line)\<close>
  shows \<open>(\<exists>st1 exception. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_throws exception) \<and>
      es_message_line st1 = es_message_line st) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_incomplete) \<and>
      es_message_line st1 = es_message_line st \<and> netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_hc_header_phase_inv variant st1 future remaining_lines tail)\<close>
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
    have rejected: \<open>es_pending_header_unacceptable st1\<close>
      using es_hc_handle_line_keeps_or_gets_unacceptable[OF ok_checked Nil.prems(4)] by simp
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
        by (elim disjE exE conjE) (auto intro!: exI[of _ \<open>[]\<close>] simp: es_hc_header_phase_inv_def es_encode_header_lines_def)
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
        have rejected2: \<open>es_pending_header_unacceptable st2\<close> using rejected step_facts(3) by (simp add: es_pending_header_unacceptable_def)
        from es_add_pending_header_unacceptable_fails[OF rejected2]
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
    have remaining_bad: \<open>es_pending_header_unacceptable st1 \<or> (\<exists>header_line \<in> set (next_line # rest). es_unacceptable_header_line variant header_line)\<close>
      using es_hc_handle_line_keeps_or_gets_unacceptable[OF ok_checked Cons.prems(4)] by simp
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
          (auto intro!: exI[of _ \<open>next_line # rest\<close>] simp: es_hc_header_phase_inv_def es_encode_header_lines_def)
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
        have bad2: \<open>es_pending_header_unacceptable st2 \<or> (\<exists>header_line \<in> set (next_line # rest). es_unacceptable_header_line variant header_line)\<close>
          using remaining_bad step_facts(3) by (auto simp: es_pending_header_unacceptable_def)
        from Cons.IH[of next_line st2 fuel_left]
        have IH: \<open>(\<exists>st3 exception. netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_throws exception) \<and> es_message_line st3 = es_message_line st2) \<or>
          (\<exists>st3 remaining_lines. netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_incomplete) \<and>
            es_message_line st3 = es_message_line st2 \<and> netty_ds_state st3 = netty_ds_state st2 \<and> 10 \<notin> set (netty_ds_buffer st3) \<and>
            length (netty_ds_buffer st3) \<le> length (netty_ds_buffer st2) \<and> es_hc_header_phase_inv variant st3 future remaining_lines tail)\<close>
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
  call returns without a result, otherwise the loop of the previous section takes over. For a state that satisfies @{const es_hc_header_phase_inv}, whatever the cutting of the stream,
  @{const netty_read_headers} throws or waits, and when it waits the invariant holds again for the remaining lines.
\<close>

lemma es_hc_read_headers_on_prefix:
  assumes \<open>es_hc_header_phase_inv variant st future ls tail\<close>
  shows \<open>(\<exists>st1 exception. netty_read_headers variant config st = (st1, Netty_headers_throws exception) \<and> es_message_line st1 = es_message_line st) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers variant config st = (st1, Netty_headers_incomplete) \<and>
      es_message_line st1 = es_message_line st \<and> netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_hc_header_phase_inv variant st1 future remaining_lines tail)\<close>
proof -
  from assms have lines_ok: \<open>\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    and buffer: \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close>
    and bad: \<open>es_pending_header_unacceptable st \<or> (\<exists>header_line \<in> set ls. es_unacceptable_header_line variant header_line)\<close>
    by (simp_all add: es_hc_header_phase_inv_def)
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
        have rejected: \<open>es_pending_header_unacceptable st1\<close> using bad Nil step_facts(3) by (simp add: es_pending_header_unacceptable_def)
        from es_add_pending_header_unacceptable_fails[OF rejected]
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
        have bad1: \<open>es_pending_header_unacceptable st1 \<or> (\<exists>header_line \<in> set (first_line # later_lines). es_unacceptable_header_line variant header_line)\<close>
          using bad Cons step_facts(3) by (auto simp: es_pending_header_unacceptable_def)
        have shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close> using st_buffer outcome(2) by simp
        from es_hc_header_loop_on_prefix[of first_line later_lines st1 future tail \<open>length prefix_rest + 1\<close> variant config]
        have \<open>(\<exists>st2 exception. netty_read_headers_loop variant config (length prefix_rest + 1) st1 first_line = (st2, Netty_headers_throws exception) \<and>
            es_message_line st2 = es_message_line st1) \<or>
          (\<exists>st2 remaining_lines. netty_read_headers_loop variant config (length prefix_rest + 1) st1 first_line = (st2, Netty_headers_incomplete) \<and>
            es_message_line st2 = es_message_line st1 \<and> netty_ds_state st2 = netty_ds_state st1 \<and> 10 \<notin> set (netty_ds_buffer st2) \<and>
            length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st) \<and> es_hc_header_phase_inv variant st2 future remaining_lines tail)\<close>
          using first_ok future outcome(2) bad1 Cons shrink by (auto intro: order_trans)
        then show ?thesis
          using step outcome step_facts by (auto simp: netty_read_headers_def)
      qed
    qed
  qed
qed

section \<open>4. One call of @{const netty_decode} in the header phase\<close>

text \<open>
  @{text es_hc_read_header_phase} is the state of the decoder once the request line has been parsed (@{verbatim \<open>currentState = READ_HEADER\<close>}, the message is the request line with a version that
  the response can render, AF-06) and the invariant of the header phase holds. One call of @{const netty_decode} emits a failed head (the buffer is emptied, @{const es_failed_head_emitted}) or
  returns no object and leaves a state of the same phase whose buffer has no LF.
\<close>

definition es_hc_read_header_phase :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hc_read_header_phase variant st future ls tail =
    (netty_ds_state st = Netty_read_header \<and> (\<exists>parsed_line. es_message_line st = Some parsed_line \<and> es_answerable_version parsed_line) \<and>
     es_hc_header_phase_inv variant st future ls tail)\<close>

lemma es_hc_decode_in_header_phase:
  assumes \<open>es_hc_read_header_phase variant st future ls tail\<close>
  shows \<open>es_failed_head_emitted (netty_decode variant config st) \<or>
    (\<exists>st1 remaining_lines. netty_decode variant config st = (st1, []) \<and> es_hc_read_header_phase variant st1 future remaining_lines tail \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
proof -
  from assms obtain parsed_line where state: \<open>netty_ds_state st = Netty_read_header\<close> and message: \<open>es_message_line st = Some parsed_line\<close>
    and answerable: \<open>es_answerable_version parsed_line\<close> and inv: \<open>es_hc_header_phase_inv variant st future ls tail\<close> by (auto simp: es_hc_read_header_phase_def)
  from es_hc_read_headers_on_prefix[OF inv, of config]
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
      \<open>es_hc_header_phase_inv variant st1 future remaining_lines tail\<close>
    then show ?thesis
      using state message answerable by (intro disjI2 exI[of _ st1] exI[of _ remaining_lines])
        (auto simp: netty_decode_def netty_decode_read_header_def es_hc_read_header_phase_def)
  qed
qed

section \<open>3. The request-line stage on a prefix of the stream\<close>

text \<open>
  @{text es_hc_initial_phase}: the decoder is still reading the request line, which does not start with CR or LF and has no LF; the stream that has not been consumed is the line, CRLF and
  @{text rest}; and the head is defective: the line is refused by the stage (@{const es_hc_bad_request_line}) or the rest is a header block with an unacceptable line, ended by the empty line.
  The stage fails, waits, or falls through to the header phase; when it falls through the line was not refused, so the defect is in the block.
\<close>

definition es_hc_head_defect :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hc_head_defect variant line rest = (es_hc_bad_request_line variant line \<or> es_hc_header_defect variant rest)\<close>

definition es_hc_initial_phase :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hc_initial_phase variant st future line rest =
    ((netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial) \<and> netty_ds_message st = None \<and>
     netty_ds_buffer st @ future = line @ 13 # 10 # rest \<and>
     line \<noteq> [] \<and> hd line \<noteq> 13 \<and> hd line \<noteq> 10 \<and> 10 \<notin> set line \<and> 0 < netty_hp_max_length (netty_ds_line_parser st) \<and>
     es_hc_head_defect variant line rest)\<close>

lemma es_hc_read_initial_on_prefix:
  assumes \<open>es_hc_initial_phase variant st future line rest\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_initial_stage_failed (netty_decode_read_initial variant config st) \<or>
    (\<exists>st1. netty_decode_read_initial variant config st = Netty_decode_done st1 [] \<and> es_hc_initial_phase variant st1 future line rest \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)) \<or>
    (\<exists>st1 parsed_line. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 [] \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and>
       (\<exists>block tail. netty_ds_buffer st1 @ future = es_encode_header_lines block @ 13 # 10 # tail \<and> (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
          (\<exists>header_line \<in> set block. es_unacceptable_header_line variant header_line)) \<and>
       netty_ds_message st1 = Some (netty_new_request parsed_line) \<and> netty_ds_state st1 = Netty_read_header \<and> es_answerable_version parsed_line)\<close>
proof -
  from assms(1) have state: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> and message: \<open>netty_ds_message st = None\<close>
    and stream: \<open>netty_ds_buffer st @ future = line @ 13 # 10 # rest\<close>
    and line: \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close> and limit: \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close>
    by (simp_all add: es_hc_initial_phase_def)
  show ?thesis
  proof (cases \<open>netty_ds_buffer st = []\<close>)
    case True
    have \<open>netty_decode_read_initial variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) []\<close>
      using True by (simp add: netty_decode_read_initial_def netty_leading_crlf_rejected_assumed_fix_af_20_def netty_line_parser_parse_def Let_def)
    then show ?thesis
      using assms(1) True by (intro disjI2 disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>\<close>])
        (simp add: es_hc_initial_phase_def netty_header_parser_reset_def)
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
           apply (simp add: es_hc_initial_phase_def state_eq message waits assms(1)[unfolded es_hc_initial_phase_def])
          apply (simp add: waits)
          done
      next
        fix buffer_rest
        assume buffer_eq: \<open>netty_ds_buffer st = line @ 13 # 10 # buffer_rest\<close> and rest_eq: \<open>buffer_rest @ future = rest\<close>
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
            from assms(1) have \<open>es_hc_head_defect variant line rest\<close> by (simp add: es_hc_initial_phase_def)
            then have bad: \<open>es_hc_header_defect variant rest\<close>
              using split_returns Netty_returns shape by (auto simp: es_hc_head_defect_def es_hc_bad_request_line_def es_bad_request_line_def)
            then obtain block tail where block: \<open>rest = es_encode_header_lines block @ 13 # 10 # tail\<close> \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
              \<open>\<exists>header_line \<in> set block. es_unacceptable_header_line variant header_line\<close> by (auto simp: es_hc_header_defect_def)
            show ?thesis
              apply (rule disjI2, rule disjI2)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete rest_eq split_returns Netty_returns answerable len)
              apply (insert block answerable)
              apply (auto intro: exI[of _ created_line])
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
           apply (simp add: es_hc_initial_phase_def state_eq message waits assms(1)[unfolded es_hc_initial_phase_def])
          apply (simp add: waits)
          done
      next
        fix buffer_rest
        assume buffer_eq: \<open>netty_ds_buffer st = line @ 13 # 10 # buffer_rest\<close> and rest_eq: \<open>buffer_rest @ future = rest\<close>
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
            from assms(1) have \<open>es_hc_head_defect variant line rest\<close> by (simp add: es_hc_initial_phase_def)
            then have bad: \<open>es_hc_header_defect variant rest\<close>
              using split_returns Netty_returns shape by (auto simp: es_hc_head_defect_def es_hc_bad_request_line_def es_bad_request_line_def)
            then obtain block tail where block: \<open>rest = es_encode_header_lines block @ 13 # 10 # tail\<close> \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
              \<open>\<exists>header_line \<in> set block. es_unacceptable_header_line variant header_line\<close> by (auto simp: es_hc_header_defect_def)
            show ?thesis
              apply (rule disjI2, rule disjI2)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete rest_eq split_returns Netty_returns answerable len)
              apply (insert block answerable)
              apply (auto intro: exI[of _ created_line])
              done
          qed
        qed
        qed
      qed
    qed
  qed
qed
section \<open>4. The decoder in the head phase, call by call and read by read\<close>

text \<open>
  \<^bold>\<open>The head phase.\<close> Before the head of the request has been answered the decoder is in one of the two phases of Sections 4 and 5: reading the request line (@{const es_initial_phase}) or reading the
  header lines (@{const es_hc_read_header_phase}). @{text es_head_phase} is their disjunction. One call of @{const netty_decode} either emits a failed head or stays in the head phase without
  producing an object (and then the buffer has no LF and has not grown). Because every call does so, the loop of @{const netty_call_decode_loop} (which runs until the buffer stops shrinking),
  and the sequence of reads that cut the stream anywhere, do too. Since the stream contains an LF the decoder cannot stay in the head phase for ever: it emits the failed head.
\<close>

definition es_hc_head_phase :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hc_head_phase variant st future line rest =
    (es_hc_initial_phase variant st future line rest \<or> (\<exists>remaining_lines tail. es_hc_read_header_phase variant st future remaining_lines tail))\<close>

lemma es_hc_head_phase_stream_has_line_feed:
  assumes \<open>es_hc_head_phase variant st future line rest\<close>
  shows \<open>10 \<in> set (netty_ds_buffer st @ future)\<close>
proof -
  from assms have \<open>netty_ds_buffer st @ future = line @ 13 # 10 # rest \<or>
    (\<exists>ls tail. netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail)\<close>
    by (auto simp: es_hc_head_phase_def es_hc_initial_phase_def es_hc_read_header_phase_def es_hc_header_phase_inv_def)
  then show ?thesis
  proof (elim disjE exE)
    assume eq: \<open>netty_ds_buffer st @ future = line @ 13 # 10 # rest\<close>
    show ?thesis by (subst eq) simp
  next
    fix ls tail
    assume eq: \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close>
    show ?thesis by (subst eq) simp
  qed
qed

lemma es_hc_head_phase_after_read:
  assumes \<open>es_hc_head_phase variant st future line rest\<close> \<open>future = new_bytes @ future'\<close>
  shows \<open>es_hc_head_phase variant (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ new_bytes \<rparr>) future' line rest\<close>
  using assms
  by (auto simp: es_hc_head_phase_def es_hc_initial_phase_def es_hc_read_header_phase_def es_hc_header_phase_inv_def es_pending_header_unacceptable_def es_message_line_def)

lemma es_hc_decode_in_head_phase:
  assumes \<open>es_hc_head_phase variant st future line rest\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_failed_head_emitted (netty_decode variant config st) \<or>
    (\<exists>st1. netty_decode variant config st = (st1, []) \<and> es_hc_head_phase variant st1 future line rest \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
proof (cases \<open>es_hc_initial_phase variant st future line rest\<close>)
  case True
  from es_hc_read_initial_on_prefix[OF True assms(2,3)]
  show ?thesis
  proof (elim disjE exE conjE)
    assume \<open>es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
    then obtain st1 exception where failed: \<open>netty_decode_read_initial variant config st = netty_decode_failed (netty_invalid_message st1 exception)\<close>
      and \<open>netty_ds_message st1 = None\<close> by (auto simp: es_initial_stage_failed_def)
    moreover from True have \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> by (simp add: es_hc_initial_phase_def)
    ultimately show ?thesis
      using es_invalid_message_emitted[of st1 exception] by (intro disjI1) (auto simp: netty_decode_def netty_decode_then_def netty_decode_failed_def)
  next
    fix st1
    assume finished: \<open>netty_decode_read_initial variant config st = Netty_decode_done st1 []\<close> \<open>es_hc_initial_phase variant st1 future line rest\<close> \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
      \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
    moreover from True have \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> by (simp add: es_hc_initial_phase_def)
    ultimately show ?thesis by (intro disjI2 exI[of _ st1]) (auto simp: netty_decode_def netty_decode_then_def es_hc_head_phase_def)
  next
    fix st1 parsed_line block tail
    assume falls: \<open>netty_decode_read_initial variant config st = Netty_decode_falls_through st1 []\<close> and shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
      and stream: \<open>netty_ds_buffer st1 @ future = es_encode_header_lines block @ 13 # 10 # tail\<close>
      and facts: \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
      and bad: \<open>\<exists>header_line \<in> set block. es_unacceptable_header_line variant header_line\<close>
      and message: \<open>netty_ds_message st1 = Some (netty_new_request parsed_line)\<close> and state1: \<open>netty_ds_state st1 = Netty_read_header\<close>
      and answerable: \<open>es_answerable_version parsed_line\<close>
    from True have source: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
      by (simp add: es_hc_initial_phase_def)
    have phase: \<open>es_hc_read_header_phase variant st1 future block tail\<close>
      using state1 message answerable stream facts bad
      by (auto simp: es_hc_read_header_phase_def es_hc_header_phase_inv_def es_message_line_def netty_new_request_def)
    from es_hc_decode_in_header_phase[OF phase, of config]
    show ?thesis
    proof (elim disjE exE conjE)
      assume \<open>es_failed_head_emitted (netty_decode variant config st1)\<close>
      then show ?thesis using falls source by (intro disjI1) (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def state1)
    next
      fix st2 remaining_lines
      assume \<open>netty_decode variant config st1 = (st2, [])\<close> \<open>es_hc_read_header_phase variant st2 future remaining_lines tail\<close> \<open>10 \<notin> set (netty_ds_buffer st2)\<close>
        \<open>length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st1)\<close>
      then show ?thesis
        using falls source shrink
        by (intro disjI2 exI[of _ st2])
          (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def state1 es_hc_head_phase_def elim: order_trans)
    qed
  qed
next
  case False
  with assms(1) obtain remaining_lines tail where \<open>es_hc_read_header_phase variant st future remaining_lines tail\<close> by (auto simp: es_hc_head_phase_def)
  from es_hc_decode_in_header_phase[OF this, of config]
  show ?thesis
    using False by (auto simp: es_hc_head_phase_def)
qed

lemma es_call_decode_loop_of_empty_buffer: \<open>netty_ds_buffer st = [] \<Longrightarrow> netty_call_decode_loop variant config fuel st = (st, [])\<close>
  by (cases fuel) simp_all

lemma es_hc_call_decode_loop_in_head_phase:
  assumes \<open>es_hc_head_phase variant st future line rest\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
    \<open>length (netty_ds_buffer st) < fuel\<close>
  shows \<open>es_failed_head_emitted (netty_call_decode_loop variant config fuel st) \<or>
    (\<exists>st1. netty_call_decode_loop variant config fuel st = (st1, []) \<and> es_hc_head_phase variant st1 future line rest \<and> 10 \<notin> set (netty_ds_buffer st1))\<close>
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
    from es_hc_decode_in_head_phase[OF Suc.prems(1,2,3)]
    show ?thesis
    proof (elim disjE exE conjE)
      assume emitted: \<open>es_failed_head_emitted (netty_decode variant config st)\<close>
      obtain st1 out where decoded: \<open>netty_decode variant config st = (st1, out)\<close> by (cases \<open>netty_decode variant config st\<close>)
      with emitted have \<open>es_failed_head_emitted (st1, out)\<close> \<open>netty_ds_buffer st1 = []\<close> by (auto simp: es_failed_head_emitted_def)
      then show ?thesis using False decoded by (intro disjI1) (simp add: es_call_decode_loop_of_empty_buffer)
    next
      fix st1
      assume decoded: \<open>netty_decode variant config st = (st1, [])\<close> and phase: \<open>es_hc_head_phase variant st1 future line rest\<close> and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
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

lemma es_hc_read_all_in_head_phase:
  assumes \<open>es_hc_head_phase variant st (netty_bytes_of_string (concat segments)) line rest\<close> \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>\<exists>obj rest. snd (netty_channel_read_all variant config segments st) = obj # rest \<and> es_object_answerable_failed_head obj\<close>
  using assms
proof (induction segments arbitrary: st)
  case Nil
  from es_hc_head_phase_stream_has_line_feed[OF Nil.prems(1)] Nil.prems(2)
  show ?case by (simp add: netty_bytes_of_string_def)
next
  case (Cons segment segments)
  let ?st = \<open>st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string segment \<rparr>\<close>
  have phase: \<open>es_hc_head_phase variant ?st (netty_bytes_of_string (concat segments)) line rest\<close>
    by (rule es_hc_head_phase_after_read[OF Cons.prems(1)]) (simp add: netty_bytes_of_string_def)
  have fuel: \<open>length (netty_ds_buffer ?st) < length (netty_ds_buffer ?st) + 1\<close> by simp
  from es_hc_call_decode_loop_in_head_phase[OF phase Cons.prems(3,4) fuel]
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
    assume loop: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, [])\<close> and phase1: \<open>es_hc_head_phase variant st1 (netty_bytes_of_string (concat segments)) line rest\<close>
      and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
    from Cons.IH[OF phase1 no_lf Cons.prems(3,4)] show ?thesis
      using loop by (auto simp: netty_channel_read_def netty_call_decode_def split: prod.splits)
  qed
qed
end
