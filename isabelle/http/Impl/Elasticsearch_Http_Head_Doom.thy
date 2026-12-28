theory Elasticsearch_Http_Head_Doom
  imports Elasticsearch_Http_Header_Block_End
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>What this theory states.\<close> The decoder in the head phase (request line, then header block), for \<^emph>\<open>every\<close> cutting of the stream into reads, parametrised by a notion of
  \<^emph>\<open>doom\<close>: a predicate @{text D} on the decoder state and the lines of the header block that have not yet been handled, which says "when these lines have been fed through the line handler of
  @{verbatim \<open>readHeaders\<close>} and the block has been ended by the empty line, the decoder fails". The theorems of this theory say that, whatever @{text D} is, as long as it satisfies the four
  assumptions of the locale @{text es_head_doom}, a stream whose head is doomed makes the decoder emit a failed head (an object with a failed decoder result and a version the response can render),
  however the stream is cut into reads.

  \<^bold>\<open>Why a locale.\<close> Two developments share the structure of the argument and differ only in what makes a head doomed: the \<^emph>\<open>head defects\<close> of @{text Elasticsearch_Http_Head_Phases} (a header
  line that the validators of @{verbatim \<open>DefaultHttpHeadersFactory\<close>} refuse) and the \<^emph>\<open>framing defects\<close> of @{text Elasticsearch_Http_Framing_Lift} (a Content-Length or Transfer-Encoding
  that RFC 9112 \<section>6.3 refuses, only visible once the whole block has been accumulated). The assumptions of the locale are the facts about the line handler, the parser step and the end of the block
  that the loop of the Java needs:

  \<^enum> @{text doom_ignores_buffer}: reading more bytes into the buffer does not change the doom.
  \<^enum> @{text handle_keeps_doom}: handling a line without failing keeps the doom for the remaining lines (@{const netty_read_headers_handle_line_checked}).
  \<^enum> @{text parser_keeps_doom}: asking the parser for the next line (@{const netty_header_parser_step}) keeps the doom.
  \<^enum> @{text doom_at_end_fails}: when no line remains, the end of the block (@{const netty_read_headers_finish}) fails, with the request line of the message unchanged.

  \<^bold>\<open>Sections of the theory.\<close> 1: the loop of @{verbatim \<open>readHeaders\<close>} on a prefix; 2: @{const netty_read_headers} on what has arrived; 3: one call of @{const netty_decode} in the header phase; 4: the request-line stage
  (this is the generalisation of the stage lemma of @{text Elasticsearch_Http_Head_Phases}: the request line is arbitrary, the stage fails, waits, or falls through to a \<^emph>\<open>fresh\<close> message, and a doomed
  head is either a refused request line or a block that is doomed for every fresh state); 5: the head phase, call by call (loop of calls, sequence of reads) up to @{text es_hd_read_all_in_head_phase}.

  \<^bold>\<open>Scope: delimited heads.\<close> As in the development it generalises, the request line is CRLF-terminated, and the block is CRLF-terminated lines (no empty line inside) followed by the empty line that ends it.
\<close>

definition es_hd_bad_request_line :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hd_bad_request_line variant line =
    ((netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line) \<or> es_bad_request_line variant line)\<close>

section \<open>0. The end of the block keeps the request line\<close>

text \<open>
  Every failure of the end of the block (@{const netty_read_headers_finish}) leaves the request line of the message as it was: the failure is reported as the partly parsed request.
\<close>

lemma es_message_line_of_set_headers [simp]: \<open>es_message_line (netty_ds_set_headers st h) = es_message_line st\<close>
  by (cases \<open>netty_ds_message st\<close>) (auto simp: es_message_line_def netty_ds_set_headers_def)

lemma es_message_line_of_update [simp]:
  \<open>es_message_line (st\<lparr> netty_ds_content_length := n \<rparr>) = es_message_line st\<close>
  \<open>es_message_line (st\<lparr> netty_ds_chunked := c \<rparr>) = es_message_line st\<close>
  \<open>es_message_line (st\<lparr> netty_ds_name := nm, netty_ds_value := v \<rparr>) = es_message_line st\<close>
  by (simp_all add: es_message_line_def)

lemma es_host_check_keeps_message_line:
  \<open>netty_check_host_header_assumed_fix_af_04 variant st = Netty_st_fails st1 e \<Longrightarrow> es_message_line st1 = es_message_line st\<close>
  by (auto simp: netty_check_host_header_assumed_fix_af_04_def Let_def split: option.splits if_splits)

lemma es_content_length_step_keeps_message_line:
  \<open>netty_read_headers_content_length variant config st = Netty_st_fails st1 e \<Longrightarrow> es_message_line st1 = es_message_line st\<close>
  by (auto simp: netty_read_headers_content_length_def Let_def split: netty_result.splits if_splits)

lemma es_content_length_ok_keeps_message_line:
  \<open>netty_read_headers_content_length variant config st = Netty_st_ok st1 \<Longrightarrow> es_message_line st1 = es_message_line st\<close>
  unfolding netty_read_headers_content_length_def Let_def
  apply (simp del: netty_decimal_of_nat.simps split: if_split_asm netty_result.split_asm)
  apply (metis es_message_line_of_set_headers es_message_line_of_update(1))
  apply (metis es_message_line_of_update(1))
  apply (metis es_message_line_of_update(1))
  apply (metis es_message_line_of_update(1))
  done

lemma es_chunked_with_content_length_keeps_message_line:
  \<open>netty_handle_transfer_encoding_chunked_with_content_length config st = Netty_st_fails st1 e \<Longrightarrow> es_message_line st1 = es_message_line st\<close>
  by (auto simp: netty_handle_transfer_encoding_chunked_with_content_length_def netty_clear_content_length_def Let_def split: option.splits if_splits)

lemma es_transfer_encoding_step_keeps_message_line:
  \<open>netty_read_headers_transfer_encoding variant config st = Netty_st_fails st1 e \<Longrightarrow> es_message_line st1 = es_message_line st\<close>
  by (auto simp: netty_read_headers_transfer_encoding_def netty_st_bind_def Let_def
      es_chunked_with_content_length_keeps_message_line split: netty_result.splits netty_st_result.splits if_splits)

lemma es_finish_keeps_message_line:
  assumes \<open>netty_read_headers_finish variant config st = Netty_st_fails st1 e\<close>
  shows \<open>es_message_line st1 = es_message_line st\<close>
proof (cases \<open>netty_add_pending_header st\<close>)
  case (Netty_st_fails st0 e0)
  then show ?thesis using assms es_add_pending_header_message_line(2)[OF Netty_st_fails]
    by (simp add: netty_read_headers_finish_def netty_st_bind_def)
next
  case (Netty_st_ok st0)
  let ?st0 = \<open>st0\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  have line0: \<open>es_message_line ?st0 = es_message_line st\<close> using es_add_pending_header_message_line(1)[OF Netty_st_ok] by simp
  show ?thesis
  proof (cases \<open>netty_check_host_header_assumed_fix_af_04 variant ?st0\<close>)
    case (Netty_st_fails st2 e2)
    then show ?thesis using assms Netty_st_ok es_host_check_keeps_message_line line0
      by (simp add: netty_read_headers_finish_def netty_st_bind_def)
  next
    case (Netty_st_ok st2)
    have host_ok: \<open>es_message_line st2 = es_message_line st\<close>
      using Netty_st_ok line0 by (auto simp: netty_check_host_header_assumed_fix_af_04_def Let_def split: option.splits if_splits)
    show ?thesis
    proof (cases \<open>netty_read_headers_content_length variant config st2\<close>)
      case (Netty_st_fails st3 e3)
      then show ?thesis using assms \<open>netty_add_pending_header st = Netty_st_ok st0\<close> \<open>netty_check_host_header_assumed_fix_af_04 variant ?st0 = Netty_st_ok st2\<close>
          es_content_length_step_keeps_message_line host_ok
        by (simp add: netty_read_headers_finish_def netty_st_bind_def)
    next
      case (Netty_st_ok st3)
      have cl_ok: \<open>es_message_line st3 = es_message_line st2\<close> using es_content_length_ok_keeps_message_line[OF Netty_st_ok] .
      then have cl_ok: \<open>es_message_line st3 = es_message_line st\<close> using host_ok by simp
      then show ?thesis using assms \<open>netty_add_pending_header st = Netty_st_ok st0\<close> \<open>netty_check_host_header_assumed_fix_af_04 variant ?st0 = Netty_st_ok st2\<close>
          Netty_st_ok es_transfer_encoding_step_keeps_message_line
        by (simp add: netty_read_headers_finish_def netty_st_bind_def)
    qed
  qed
qed

locale es_head_doom =
  fixes variant :: netty_decoder_variant and config :: netty_decoder_config and D :: \<open>netty_decoder_state \<Rightarrow> int list list \<Rightarrow> bool\<close>
  assumes doom_ignores_buffer: \<open>D (st\<lparr> netty_ds_buffer := new_buffer \<rparr>) ls = D st ls\<close>
    and handle_keeps_doom: \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1 \<Longrightarrow> D st (line # ls) \<Longrightarrow> D st1 ls\<close>
    and parser_keeps_doom: \<open>netty_header_parser_step config st = (st2, outcome) \<Longrightarrow> D st ls \<Longrightarrow> D st2 ls\<close>
    and doom_at_end_fails: \<open>D st [] \<Longrightarrow> \<exists>st1 exception. netty_read_headers_finish variant config st = Netty_st_fails st1 exception \<and> es_message_line st1 = es_message_line st\<close>
begin

section \<open>1. The header loop and @{const netty_read_headers} on a prefix of the head\<close>

definition es_hd_header_phase_inv :: \<open>netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hd_header_phase_inv st future ls tail =
    ((\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
     netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail \<and> D st ls)\<close>

text \<open>
  \<^bold>\<open>The loop of @{verbatim \<open>readHeaders\<close>} on what has arrived.\<close> The line that has just been returned is handled (@{verbatim \<open>headers.add(name, value)\<close>} of the previous header,
  which throws when its name was rejected), then the parser is asked for the next line. Whatever the cutting of the stream, the loop either throws or stops because the next line is not
  complete (@{const Netty_headers_incomplete}); in the second case the invariant holds again for the remaining lines, the buffer has no LF and the decoder is in the same phase.
  The fuel of the Java loop is the number of bytes in the buffer plus one, which is enough because every line takes at least two bytes.
\<close>

lemma es_hd_header_loop_on_prefix:
  assumes \<open>\<forall>header_line \<in> set (line # ls). header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close> \<open>length (netty_ds_buffer st) + 1 \<le> fuel\<close>
    \<open>D st (line # ls)\<close>
  shows \<open>(\<exists>st1 exception. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_throws exception) \<and>
      es_message_line st1 = es_message_line st) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers_loop variant config fuel st line = (st1, Netty_headers_incomplete) \<and>
      es_message_line st1 = es_message_line st \<and> netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_hd_header_phase_inv st1 future remaining_lines tail)\<close>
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
    have doomed: \<open>D st1 []\<close> using handle_keeps_doom[OF ok_checked Nil.prems(4)] .
    have same_message: \<open>es_message_line st1 = es_message_line st\<close> using es_handle_line_message_line[of st line st1] Netty_st_ok by simp
    have buffer: \<open>netty_ds_buffer st1 @ future = [] @ 13 # 10 # tail\<close> using kept(1) Nil.prems(2) by (simp add: es_encode_header_lines_def)
    from es_prefix_of_line[of \<open>[]\<close> \<open>netty_ds_buffer st1\<close> future tail] buffer
    have cases: \<open>10 \<notin> set (netty_ds_buffer st1) \<or>
      (\<exists>prefix_rest. netty_ds_buffer st1 = 13 # 10 # prefix_rest \<and> prefix_rest @ future = tail)\<close> by simp
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    note step_facts = es_header_parser_step_message_line[OF step] es_header_parser_step_keeps_state[OF step] es_header_parser_step_keeps_name_and_value[OF step]
    have doomed2: \<open>D st2 []\<close> using parser_keeps_doom[OF step doomed] .
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st1)\<close>)
      case False
      from es_header_parser_step_no_line_feed[OF False step]
      show ?thesis
        using fuel ok_checked Netty_st_ok step False kept same_message doomed2 buffer line_ne step_facts
        by (elim disjE exE conjE) (auto intro!: exI[of _ \<open>[]\<close>] simp: es_hd_header_phase_inv_def es_encode_header_lines_def)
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
        from doom_at_end_fails[OF doomed2]
        obtain st3 exception where finish_fails: \<open>netty_read_headers_finish variant config st2 = Netty_st_fails st3 exception\<close>
          and finish_line: \<open>es_message_line st3 = es_message_line st2\<close> by blast
        from Nil.prems(3) fuel st1_buffer kept obtain fuel_rest where \<open>fuel_left = Suc fuel_rest\<close> by (cases fuel_left) auto
        then show ?thesis
          using fuel ok_checked Netty_st_ok step outcome finish_fails finish_line line_ne same_message step_facts
          by (intro disjI1) auto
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
    have remaining_bad: \<open>D st1 (next_line # rest)\<close> using handle_keeps_doom[OF ok_checked Cons.prems(4)] .
    have next_ok: \<open>next_line \<noteq> []\<close> \<open>10 \<notin> set next_line\<close> \<open>\<forall>header_line \<in> set rest. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close> using Cons.prems(1) by auto
    have buffer: \<open>netty_ds_buffer st1 @ future = next_line @ 13 # 10 # (es_encode_header_lines rest @ 13 # 10 # tail)\<close>
      using kept(1) Cons.prems(2) by (simp add: es_encode_header_lines_def)
    from es_prefix_of_line[OF next_ok(2) buffer]
    have cases: \<open>10 \<notin> set (netty_ds_buffer st1) \<or> (\<exists>prefix_rest. netty_ds_buffer st1 = next_line @ 13 # 10 # prefix_rest \<and>
      prefix_rest @ future = es_encode_header_lines rest @ 13 # 10 # tail)\<close> .
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    note step_facts = es_header_parser_step_message_line[OF step] es_header_parser_step_keeps_state[OF step] es_header_parser_step_keeps_name_and_value[OF step]
    have bad2: \<open>D st2 (next_line # rest)\<close> using parser_keeps_doom[OF step remaining_bad] .
    show ?thesis
    proof (cases \<open>10 \<in> set (netty_ds_buffer st1)\<close>)
      case False
      from es_header_parser_step_no_line_feed[OF False step]
      show ?thesis
        using fuel ok_checked Netty_st_ok step False kept same_message bad2 buffer next_ok line_ne step_facts
        by (elim disjE exE conjE)
          (auto intro!: exI[of _ \<open>next_line # rest\<close>] simp: es_hd_header_phase_inv_def es_encode_header_lines_def)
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
        from Cons.IH[of next_line st2 fuel_left]
        have IH: \<open>(\<exists>st3 exception. netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_throws exception) \<and> es_message_line st3 = es_message_line st2) \<or>
          (\<exists>st3 remaining_lines. netty_read_headers_loop variant config fuel_left st2 next_line = (st3, Netty_headers_incomplete) \<and>
            es_message_line st3 = es_message_line st2 \<and> netty_ds_state st3 = netty_ds_state st2 \<and> 10 \<notin> set (netty_ds_buffer st3) \<and>
            length (netty_ds_buffer st3) \<le> length (netty_ds_buffer st2) \<and> es_hd_header_phase_inv st3 future remaining_lines tail)\<close>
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
  call returns without a result, otherwise the loop of the previous section takes over. For a state that satisfies @{const es_hd_header_phase_inv}, whatever the cutting of the stream,
  @{const netty_read_headers} throws or waits, and when it waits the invariant holds again for the remaining lines.
\<close>

lemma es_hd_read_headers_on_prefix:
  assumes \<open>es_hd_header_phase_inv st future ls tail\<close>
  shows \<open>(\<exists>st1 exception. netty_read_headers variant config st = (st1, Netty_headers_throws exception) \<and> es_message_line st1 = es_message_line st) \<or>
    (\<exists>st1 remaining_lines. netty_read_headers variant config st = (st1, Netty_headers_incomplete) \<and>
      es_message_line st1 = es_message_line st \<and> netty_ds_state st1 = netty_ds_state st \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_hd_header_phase_inv st1 future remaining_lines tail)\<close>
proof -
  from assms have lines_ok: \<open>\<forall>header_line \<in> set ls. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
    and buffer: \<open>netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail\<close>
    and doomed: \<open>D st ls\<close>
    by (simp_all add: es_hd_header_phase_inv_def)
  obtain st1 outcome where step: \<open>netty_header_parser_step config st = (st1, outcome)\<close> by fastforce
  note step_facts = es_header_parser_step_message_line[OF step] es_header_parser_step_keeps_state[OF step] es_header_parser_step_keeps_name_and_value[OF step]
  have doomed1: \<open>D st1 ls\<close> using parser_keeps_doom[OF step doomed] .
  have waits: \<open>10 \<notin> set (netty_ds_buffer st) \<Longrightarrow> ?thesis\<close>
  proof -
    assume no_lf: \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    from es_header_parser_step_no_line_feed[OF no_lf step]
    show ?thesis
      using assms no_lf step step_facts doomed1 by (elim disjE exE conjE) (auto intro!: exI[of _ ls] simp: netty_read_headers_def)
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
        have doomed_end: \<open>D st1 []\<close> using doomed1 Nil by simp
        from doom_at_end_fails[OF doomed_end]
        obtain st3 exception where finish_fails: \<open>netty_read_headers_finish variant config st1 = Netty_st_fails st3 exception\<close>
          and finish_line: \<open>es_message_line st3 = es_message_line st1\<close> by blast
        then show ?thesis
          using step outcome finish_fails step_facts by (intro disjI1) (auto simp: netty_read_headers_def)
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
        have bad1: \<open>D st1 (first_line # later_lines)\<close> using doomed1 Cons by simp
        have shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close> using st_buffer outcome(2) by simp
        from es_hd_header_loop_on_prefix[of first_line later_lines st1 future tail \<open>length prefix_rest + 1\<close>]
        have \<open>(\<exists>st2 exception. netty_read_headers_loop variant config (length prefix_rest + 1) st1 first_line = (st2, Netty_headers_throws exception) \<and>
            es_message_line st2 = es_message_line st1) \<or>
          (\<exists>st2 remaining_lines. netty_read_headers_loop variant config (length prefix_rest + 1) st1 first_line = (st2, Netty_headers_incomplete) \<and>
            es_message_line st2 = es_message_line st1 \<and> netty_ds_state st2 = netty_ds_state st1 \<and> 10 \<notin> set (netty_ds_buffer st2) \<and>
            length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st) \<and> es_hd_header_phase_inv st2 future remaining_lines tail)\<close>
          using first_ok future outcome(2) bad1 Cons shrink by (auto intro: order_trans)
        then show ?thesis
          using step outcome step_facts by (auto simp: netty_read_headers_def)
      qed
    qed
  qed
qed

section \<open>4. One call of @{const netty_decode} in the header phase\<close>

text \<open>
  @{text es_hd_read_header_phase} is the state of the decoder once the request line has been parsed (@{verbatim \<open>currentState = READ_HEADER\<close>}, the message is the request line with a version that
  the response can render, AF-06) and the invariant of the header phase holds. One call of @{const netty_decode} emits a failed head (the buffer is emptied, @{const es_failed_head_emitted}) or
  returns no object and leaves a state of the same phase whose buffer has no LF.
\<close>

definition es_hd_read_header_phase :: \<open>netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hd_read_header_phase st future ls tail =
    (netty_ds_state st = Netty_read_header \<and> (\<exists>parsed_line. es_message_line st = Some parsed_line \<and> es_answerable_version parsed_line) \<and>
     es_hd_header_phase_inv st future ls tail)\<close>

lemma es_hd_decode_in_header_phase:
  assumes \<open>es_hd_read_header_phase st future ls tail\<close>
  shows \<open>es_failed_head_emitted (netty_decode variant config st) \<or>
    (\<exists>st1 remaining_lines. netty_decode variant config st = (st1, []) \<and> es_hd_read_header_phase st1 future remaining_lines tail \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
      length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
proof -
  from assms obtain parsed_line where state: \<open>netty_ds_state st = Netty_read_header\<close> and message: \<open>es_message_line st = Some parsed_line\<close>
    and answerable: \<open>es_answerable_version parsed_line\<close> and inv: \<open>es_hd_header_phase_inv st future ls tail\<close> by (auto simp: es_hd_read_header_phase_def)
  from es_hd_read_headers_on_prefix[OF inv]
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
      \<open>es_hd_header_phase_inv st1 future remaining_lines tail\<close>
    then show ?thesis
      using state message answerable by (intro disjI2 exI[of _ st1] exI[of _ remaining_lines])
        (auto simp: netty_decode_def netty_decode_read_header_def es_hd_read_header_phase_def)
  qed
qed


section \<open>3. The request-line stage on a prefix of the stream\<close>

text \<open>
  @{text es_hd_initial_phase}: the decoder is still reading the request line, which does not start with CR or LF and has no LF; the stream that has not been consumed is the line, CRLF and
  @{text rest}; and the head is defective: the line is refused by the stage (@{const es_hd_bad_request_line}) or the rest is a header block with an unacceptable line, ended by the empty line.
  The stage fails, waits, or falls through to the header phase; when it falls through the line was not refused, so the defect is in the block.
\<close>

definition es_hd_fresh :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>es_hd_fresh st = (netty_ds_message st \<noteq> None \<and> netty_ds_headers st = [] \<and> netty_ds_name st = None)\<close>

definition es_hd_head_doomed :: \<open>int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hd_head_doomed line rest =
    (es_hd_bad_request_line variant line \<or>
     (\<exists>block tail. rest = es_encode_header_lines block @ 13 # 10 # tail \<and> (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
        (\<forall>st'. es_hd_fresh st' \<longrightarrow> D st' block)))\<close>

definition es_hd_initial_phase :: \<open>netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hd_initial_phase st future line rest =
    ((netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial) \<and> netty_ds_message st = None \<and> netty_ds_name st = None \<and>
     netty_ds_buffer st @ future = line @ 13 # 10 # rest \<and>
     line \<noteq> [] \<and> hd line \<noteq> 13 \<and> hd line \<noteq> 10 \<and> 10 \<notin> set line \<and> 0 < netty_hp_max_length (netty_ds_line_parser st) \<and>
     es_hd_head_doomed line rest)\<close>

lemma es_hd_read_initial_on_prefix:
  assumes \<open>es_hd_initial_phase st future line rest\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_initial_stage_failed (netty_decode_read_initial variant config st) \<or>
    (\<exists>st1. netty_decode_read_initial variant config st = Netty_decode_done st1 [] \<and> es_hd_initial_phase st1 future line rest \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)) \<or>
    (\<exists>st1 parsed_line. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 [] \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st) \<and> es_hd_fresh st1 \<and>
       (\<exists>block tail. netty_ds_buffer st1 @ future = es_encode_header_lines block @ 13 # 10 # tail \<and> (\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line) \<and>
          (\<forall>st'. es_hd_fresh st' \<longrightarrow> D st' block)) \<and>
       netty_ds_message st1 = Some (netty_new_request parsed_line) \<and> netty_ds_state st1 = Netty_read_header \<and> es_answerable_version parsed_line)\<close>
proof -
  from assms(1) have state: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> and message: \<open>netty_ds_message st = None\<close>
    and stream: \<open>netty_ds_buffer st @ future = line @ 13 # 10 # rest\<close>
    and line: \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close> and limit: \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close>
    by (simp_all add: es_hd_initial_phase_def)
  show ?thesis
  proof (cases \<open>netty_ds_buffer st = []\<close>)
    case True
    have \<open>netty_decode_read_initial variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) []\<close>
      using True by (simp add: netty_decode_read_initial_def netty_leading_crlf_rejected_assumed_fix_af_20_def netty_line_parser_parse_def Let_def)
    then show ?thesis
      using assms(1) True by (intro disjI2 disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>\<close>])
        (simp add: es_hd_initial_phase_def netty_header_parser_reset_def)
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
           apply (simp add: es_hd_initial_phase_def state_eq message waits assms(1)[unfolded es_hd_initial_phase_def])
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
            from assms(1) have doomed: \<open>es_hd_head_doomed line rest\<close> by (simp add: es_hd_initial_phase_def)
            then obtain block tail where block: \<open>rest = es_encode_header_lines block @ 13 # 10 # tail\<close> \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
              \<open>\<forall>st'. es_hd_fresh st' \<longrightarrow> D st' block\<close>
              using split_returns Netty_returns shape by (auto simp: es_hd_head_doomed_def es_hd_bad_request_line_def es_bad_request_line_def)
            have name_none: \<open>netty_ds_name st = None\<close> using assms(1) by (simp add: es_hd_initial_phase_def)
            show ?thesis
              apply (rule disjI2, rule disjI2)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete rest_eq split_returns Netty_returns answerable len)
              apply (insert block answerable name_none)
              apply (auto intro: exI[of _ created_line] simp: es_hd_fresh_def netty_ds_headers_def netty_new_request_def)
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
           apply (simp add: es_hd_initial_phase_def state_eq message waits assms(1)[unfolded es_hd_initial_phase_def])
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
            from assms(1) have doomed: \<open>es_hd_head_doomed line rest\<close> by (simp add: es_hd_initial_phase_def)
            then obtain block tail where block: \<open>rest = es_encode_header_lines block @ 13 # 10 # tail\<close> \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
              \<open>\<forall>st'. es_hd_fresh st' \<longrightarrow> D st' block\<close>
              using split_returns Netty_returns shape by (auto simp: es_hd_head_doomed_def es_hd_bad_request_line_def es_bad_request_line_def)
            have name_none: \<open>netty_ds_name st = None\<close> using assms(1) by (simp add: es_hd_initial_phase_def)
            show ?thesis
              apply (rule disjI2, rule disjI2)
              apply (simp add: netty_decode_read_initial_def not_af20 shape_if Let_def state_eq assms(2) message complete rest_eq split_returns Netty_returns answerable len)
              apply (insert block answerable name_none)
              apply (auto intro: exI[of _ created_line] simp: es_hd_fresh_def netty_ds_headers_def netty_new_request_def)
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
  header lines (@{const es_hd_read_header_phase}). @{text es_head_phase} is their disjunction. One call of @{const netty_decode} either emits a failed head or stays in the head phase without
  producing an object (and then the buffer has no LF and has not grown). Because every call does so, the loop of @{const netty_call_decode_loop} (which runs until the buffer stops shrinking),
  and the sequence of reads that cut the stream anywhere, do too. Since the stream contains an LF the decoder cannot stay in the head phase for ever: it emits the failed head.
\<close>

definition es_hd_head_phase :: \<open>netty_decoder_state \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_hd_head_phase st future line rest =
    (es_hd_initial_phase st future line rest \<or> (\<exists>remaining_lines tail. es_hd_read_header_phase st future remaining_lines tail))\<close>

lemma es_hd_head_phase_stream_has_line_feed:
  assumes \<open>es_hd_head_phase st future line rest\<close>
  shows \<open>10 \<in> set (netty_ds_buffer st @ future)\<close>
proof -
  from assms have \<open>netty_ds_buffer st @ future = line @ 13 # 10 # rest \<or>
    (\<exists>ls tail. netty_ds_buffer st @ future = es_encode_header_lines ls @ 13 # 10 # tail)\<close>
    by (auto simp: es_hd_head_phase_def es_hd_initial_phase_def es_hd_read_header_phase_def es_hd_header_phase_inv_def)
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

lemma es_hd_head_phase_after_read:
  assumes \<open>es_hd_head_phase st future line rest\<close> \<open>future = new_bytes @ future'\<close>
  shows \<open>es_hd_head_phase (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ new_bytes \<rparr>) future' line rest\<close>
  using assms
  by (auto simp: es_hd_head_phase_def es_hd_initial_phase_def es_hd_read_header_phase_def es_hd_header_phase_inv_def es_message_line_def doom_ignores_buffer)

lemma es_hd_decode_in_head_phase:
  assumes \<open>es_hd_head_phase st future line rest\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_failed_head_emitted (netty_decode variant config st) \<or>
    (\<exists>st1. netty_decode variant config st = (st1, []) \<and> es_hd_head_phase st1 future line rest \<and> 10 \<notin> set (netty_ds_buffer st1) \<and>
       length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st))\<close>
proof (cases \<open>es_hd_initial_phase st future line rest\<close>)
  case True
  from es_hd_read_initial_on_prefix[OF True assms(2,3)]
  show ?thesis
  proof (elim disjE exE conjE)
    assume \<open>es_initial_stage_failed (netty_decode_read_initial variant config st)\<close>
    then obtain st1 exception where failed: \<open>netty_decode_read_initial variant config st = netty_decode_failed (netty_invalid_message st1 exception)\<close>
      and \<open>netty_ds_message st1 = None\<close> by (auto simp: es_initial_stage_failed_def)
    moreover from True have \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> by (simp add: es_hd_initial_phase_def)
    ultimately show ?thesis
      using es_invalid_message_emitted[of st1 exception] by (intro disjI1) (auto simp: netty_decode_def netty_decode_then_def netty_decode_failed_def)
  next
    fix st1
    assume finished: \<open>netty_decode_read_initial variant config st = Netty_decode_done st1 []\<close> \<open>es_hd_initial_phase st1 future line rest\<close> \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
      \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
    moreover from True have \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close> by (simp add: es_hd_initial_phase_def)
    ultimately show ?thesis by (intro disjI2 exI[of _ st1]) (auto simp: netty_decode_def netty_decode_then_def es_hd_head_phase_def)
  next
    fix st1 parsed_line block tail
    assume falls: \<open>netty_decode_read_initial variant config st = Netty_decode_falls_through st1 []\<close> and shrink: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close>
      and fresh: \<open>es_hd_fresh st1\<close>
      and stream: \<open>netty_ds_buffer st1 @ future = es_encode_header_lines block @ 13 # 10 # tail\<close>
      and facts: \<open>\<forall>header_line \<in> set block. header_line \<noteq> [] \<and> 10 \<notin> set header_line\<close>
      and doomed: \<open>\<forall>st'. es_hd_fresh st' \<longrightarrow> D st' block\<close>
      and message: \<open>netty_ds_message st1 = Some (netty_new_request parsed_line)\<close> and state1: \<open>netty_ds_state st1 = Netty_read_header\<close>
      and answerable: \<open>es_answerable_version parsed_line\<close>
    from True have source: \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
      by (simp add: es_hd_initial_phase_def)
    have phase: \<open>es_hd_read_header_phase st1 future block tail\<close>
      using state1 message answerable stream facts doomed[rule_format, OF fresh]
      by (auto simp: es_hd_read_header_phase_def es_hd_header_phase_inv_def es_message_line_def netty_new_request_def)
    from es_hd_decode_in_header_phase[OF phase]
    show ?thesis
    proof (elim disjE exE conjE)
      assume \<open>es_failed_head_emitted (netty_decode variant config st1)\<close>
      then show ?thesis using falls source by (intro disjI1) (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def state1)
    next
      fix st2 remaining_lines
      assume \<open>netty_decode variant config st1 = (st2, [])\<close> \<open>es_hd_read_header_phase st2 future remaining_lines tail\<close> \<open>10 \<notin> set (netty_ds_buffer st2)\<close>
        \<open>length (netty_ds_buffer st2) \<le> length (netty_ds_buffer st1)\<close>
      then show ?thesis
        using falls source shrink
        by (intro disjI2 exI[of _ st2])
          (auto simp: netty_decode_def netty_decode_then_def netty_decode_read_header_def state1 es_hd_head_phase_def elim: order_trans)
    qed
  qed
next
  case False
  with assms(1) obtain remaining_lines tail where \<open>es_hd_read_header_phase st future remaining_lines tail\<close> by (auto simp: es_hd_head_phase_def)
  from es_hd_decode_in_header_phase[OF this]
  show ?thesis
    using False by (auto simp: es_hd_head_phase_def)
qed

lemma es_call_decode_loop_of_empty_buffer: \<open>netty_ds_buffer st = [] \<Longrightarrow> netty_call_decode_loop variant config fuel st = (st, [])\<close>
  by (cases fuel) simp_all

lemma es_hd_call_decode_loop_in_head_phase:
  assumes \<open>es_hd_head_phase st future line rest\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
    \<open>length (netty_ds_buffer st) < fuel\<close>
  shows \<open>es_failed_head_emitted (netty_call_decode_loop variant config fuel st) \<or>
    (\<exists>st1. netty_call_decode_loop variant config fuel st = (st1, []) \<and> es_hd_head_phase st1 future line rest \<and> 10 \<notin> set (netty_ds_buffer st1))\<close>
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
    from es_hd_decode_in_head_phase[OF Suc.prems(1,2,3)]
    show ?thesis
    proof (elim disjE exE conjE)
      assume emitted: \<open>es_failed_head_emitted (netty_decode variant config st)\<close>
      obtain st1 out where decoded: \<open>netty_decode variant config st = (st1, out)\<close> by (cases \<open>netty_decode variant config st\<close>)
      with emitted have \<open>es_failed_head_emitted (st1, out)\<close> \<open>netty_ds_buffer st1 = []\<close> by (auto simp: es_failed_head_emitted_def)
      then show ?thesis using False decoded by (intro disjI1) (simp add: es_call_decode_loop_of_empty_buffer)
    next
      fix st1
      assume decoded: \<open>netty_decode variant config st = (st1, [])\<close> and phase: \<open>es_hd_head_phase st1 future line rest\<close> and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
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

lemma es_hd_read_all_in_head_phase:
  assumes \<open>es_hd_head_phase st (netty_bytes_of_string (concat segments)) line rest\<close> \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    \<open>netty_default_strict_crlf_check config = Some strict_exception\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>\<exists>obj rest. snd (netty_channel_read_all variant config segments st) = obj # rest \<and> es_object_answerable_failed_head obj\<close>
  using assms
proof (induction segments arbitrary: st)
  case Nil
  from es_hd_head_phase_stream_has_line_feed[OF Nil.prems(1)] Nil.prems(2)
  show ?case by (simp add: netty_bytes_of_string_def)
next
  case (Cons segment segments)
  let ?st = \<open>st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string segment \<rparr>\<close>
  have phase: \<open>es_hd_head_phase ?st (netty_bytes_of_string (concat segments)) line rest\<close>
    by (rule es_hd_head_phase_after_read[OF Cons.prems(1)]) (simp add: netty_bytes_of_string_def)
  have fuel: \<open>length (netty_ds_buffer ?st) < length (netty_ds_buffer ?st) + 1\<close> by simp
  from es_hd_call_decode_loop_in_head_phase[OF phase Cons.prems(3,4) fuel]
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
    assume loop: \<open>netty_call_decode_loop variant config (length (netty_ds_buffer ?st) + 1) ?st = (st1, [])\<close> and phase1: \<open>es_hd_head_phase st1 (netty_bytes_of_string (concat segments)) line rest\<close>
      and no_lf: \<open>10 \<notin> set (netty_ds_buffer st1)\<close>
    from Cons.IH[OF phase1 no_lf Cons.prems(3,4)] show ?thesis
      using loop by (auto simp: netty_channel_read_def netty_call_decode_def split: prod.splits)
  qed
qed
end

end
