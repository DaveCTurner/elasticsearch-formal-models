theory Elasticsearch_Http_Trailer_Agreement
  imports Elasticsearch_Http_Header_Block_End
begin

section \<open>Overview\<close>

text \<open>
  The trailer section of a chunked body (RFC 9112 \<section>7.1.2): @{text \<open>trailer-section = *( field-line CRLF )\<close>}, so every trailer line is a @{const parses_field_line}, exactly as a header line
  (RFC 9112 \<section>5). The decoder reads trailers with @{const netty_read_trailing_headers}, a copy of the header loop (@{verbatim \<open>HttpObjectDecoder.readTrailingHeaders\<close>}), with two differences
  that matter here:

  \<^enum> A trailer whose name is not permitted (@{verbatim \<open>Content-Length\<close>}, @{verbatim \<open>Transfer-Encoding\<close>}, @{verbatim \<open>Trailer\<close>}) is dropped and, as shipped, not validated at all
    (AF-09, @{const netty_validate_dropped_trailer_assumed_fix_af_09}). With the fix every pending trailer is validated with the default name and value validators.
  \<^enum> A permitted trailer is added with @{const netty_trailers_add}, whose name validator is the default one plus the prohibition of the three names.

  The result is the counterpart of @{text es_read_headers_throws_on_line_outside_grammar} for the trailer loop:
  @{text es_read_trailing_headers_throws_on_line_outside_grammar}. For every block of complete non-empty lines that contains a line outside @{const parses_field_line},
  followed by a complete line that forces the check of the pending trailer, the decoder throws, under AF-09 and AF-22. It reuses the grammar link of the header side
  (@{text es_non_field_line_rejected}, hence @{text es_field_line_agreement}) and the lemmas about the header parser step; only the handler is new
  (Section 1: one lemma per property of @{const netty_read_trailing_headers_handle_line}, Section 2: the loop, Section 3: the whole reader, Section 4: examples).

  \<^bold>\<open>Not covered.\<close> As for the head, the defect must be \<^emph>\<open>delimited\<close>: a malformed last trailer line is noticed only when the next line (or the empty line) is complete. Acceptance of a
  well-formed trailer section (the converse) is not proved here. The trace level is blocked by K-EARLY (the request was dispatched before its trailers arrive).
  As shipped (without AF-09) a dropped trailer is accepted whatever its value (Section 4).
\<close>

section \<open>1. The handler for one trailer line\<close>

lemma es_add_pending_trailer_unacceptable_fails:
  assumes \<open>netty_fix_trailer_validation variant\<close> \<open>es_pending_header_unacceptable st\<close>
  shows \<open>\<exists>exception. netty_add_pending_trailer variant st trailer = Netty_throws exception\<close>
proof -
  from assms(2) obtain name where nm: \<open>netty_ds_name st = Some name\<close> \<open>es_header_unacceptable name (netty_ds_value st)\<close>
    unfolding es_pending_header_unacceptable_def by blast
  show ?thesis
  proof (cases \<open>netty_is_permitted_trailing_header name\<close>)
    case True
    with nm assms(1) show ?thesis
      by (auto simp: netty_add_pending_trailer_def netty_trailers_add_def netty_headers_add_with_def es_header_unacceptable_def
          netty_default_trailer_name_validator_def split: option.splits)
  next
    case False
    with nm assms(1) show ?thesis
      by (auto simp: netty_add_pending_trailer_def netty_validate_dropped_trailer_assumed_fix_af_09_def es_header_unacceptable_def netty_bind_def
          split: option.splits)
  qed
qed

lemma es_trailer_handle_line_cases:
  obtains (fails) st1 exception where \<open>netty_read_trailing_headers_handle_line variant st line = Netty_st_fails st1 exception\<close>
  | (continuation) \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close> \<open>\<not> netty_fix_obs_fold variant\<close>
    \<open>netty_read_trailing_headers_handle_line variant st line = Netty_st_ok (st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) line \<rparr>)\<close>
  | (new_line) trailer name field_val where \<open>\<not> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>
    \<open>netty_add_pending_trailer variant st (netty_trailer_so_far st) = Netty_returns trailer\<close> \<open>netty_split_header netty_is_decoding_request line = Netty_returns (name, field_val)\<close>
    \<open>netty_read_trailing_headers_handle_line variant st line =
      Netty_st_ok ((st\<lparr> netty_ds_trailer := Some trailer \<rparr>)\<lparr> netty_ds_name := Some name, netty_ds_value := field_val \<rparr>)\<close>
proof (cases \<open>netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
  case True
  then show ?thesis by (intro fails) (auto simp: netty_read_trailing_headers_handle_line_def)
next
  case False
  show ?thesis
  proof (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
    case True
    with False show ?thesis by (intro continuation) (auto simp: netty_read_trailing_headers_handle_line_def)
  next
    case not_continuation: False
    show ?thesis
    proof (cases \<open>netty_add_pending_trailer variant st (netty_trailer_so_far st)\<close>)
      case (Netty_throws exception)
      then show ?thesis using not_continuation False by (intro fails) (auto simp: netty_read_trailing_headers_handle_line_def)
    next
      case (Netty_returns trailer)
      note add_ok = this
      show ?thesis
      proof (cases \<open>netty_split_header netty_is_decoding_request line\<close>)
        case (Netty_throws exception)
        then show ?thesis using not_continuation False add_ok by (intro fails) (auto simp: netty_read_trailing_headers_handle_line_def)
      next
        case (Netty_returns nv)
        then show ?thesis using not_continuation False add_ok
          by (cases nv) (intro new_line, auto simp: netty_read_trailing_headers_handle_line_def)
      qed
    qed
  qed
qed

lemma es_trailer_handle_line_keeps_buffer:
  assumes \<open>netty_read_trailing_headers_handle_line variant st line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close>
  using assms by (cases rule: es_trailer_handle_line_cases[of variant st line]) auto

lemma es_trailer_handle_line_keeps_unacceptable:
  assumes \<open>netty_fix_trailer_validation variant\<close> \<open>es_pending_header_unacceptable st\<close> \<open>netty_read_trailing_headers_handle_line variant st line = Netty_st_ok st1\<close>
  shows \<open>es_pending_header_unacceptable st1\<close>
  using assms(3)
proof (cases rule: es_trailer_handle_line_cases[of variant st line])
  case (fails st1' exception)
  with assms(3) show ?thesis by simp
next
  case continuation
  with assms(3) have st1: \<open>st1 = st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) line \<rparr>\<close> by simp
  obtain name where nm: \<open>netty_ds_name st = Some name\<close> \<open>es_header_unacceptable name (netty_ds_value st)\<close>
    using assms(2) unfolding es_pending_header_unacceptable_def by blast
  have ext: \<open>netty_default_value_validator (netty_ds_value st) \<noteq> None \<Longrightarrow>
      netty_default_value_validator (netty_append_continuation_line (netty_ds_value st) line) \<noteq> None\<close>
    unfolding netty_append_continuation_line_def Let_def by (rule es_value_validator_rejects_extension)
  show ?thesis unfolding es_pending_header_unacceptable_def es_header_unacceptable_def
    using nm ext unfolding es_header_unacceptable_def by (auto simp: st1)
next
  case (new_line trailer name field_val)
  from es_add_pending_trailer_unacceptable_fails[OF assms(1,2), of \<open>netty_trailer_so_far st\<close>] new_line(2)
  show ?thesis by simp
qed

lemma es_trailer_handle_line_unacceptable_line:
  assumes \<open>es_unacceptable_header_line variant line\<close> \<open>netty_read_trailing_headers_handle_line variant st line = Netty_st_ok st1\<close>
  shows \<open>es_pending_header_unacceptable st1\<close>
proof (cases rule: es_trailer_handle_line_cases[of variant st line])
  case (fails st1' exception)
  with assms(2) show ?thesis by simp
next
  case continuation
  with assms(1) have \<open>False\<close> unfolding es_unacceptable_header_line_def by (auto simp: netty_is_continuation_line_def)
  then show ?thesis ..
next
  case (new_line trailer name field_val)
  from assms(1) obtain exception where rejects:
    \<open>netty_bind (netty_split_header True line) (\<lambda>nv. netty_bind (netty_headers_add [] (fst nv) (snd nv)) (\<lambda>_. Netty_returns nv)) = Netty_throws exception\<close>
    unfolding es_unacceptable_header_line_def es_decoder_rejects_line_def by blast
  from rejects new_line(3) have \<open>netty_headers_add [] name field_val = Netty_throws exception\<close>
    by (auto simp: netty_bind_def netty_is_decoding_request_def split: netty_result.splits)
  then have unacceptable: \<open>es_header_unacceptable name field_val\<close>
    by (auto simp: es_header_unacceptable_def netty_headers_add_def netty_headers_add_with_def split: option.splits)
  with new_line(4) assms(2) show ?thesis by (simp add: es_pending_header_unacceptable_def)
qed

lemma es_trailer_handle_line_forced_fails:
  assumes \<open>netty_fix_trailer_validation variant\<close> \<open>es_pending_header_unacceptable st\<close> \<open>next_line \<noteq> []\<close> \<open>es_line_forces_check variant next_line\<close>
  shows \<open>\<exists>st1 exception. netty_read_trailing_headers_handle_line variant st next_line = Netty_st_fails st1 exception\<close>
proof (cases rule: es_trailer_handle_line_cases[of variant st next_line])
  case (fails st1 exception)
  then show ?thesis by blast
next
  case continuation
  with assms(4,3) show ?thesis by (auto simp: es_line_forces_check_def netty_is_continuation_line_def)
next
  case (new_line trailer name field_val)
  from es_add_pending_trailer_unacceptable_fails[OF assms(1,2), of \<open>netty_trailer_so_far st\<close>] new_line(2)
  show ?thesis by simp
qed

lemma es_trailer_handle_line_ok_unacceptable:
  assumes \<open>netty_fix_trailer_validation variant\<close> \<open>es_pending_header_unacceptable st \<or> es_unacceptable_header_line variant line\<close>
    \<open>netty_read_trailing_headers_handle_line variant st line = Netty_st_ok st1\<close>
  shows \<open>es_pending_header_unacceptable st1\<close>
  using assms es_trailer_handle_line_keeps_unacceptable es_trailer_handle_line_unacceptable_line by blast

section \<open>2. The loop\<close>

lemma es_two_le_nat: \<open>2 \<le> n \<Longrightarrow> \<exists>m. n = Suc (Suc m)\<close>
  by presburger

lemma es_trailer_loop_rejects:
  assumes \<open>netty_fix_trailer_validation variant\<close>
    \<open>\<forall>trailer_line \<in> set (line # rest). trailer_line \<noteq> [] \<and> 10 \<notin> set trailer_line\<close> \<open>10 \<notin> set next_line\<close> \<open>es_line_forces_check variant next_line\<close>
    \<open>netty_ds_buffer st = es_encode_header_lines rest @ next_line @ 13 # 10 # tail\<close> \<open>length rest + 2 \<le> fuel\<close>
    \<open>es_pending_header_unacceptable st \<or> (\<exists>trailer_line \<in> set (line # rest). es_unacceptable_header_line variant trailer_line)\<close>
  shows \<open>\<exists>st1 exception. netty_read_trailing_headers_loop variant config fuel st line = (st1, Netty_trailer_throws exception)\<close>
  using assms(2-)
proof (induction rest arbitrary: line st fuel)
  case Nil
  from es_two_le_nat[of fuel] Nil.prems(5) obtain fuel_rest where fuel: \<open>fuel = Suc (Suc fuel_rest)\<close> by auto
  have ne: \<open>line \<noteq> []\<close> using Nil.prems(1) by simp
  show ?case
  proof (cases \<open>netty_read_trailing_headers_handle_line variant st line\<close>)
    case (Netty_st_fails st1 exception)
    then show ?thesis using fuel ne by simp
  next
    case (Netty_st_ok st1)
    have unacceptable: \<open>es_pending_header_unacceptable st1\<close>
      using es_trailer_handle_line_ok_unacceptable[OF assms(1) _ Netty_st_ok] Nil.prems(6) by auto
    have buffer: \<open>netty_ds_buffer st1 = next_line @ 13 # 10 # tail\<close>
      using es_trailer_handle_line_keeps_buffer[OF Netty_st_ok] Nil.prems(4) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of next_line st1 _ config st2 outcome] Nil.prems(2) buffer step
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or> outcome = Netty_parse_line next_line \<and> netty_ds_buffer st2 = tail\<close> by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      then show ?thesis using fuel ne Netty_st_ok step by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line next_line\<close>
      have unacceptable2: \<open>es_pending_header_unacceptable st2\<close>
        using unacceptable es_header_parser_step_keeps_name_and_value[OF step] by (simp add: es_pending_header_unacceptable_def)
      show ?thesis
      proof (cases \<open>next_line = []\<close>)
        case True
        from es_add_pending_trailer_unacceptable_fails[OF assms(1) unacceptable2, of \<open>netty_trailer_so_far st2\<close>]
        obtain exception where \<open>netty_add_pending_trailer variant st2 (netty_trailer_so_far st2) = Netty_throws exception\<close> by blast
        then show ?thesis using fuel ne Netty_st_ok step outcome True by simp
      next
        case False
        from es_trailer_handle_line_forced_fails[OF assms(1) unacceptable2 False Nil.prems(3)]
        obtain st3 exception where \<open>netty_read_trailing_headers_handle_line variant st2 next_line = Netty_st_fails st3 exception\<close> by blast
        then show ?thesis using fuel ne Netty_st_ok step outcome False by simp
      qed
    qed
  qed
next
  case (Cons following_line rest)
  obtain fuel_left where fuel: \<open>fuel = Suc fuel_left\<close> using Cons.prems(5) by (cases fuel) auto
  have ne: \<open>line \<noteq> []\<close> using Cons.prems(1) by simp
  show ?case
  proof (cases \<open>netty_read_trailing_headers_handle_line variant st line\<close>)
    case (Netty_st_fails st1 exception)
    then show ?thesis using fuel ne by simp
  next
    case (Netty_st_ok st1)
    have buffer: \<open>netty_ds_buffer st1 = following_line @ 13 # 10 # (es_encode_header_lines rest @ next_line @ 13 # 10 # tail)\<close>
      using es_trailer_handle_line_keeps_buffer[OF Netty_st_ok] Cons.prems(4) by (simp add: es_encode_header_lines_def)
    obtain st2 outcome where step: \<open>netty_header_parser_step config st1 = (st2, outcome)\<close> by fastforce
    from es_header_parser_step_crlf_line[of following_line st1 _ config st2 outcome] buffer step Cons.prems(1)
    have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or>
        outcome = Netty_parse_line following_line \<and> netty_ds_buffer st2 = es_encode_header_lines rest @ next_line @ 13 # 10 # tail\<close> by simp
    then show ?thesis
    proof (elim disjE conjE exE)
      fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
      then show ?thesis using fuel ne Netty_st_ok step by simp
    next
      assume outcome: \<open>outcome = Netty_parse_line following_line\<close> \<open>netty_ds_buffer st2 = es_encode_header_lines rest @ next_line @ 13 # 10 # tail\<close>
      have invariant: \<open>es_pending_header_unacceptable st2 \<or> (\<exists>trailer_line \<in> set (following_line # rest). es_unacceptable_header_line variant trailer_line)\<close>
      proof (cases \<open>es_pending_header_unacceptable st \<or> es_unacceptable_header_line variant line\<close>)
        case True
        then have \<open>es_pending_header_unacceptable st1\<close> using es_trailer_handle_line_ok_unacceptable[OF assms(1) _ Netty_st_ok] by blast
        then show ?thesis using es_header_parser_step_keeps_name_and_value[OF step] by (auto simp: es_pending_header_unacceptable_def)
      next
        case False
        then show ?thesis using Cons.prems(6) es_header_parser_step_keeps_name_and_value[OF step] by auto
      qed
      from Cons.IH[of following_line st2 fuel_left] Cons.prems(1-3,5) fuel outcome(2) invariant
      obtain st3 exception where \<open>netty_read_trailing_headers_loop variant config fuel_left st2 following_line = (st3, Netty_trailer_throws exception)\<close> by auto
      then show ?thesis using fuel ne Netty_st_ok step outcome(1) by simp
    qed
  qed
qed

section \<open>3. The whole of readTrailingHeaders on a block with a line outside the grammar\<close>

text \<open>
  As for the header block (@{text es_read_headers_throws_on_line_outside_grammar}): the block is the lines of the trailer section, each CRLF-terminated, followed by a complete line that
  forces the check of the pending trailer. AF-22 (no obs-fold, so every complete line forces the check) and AF-09 are assumed.
\<close>

theorem es_read_trailing_headers_throws_on_line_outside_grammar:
  assumes \<open>netty_fix_trailer_validation variant\<close> \<open>netty_fix_obs_fold variant\<close>
    \<open>\<forall>trailer_line \<in> set block_lines. trailer_line \<noteq> [] \<and> lf_octet \<notin> set trailer_line\<close>
    \<open>\<exists>trailer_line \<in> set block_lines. \<forall>name_value. \<not> parses_field_line trailer_line name_value\<close>
    \<open>lf_octet \<notin> set next_line\<close> \<open>es_line_forces_check variant (netty_bytes_of_string next_line)\<close>
    \<open>netty_ds_buffer st = netty_bytes_of_string (es_crlf_lines block_lines @ next_line @ crlf_octets @ tail)\<close>
  shows \<open>\<exists>st1 exception. netty_read_trailing_headers variant config st = (st1, Netty_trailer_throws exception)\<close>
proof -
  obtain first_line rest where block: \<open>block_lines = first_line # rest\<close> using assms(4) by (cases block_lines) auto
  let ?bytes = netty_bytes_of_string
  have nolf: \<open>\<forall>trailer_line \<in> set (?bytes first_line # map ?bytes rest). trailer_line \<noteq> [] \<and> 10 \<notin> set trailer_line\<close>
    using assms(3) block by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
  have nolf_next: \<open>10 \<notin> set (?bytes next_line)\<close> using assms(5) by (auto simp: netty_bytes_of_string_def es_netty_byte_lf)
  have unacceptable: \<open>\<exists>trailer_line \<in> set (?bytes first_line # map ?bytes rest). es_unacceptable_header_line variant trailer_line\<close>
  proof -
    from assms(4) block obtain bad_line where bad: \<open>bad_line \<in> set block_lines\<close> \<open>\<forall>name_value. \<not> parses_field_line bad_line name_value\<close> by auto
    have \<open>es_unacceptable_header_line variant (?bytes bad_line)\<close>
      using es_non_field_line_rejected[OF bad(2)] assms(2,3) bad(1)
      by (auto simp: es_unacceptable_header_line_def netty_bytes_of_string_def)
    with bad(1) block show ?thesis by auto
  qed
  have encoded: \<open>netty_ds_buffer st = ?bytes first_line @ 13 # 10 # (es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail)\<close>
    using assms(7) block es_encode_header_lines_of_octets[of rest]
    by (simp add: es_crlf_lines_def netty_bytes_of_string_def es_netty_byte_of_crlf)
  have length_bound: \<open>length rest + 2 \<le> length (es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail) + 1\<close>
    using es_encode_header_lines_length[of \<open>map ?bytes rest\<close>] nolf by auto
  obtain st1 outcome where step: \<open>netty_header_parser_step config st = (st1, outcome)\<close> by fastforce
  from es_header_parser_step_crlf_line[of \<open>?bytes first_line\<close> st _ config st1 outcome] nolf encoded step
  have \<open>(\<exists>exception. outcome = Netty_parse_throws exception) \<or>
      outcome = Netty_parse_line (?bytes first_line) \<and> netty_ds_buffer st1 = es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail\<close> by simp
  then show ?thesis
  proof (elim disjE conjE exE)
    fix exception assume \<open>outcome = Netty_parse_throws exception\<close>
    with step show ?thesis by (auto simp: netty_read_trailing_headers_def)
  next
    assume outcome: \<open>outcome = Netty_parse_line (?bytes first_line)\<close>
      \<open>netty_ds_buffer st1 = es_encode_header_lines (map ?bytes rest) @ ?bytes next_line @ 13 # 10 # ?bytes tail\<close>
    have \<open>\<exists>st2 exception. netty_read_trailing_headers_loop variant config (length (netty_ds_buffer st1) + 1) (st1\<lparr> netty_ds_trailer := Some (netty_trailer_so_far st1) \<rparr>)
        (?bytes first_line) = (st2, Netty_trailer_throws exception)\<close>
      by (rule es_trailer_loop_rejects[OF assms(1), where rest = \<open>map ?bytes rest\<close> and next_line = \<open>?bytes next_line\<close> and tail = \<open>?bytes tail\<close>])
         (use nolf nolf_next assms(6) outcome(2) length_bound unacceptable in \<open>auto simp: outcome(2) es_pending_header_unacceptable_def\<close>)
    then show ?thesis using step outcome(1) nolf by (auto simp: netty_read_trailing_headers_def)
  qed
qed

section \<open>4. Examples\<close>

text \<open>
  AF-09 on a dropped trailer: a @{verbatim \<open>Content-Length\<close>} trailer with a control character in its value. As shipped it is dropped unvalidated, with the fix it is rejected.
\<close>

definition es_trailer_example :: \<open>netty_decoder_variant \<Rightarrow> string \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>es_trailer_example variant name value =
    (let st = (netty_initial_decoder_state variant netty_elasticsearch_decoder_config)\<lparr> netty_ds_name := Some (netty_bytes_of_string name), netty_ds_value := value \<rparr>
     in (case netty_add_pending_trailer variant st [] of Netty_returns _ \<Rightarrow> True | Netty_throws _ \<Rightarrow> False))\<close>

lemma \<open>es_trailer_example netty_variant_as_shipped ''Content-Length'' ''1'' = True\<close> unfolding es_trailer_example_def by eval
lemma \<open>es_trailer_example netty_variant_as_shipped ''Content-Length'' [CHR 0x01] = True\<close> unfolding es_trailer_example_def by eval
lemma \<open>es_trailer_example netty_variant_assumed_fixes ''Content-Length'' [CHR 0x01] = False\<close> unfolding es_trailer_example_def by eval
lemma \<open>es_trailer_example netty_variant_assumed_fixes ''Content-Length'' ''1'' = True\<close> unfolding es_trailer_example_def by eval
lemma \<open>es_trailer_example netty_variant_assumed_fixes ''X-A'' [CHR 0x01] = False\<close> unfolding es_trailer_example_def by eval
lemma \<open>es_trailer_example netty_variant_assumed_fixes ''X-A'' ''v'' = True\<close> unfolding es_trailer_example_def by eval

end
