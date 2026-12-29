theory Initial_Stage
  imports Request_Line Line_Parser Leading_Lines
begin

section \<open>Stage READ_INITIAL: soundness of the request line (HttpObjectDecoder.decode, case SKIP_INITIAL_LINE_CHARS/READ_INITIAL)\<close>

text \<open>
  Overview, top-down. @{text decode_read_initial_sound}: when @{const netty_decode_read_initial} hands over (falls through to READ_HEADER) from a buffer
  @{text \<open>map netty_byte_of_octet inp\<close>}, the input is @{text \<open>repeated_crlf k @ l @ CRLF @ inp'\<close>} where
  \<^enum> the leading pairs are the AF-25 prefix (Section 1),
  \<^enum> @{text l}, the request line, starts with a non-control octet (the Java strict check in @{verbatim \<open>skipLineChars\<close>}) and ends in a non-whitespace
    non-control octet and has three grammar-conforming words (@{thm request_line_words_sound}, Section 2),
  \<^enum> the remaining buffer is @{text inp'} and the new state holds the request with that line.
  These are exactly the premises the profile needs for its @{const head_lines} / @{const es_profile_head_ok} on the first line.
\<close>

section \<open>1. The AF-25 skip leaves a buffer starting with a non-CR/LF octet\<close>

lemma skip_crlf_pairs_done_decomp:
  \<open>netty_skip_crlf_pairs_assumed_fix_af_25 B = (B', Netty_leading_lines_done) \<Longrightarrow>
    \<exists>k. B = soundness_crlf_ints k @ B' \<and> (B' = [] \<or> (hd B' \<noteq> 13 \<and> hd B' \<noteq> 10))\<close>
proof (induction B arbitrary: B' rule: netty_skip_crlf_pairs_assumed_fix_af_25.induct)
  case 1 then show ?case by (auto intro: exI[of _ 0])
next
  case (2 c rest)
  show ?case
  proof (cases \<open>c = 13\<close>)
    case c13: True
    show ?thesis
    proof (cases rest)
      case Nil then show ?thesis using 2 c13 by simp
    next
      case (Cons d rest2)
      show ?thesis
      proof (cases \<open>d = 10\<close>)
        case True
        with 2 c13 Cons have \<open>netty_skip_crlf_pairs_assumed_fix_af_25 rest2 = (B', Netty_leading_lines_done)\<close> by simp
        from 2(1)[OF c13 Cons True this] obtain k where \<open>rest2 = soundness_crlf_ints k @ B'\<close> \<open>B' = [] \<or> (hd B' \<noteq> 13 \<and> hd B' \<noteq> 10)\<close> by blast
        then show ?thesis using c13 Cons True by (intro exI[of _ \<open>Suc k\<close>]) simp
      next
        case False then show ?thesis using 2 c13 Cons by simp
      qed
    qed
  next
    case False
    then show ?thesis using 2 by (cases \<open>c = 10\<close>) (auto intro: exI[of _ 0])
  qed
qed

section \<open>2. Octets and signed bytes\<close>

lemma byte_octet_byte: \<open>netty_byte_of_octet (netty_octet_of_byte (netty_byte_of_octet c)) = netty_byte_of_octet c\<close>
  by (rule spec[of _ c], eval)

lemma cr_octet_of_byte: \<open>netty_octet_of_byte 13 = cr_octet\<close> and lf_octet_of_byte: \<open>netty_octet_of_byte 10 = lf_octet\<close>
  by eval+

lemma iso_control_iff: \<open>netty_character_is_iso_control (netty_byte_of_octet c mod 256) \<longleftrightarrow> netty_iso_control c\<close>
  unfolding netty_iso_control_def by (rule spec[of _ c], eval)

lemma byte_eq_cr_iff: \<open>netty_byte_of_octet c = 13 \<longleftrightarrow> c = cr_octet\<close> and byte_eq_lf_iff: \<open>netty_byte_of_octet c = 10 \<longleftrightarrow> c = lf_octet\<close>
  by (rule spec[of _ c], eval)+

section \<open>3. The line parser after the skip\<close>

lemma skip_line_chars_done_at_start:
  assumes \<open>netty_line_parser_skip_line_chars parser (c # R) (Some e) = (Netty_skip_done, rest)\<close> \<open>c \<noteq> 13\<close> \<open>c \<noteq> 10\<close>
  shows \<open>\<not> netty_character_is_iso_control (c mod 256) \<and> rest = c # R\<close>
proof -
  note a = assms(1)[unfolded netty_line_parser_skip_line_chars_def Let_def]
  obtain i where i: \<open>netty_for_each_byte netty_find_non_crlf (c # R) (min (netty_hp_max_length parser) (length (c # R))) = Some i\<close>
    using a by (cases \<open>netty_for_each_byte netty_find_non_crlf (c # R) (min (netty_hp_max_length parser) (length (c # R)))\<close>) (auto split: if_splits)
  from first_index_Some[OF i[unfolded netty_for_each_byte_def]]
  have
    ilt: \<open>i < length (take (min (netty_hp_max_length parser) (length (c # R))) (c # R))\<close>
    and imin: \<open>\<forall>j < i. netty_find_non_crlf (take (min (netty_hp_max_length parser) (length (c # R))) (c # R) ! j)\<close> by auto
  have i0: \<open>i = 0\<close>
  proof (rule ccontr)
    assume \<open>i \<noteq> 0\<close>
    from imin[rule_format, of 0] this ilt show False using assms(2,3) by (auto simp: netty_find_non_crlf_def)
  qed
  from a have \<open>(if netty_character_is_iso_control ((c # R) ! i mod 256) then (Netty_skip_throws e, c # R) else (Netty_skip_done, drop i (c # R))) = (Netty_skip_done, rest)\<close>
    by (simp only: i option.case)
  then show ?thesis using i0 by (auto split: if_splits)
qed

lemma line_parser_parse_skipping_line:
  assumes \<open>netty_line_parser_parse parser True (c # R) (Some e) = r\<close>
    \<open>c \<noteq> 13\<close> \<open>c \<noteq> 10\<close> \<open>netty_pr_outcome (netty_lpr_parse r) = Netty_parse_line line\<close>
  shows \<open>\<not> netty_character_is_iso_control (c mod 256) \<and> netty_lpr_skipping r = False
    \<and> c # R = line @ [13, 10] @ netty_pr_remaining (netty_lpr_parse r) \<and> 10 \<notin> set line\<close>
proof -
  obtain st rest where sk: \<open>netty_line_parser_skip_line_chars (netty_header_parser_reset parser) (c # R) (Some e) = (st, rest)\<close> by (cases \<open>netty_line_parser_skip_line_chars (netty_header_parser_reset parser) (c # R) (Some e)\<close>)
  note a = assms(1)[unfolded netty_line_parser_parse_def Let_def]
  show ?thesis
  proof (cases st)
    case Netty_skip_done
    from skip_line_chars_done_at_start[OF sk[unfolded Netty_skip_done] assms(2,3)]
    have nc: \<open>\<not> netty_character_is_iso_control (c mod 256)\<close> \<open>rest = c # R\<close> by auto
    have r: \<open>r = \<lparr> netty_lpr_parse = netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) (c # R) (Some e), netty_lpr_skipping = False \<rparr>\<close>
      using a sk Netty_skip_done nc(2) by simp
    from header_parser_parse_line_sound[of netty_line_parser_new_exception \<open>netty_header_parser_reset parser\<close> \<open>c # R\<close> e line] assms(4) r nc
    show ?thesis by simp
  next
    case Netty_skip_buffer_exhausted
    then have \<open>r = \<lparr> netty_lpr_parse = \<lparr> netty_pr_outcome = Netty_parse_incomplete, netty_pr_remaining = rest, netty_pr_parser = netty_header_parser_reset parser \<rparr>, netty_lpr_skipping = True \<rparr>\<close>
      using a sk by (simp add: eq_commute)
    then show ?thesis using assms(4) by simp
  next
    case (Netty_skip_throws x)
    then have \<open>r = \<lparr> netty_lpr_parse = \<lparr> netty_pr_outcome = Netty_parse_throws x, netty_pr_remaining = rest, netty_pr_parser = netty_header_parser_reset parser \<rparr>, netty_lpr_skipping = True \<rparr>\<close>
      using a sk by (simp add: eq_commute)
    then show ?thesis using assms(4) by simp
  qed
qed

section \<open>4. The stage theorem\<close>

lemma read_initial_after_skip:
  assumes \<open>netty_fix_leading_empty_lines fixes\<close> \<open>netty_ds_state st0 = Netty_skip_initial_line_chars\<close>
    \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (netty_ds_buffer st0) = (B', Netty_leading_lines_done)\<close>
  shows \<open>netty_decode_read_initial fixes config st0 =
    (let r = netty_line_parser_parse (netty_ds_line_parser st0) True B' (netty_default_strict_crlf_check config);
         p = netty_lpr_parse r;
         st1 = st0\<lparr> netty_ds_buffer := netty_pr_remaining p, netty_ds_line_parser := netty_pr_parser p,
                    netty_ds_state := (if \<not> netty_lpr_skipping r then Netty_read_initial else netty_ds_state st0) \<rparr>
     in (case netty_pr_outcome p of
           Netty_parse_incomplete \<Rightarrow> Netty_decode_done st1 []
         | Netty_parse_throws e \<Rightarrow> netty_decode_failed (netty_invalid_message st1 e)
         | Netty_parse_line line \<Rightarrow>
             (case netty_split_initial_line netty_is_decoding_request line of
                Netty_throws e \<Rightarrow> netty_decode_failed (netty_invalid_message st1 e)
              | Netty_returns initial_line \<Rightarrow>
                  (case netty_request_decoder_create_message fixes initial_line of
                     Netty_throws e \<Rightarrow> netty_decode_failed (netty_invalid_message st1 e)
                   | Netty_returns req_line \<Rightarrow>
                       Netty_decode_falls_through
                         (st1\<lparr> netty_ds_message := Some (netty_new_request req_line), netty_ds_state := Netty_read_header \<rparr>) []))))\<close>
  using assms by (simp add: netty_decode_read_initial_def Let_def cong: if_cong)

theorem decode_read_initial_sound:
  assumes \<open>netty_fix_leading_empty_lines fixes\<close> \<open>netty_fix_request_target fixes\<close> \<open>netty_fix_http_version fixes\<close>
    \<open>netty_config_strict_line_parsing config\<close>
    \<open>netty_ds_state st0 = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st0 = map netty_byte_of_octet inp\<close>
    \<open>netty_decode_read_initial fixes config st0 = Netty_decode_falls_through st1 out\<close>
  shows \<open>\<exists>k l w0 w1 w2 rl inp'. inp = repeated_crlf k @ l @ crlf_s @ inp' \<and> netty_ds_buffer st1 = map netty_byte_of_octet inp'
      \<and> out = [] \<and> netty_ds_state st1 = Netty_read_header \<and> netty_ds_message st1 = Some (netty_new_request rl)
      \<and> \<not> netty_iso_control (hd l)
      \<and> l \<noteq> [] \<and> \<not> netty_control_or_whitespace (last l) \<and> split_words_acc [] l = [w0, w1, w2]
      \<and> w0 \<in> lang method \<and> w1 \<in> lang request_target \<and> (w2 = ''HTTP/1.0'' \<or> w2 = ''HTTP/1.1'')
      \<and> netty_request_decoder_create_message fixes (w0, w1, w2) = Netty_returns rl\<close>
proof -
  obtain B' S where lead: \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (netty_ds_buffer st0) = (B', S)\<close> by fastforce
  show ?thesis
  proof (cases S)
    case Netty_leading_lines_rejected
    with assms(1,5,7) lead show ?thesis by (simp add: netty_decode_read_initial_def netty_decode_failed_def Let_def)
  next
    case Netty_leading_lines_waiting
    with assms(1,5,7) lead show ?thesis by (simp add: netty_decode_read_initial_def Let_def)
  next
    case Netty_leading_lines_done
    note lead = lead[unfolded Netty_leading_lines_done]
    from skip_crlf_pairs_done_decomp[OF lead] obtain k where
      Bk: \<open>netty_ds_buffer st0 = soundness_crlf_ints k @ B'\<close> and B'hd: \<open>B' = [] \<or> (hd B' \<noteq> 13 \<and> hd B' \<noteq> 10)\<close> by blast
    note ok = assms(7)[unfolded read_initial_after_skip[OF assms(1,5) lead], unfolded Let_def]
    define r where rdef: \<open>r = netty_line_parser_parse (netty_ds_line_parser st0) True B' (netty_default_strict_crlf_check config)\<close>
    note ok = ok[folded rdef]
    obtain line where line: \<open>netty_pr_outcome (netty_lpr_parse r) = Netty_parse_line line\<close>
      using ok by (cases \<open>netty_pr_outcome (netty_lpr_parse r)\<close>) (auto simp: netty_decode_failed_def)
    obtain c R where B': \<open>B' = c # R\<close> \<open>c \<noteq> 13\<close> \<open>c \<noteq> 10\<close>
    proof (cases B')
      case Nil
      with rdef line show thesis by (simp add: netty_line_parser_parse_def Let_def)
    next
      case (Cons c R) with B'hd that show thesis by auto
    qed
    from assms(4) have strict: \<open>netty_default_strict_crlf_check config = Some Invalid_line_separator_exception\<close>
      by (simp add: netty_default_strict_crlf_check_def)
    from line_parser_parse_skipping_line[OF rdef[symmetric, unfolded B' strict] B'(2,3) line]
    have
      nic: \<open>\<not> netty_character_is_iso_control (c mod 256)\<close> and skp: \<open>\<not> netty_lpr_skipping r\<close>
      and cons: \<open>c # R = line @ [13, 10] @ netty_pr_remaining (netty_lpr_parse r)\<close> by auto
    obtain w0 w1 w2 where sp: \<open>netty_split_initial_line True line = Netty_returns (w0, w1, w2)\<close>
      using ok line by (cases \<open>netty_split_initial_line True line\<close>) (auto simp: netty_decode_failed_def netty_is_decoding_request_def split: prod.splits)
    obtain rl where cm: \<open>netty_request_decoder_create_message fixes (w0, w1, w2) = Netty_returns rl\<close>
      using ok line sp by (cases \<open>netty_request_decoder_create_message fixes (w0, w1, w2)\<close>) (auto simp: netty_decode_failed_def netty_is_decoding_request_def)
    have st1: \<open>out = [] \<and> netty_ds_state st1 = Netty_read_header \<and> netty_ds_message st1 = Some (netty_new_request rl)
        \<and> netty_ds_buffer st1 = netty_pr_remaining (netty_lpr_parse r)\<close>
      using ok line sp cm skp by (auto simp: netty_decode_failed_def netty_is_decoding_request_def)
    define rem where \<open>rem = netty_pr_remaining (netty_lpr_parse r)\<close>
    have all: \<open>\<forall>x \<in> set (map netty_byte_of_octet inp). netty_byte_of_octet (netty_octet_of_byte x) = x\<close>
      using byte_octet_byte by auto
    have whole: \<open>map netty_byte_of_octet inp = soundness_crlf_ints k @ line @ [13, 10] @ rem\<close>
      using assms(6) Bk cons B'(1) unfolding rem_def by simp
    have lsub: \<open>\<forall>x \<in> set line. netty_byte_of_octet (netty_octet_of_byte x) = x\<close>
      and rsub: \<open>\<forall>x \<in> set rem. netty_byte_of_octet (netty_octet_of_byte x) = x\<close>
      using all whole by auto
    have mapline: \<open>map netty_byte_of_octet (map netty_octet_of_byte line) = line\<close>
      using lsub by (induction line) auto
    have maprem: \<open>map netty_byte_of_octet (map netty_octet_of_byte rem) = rem\<close>
      using rsub by (induction rem) auto
    have crl: \<open>map netty_octet_of_byte (soundness_crlf_ints k) = repeated_crlf k\<close>
      by (induction k) (simp_all add: repeated_crlf_def cr_octet_of_byte lf_octet_of_byte)
    have inp: \<open>inp = repeated_crlf k @ map netty_octet_of_byte line @ crlf_s @ map netty_octet_of_byte rem\<close>
    proof -
      have \<open>inp = map netty_octet_of_byte (map netty_byte_of_octet inp)\<close>
        by (simp add: netty_octet_byte_roundtrip comp_def)
      also have \<open>\<dots> = map netty_octet_of_byte (soundness_crlf_ints k @ line @ [13, 10] @ rem)\<close> by (simp only: whole)
      finally show ?thesis by (simp add: crl cr_octet_of_byte lf_octet_of_byte)
    qed
    have sp': \<open>netty_split_initial_line True (map netty_byte_of_octet (map netty_octet_of_byte line)) = Netty_returns (w0, w1, w2)\<close>
      by (subst mapline) (rule sp)
    note sound = request_line_words_sound[OF assms(2,3) sp' cm]
    from sound have lne: \<open>line \<noteq> []\<close> using mapline by auto
    then obtain R' where lineeq: \<open>line = c # R'\<close> using cons B'(1) by (cases line) auto
    have hdl: \<open>\<not> netty_iso_control (hd (map netty_octet_of_byte line))\<close>
    proof -
      have cc: \<open>netty_byte_of_octet (netty_octet_of_byte c) = c\<close> using lsub lineeq by auto
      from nic have \<open>\<not> netty_character_is_iso_control (netty_byte_of_octet (netty_octet_of_byte c) mod 256)\<close> using cc by simp
      then show ?thesis using lineeq iso_control_iff by simp
    qed
    have bufeq: \<open>netty_ds_buffer st1 = map netty_byte_of_octet (map netty_octet_of_byte rem)\<close>
      using st1 maprem unfolding rem_def by simp
    show ?thesis
      apply (rule exI[of _ k], rule exI[of _ \<open>map netty_octet_of_byte line\<close>], rule exI[of _ w0], rule exI[of _ w1], rule exI[of _ w2],
          rule exI[of _ rl], rule exI[of _ \<open>map netty_octet_of_byte rem\<close>])
      using inp bufeq st1 hdl sound cm by blast
  qed
qed

end
