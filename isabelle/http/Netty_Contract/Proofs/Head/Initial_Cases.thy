theory Initial_Cases
  imports Head_Cases Initial_Stage Soundness_Defs
begin

section \<open>Overview\<close>

text \<open>
  All outcomes of @{const netty_decode_read_initial} (the states SKIP_INITIAL_LINE_CHARS and READ_INITIAL of HttpObjectDecoder.decode), for the invariant of the soundness proof:
  @{text decode_read_initial_cases} below, for a decoder that has so far consumed only empty lines. Three outcomes: it waits (keeping the buffer
  as it is, minus the empty lines it skipped, AF-25); it fails (BAD_MESSAGE, one failure request object); or it hands the request line over, with the lexical facts of
  @{const soundness_request_line_ok}, to the header phase. Section 1: the empty lines. Section 2: what the line parser does with a buffer that starts with a line octet. Section 3: the theorem.
\<close>

section \<open>1. The empty lines that AF-25 skips\<close>

lemma skip_pairs_cases:
  \<open>\<exists>k. B = soundness_crlf_ints k @ fst (netty_skip_crlf_pairs_assumed_fix_af_25 B) \<and>
    (snd (netty_skip_crlf_pairs_assumed_fix_af_25 B) = Netty_leading_lines_done \<longrightarrow>
       fst (netty_skip_crlf_pairs_assumed_fix_af_25 B) = [] \<or> (hd (fst (netty_skip_crlf_pairs_assumed_fix_af_25 B)) \<noteq> 13 \<and> hd (fst (netty_skip_crlf_pairs_assumed_fix_af_25 B)) \<noteq> 10)) \<and>
    (snd (netty_skip_crlf_pairs_assumed_fix_af_25 B) = Netty_leading_lines_waiting \<longrightarrow> fst (netty_skip_crlf_pairs_assumed_fix_af_25 B) = [13])\<close>
proof (induction B rule: netty_skip_crlf_pairs_assumed_fix_af_25.induct)
  case 1 then show ?case by (auto intro: exI[of _ 0])
next
  case (2 c rest)
  show ?case
  proof (cases \<open>c = 13\<close>)
    case c13: True
    show ?thesis
    proof (cases rest)
      case Nil then show ?thesis using c13 by (auto intro: exI[of _ 0])
    next
      case (Cons d rest2)
      show ?thesis
      proof (cases \<open>d = 10\<close>)
        case True
        from 2(1)[OF c13 Cons True] obtain k where \<open>rest2 = soundness_crlf_ints k @ fst (netty_skip_crlf_pairs_assumed_fix_af_25 rest2)\<close> by blast
        with 2(1)[OF c13 Cons True] True c13 Cons show ?thesis by (auto intro: exI[of _ \<open>Suc k\<close>])
      next
        case False then show ?thesis using c13 Cons by (auto intro: exI[of _ 0])
      qed
    qed
  next
    case False
    then show ?thesis by (cases \<open>c = 10\<close>) (auto intro: exI[of _ 0])
  qed
qed

section \<open>2. The line parser on a buffer that starts with a line octet\<close>

lemma skip_line_chars_start:
  assumes \<open>c \<noteq> 13\<close> \<open>c \<noteq> 10\<close>
  shows \<open>(\<exists>x rest. netty_line_parser_skip_line_chars parser (c # R) (Some e) = (Netty_skip_throws x, rest)) \<or>
    (netty_line_parser_skip_line_chars parser (c # R) (Some e) = (Netty_skip_done, c # R) \<and> \<not> netty_character_is_iso_control (c mod 256))\<close>
proof (cases \<open>netty_hp_max_length parser = 0\<close>)
  case True
  then show ?thesis by (auto simp: netty_line_parser_skip_line_chars_def Let_def netty_for_each_byte_def netty_first_index_def)
next
  case False
  then have f: \<open>netty_for_each_byte netty_find_non_crlf (c # R) (min (netty_hp_max_length parser) (length (c # R))) = Some 0\<close>
    using assms by (cases \<open>netty_hp_max_length parser\<close>) (auto simp: netty_for_each_byte_def netty_first_index_def netty_find_non_crlf_def)
  then show ?thesis by (auto simp: netty_line_parser_skip_line_chars_def Let_def)
qed

lemma line_parser_parse_start_outcome:
  fixes lp e skipping B' c R
  assumes \<open>B' = [] \<or> (B' = c # R \<and> c \<noteq> 13 \<and> c \<noteq> 10)\<close>
    \<open>B' = c # R \<Longrightarrow> \<not> skipping \<Longrightarrow> \<not> netty_character_is_iso_control (c mod 256)\<close>
  defines \<open>r \<equiv> netty_line_parser_parse lp skipping B' (Some e)\<close>
  shows \<open>(netty_pr_outcome (netty_lpr_parse r) = Netty_parse_incomplete \<longrightarrow>
      netty_pr_remaining (netty_lpr_parse r) = B' \<and> netty_lpr_skipping r = (skipping \<and> B' = []) \<and>
      (B' = c # R \<longrightarrow> \<not> netty_character_is_iso_control (c mod 256)))
    \<and> (\<forall>line. netty_pr_outcome (netty_lpr_parse r) = Netty_parse_line line \<longrightarrow>
      B' = line @ [13, 10] @ netty_pr_remaining (netty_lpr_parse r) \<and> 10 \<notin> set line \<and> \<not> netty_lpr_skipping r \<and>
      line \<noteq> [] \<and> B' = c # R \<and> hd line = c \<and> \<not> netty_character_is_iso_control (c mod 256))\<close>
proof (cases \<open>B' = []\<close>)
  case True
  then show ?thesis by (simp add: r_def netty_line_parser_parse_def Let_def)
next
  case False
  with assms(1) have B': \<open>B' = c # R\<close> \<open>c \<noteq> 13\<close> \<open>c \<noteq> 10\<close> by auto
  define lp' where \<open>lp' = netty_header_parser_reset lp\<close>
  have hp: \<open>netty_lpr_skipping r = False \<and> netty_lpr_parse r = netty_header_parser_parse netty_line_parser_new_exception lp' (c # R) (Some e)
      \<or> (\<exists>x. netty_pr_outcome (netty_lpr_parse r) = Netty_parse_throws x)\<close>
  proof (cases skipping)
    case False
    then show ?thesis using B' by (simp add: r_def netty_line_parser_parse_def Let_def lp'_def)
  next
    case True
    from skip_line_chars_start[OF B'(2,3), of lp' R e]
    show ?thesis
    proof
      assume \<open>\<exists>x rest. netty_line_parser_skip_line_chars lp' (c # R) (Some e) = (Netty_skip_throws x, rest)\<close>
      then show ?thesis using True B' by (auto simp: r_def netty_line_parser_parse_def Let_def lp'_def)
    next
      assume \<open>netty_line_parser_skip_line_chars lp' (c # R) (Some e) = (Netty_skip_done, c # R) \<and> \<not> netty_character_is_iso_control (c mod 256)\<close>
      then show ?thesis using True B' by (auto simp: r_def netty_line_parser_parse_def Let_def lp'_def)
    qed
  qed
  have nic: \<open>\<not> netty_character_is_iso_control (c mod 256)\<close> if \<open>\<And>x. netty_pr_outcome (netty_lpr_parse r) \<noteq> Netty_parse_throws x\<close>
  proof (cases skipping)
    case False then show ?thesis using assms(2) B' by simp
  next
    case True
    from skip_line_chars_start[OF B'(2,3), of lp' R e]
    show ?thesis
    proof
      assume \<open>\<exists>x rest. netty_line_parser_skip_line_chars lp' (c # R) (Some e) = (Netty_skip_throws x, rest)\<close>
      then obtain x rest where sk: \<open>netty_line_parser_skip_line_chars lp' (c # R) (Some e) = (Netty_skip_throws x, rest)\<close> by blast
      then have \<open>netty_pr_outcome (netty_lpr_parse r) = Netty_parse_throws x\<close> using True B' by (simp add: r_def netty_line_parser_parse_def Let_def lp'_def)
      with that[of x] show ?thesis by simp
    next
      assume \<open>netty_line_parser_skip_line_chars lp' (c # R) (Some e) = (Netty_skip_done, c # R) \<and> \<not> netty_character_is_iso_control (c mod 256)\<close>
      then show ?thesis by simp
    qed
  qed
  show ?thesis
  proof (intro conjI impI allI)
    assume inc: \<open>netty_pr_outcome (netty_lpr_parse r) = Netty_parse_incomplete\<close>
    with hp have h: \<open>netty_lpr_skipping r = False\<close> \<open>netty_lpr_parse r = netty_header_parser_parse netty_line_parser_new_exception lp' (c # R) (Some e)\<close> by auto
    from header_parser_parse_incomplete_remaining[of netty_line_parser_new_exception lp' \<open>c # R\<close> \<open>Some e\<close>] inc h(2)
    show \<open>netty_pr_remaining (netty_lpr_parse r) = B'\<close> using B' by simp
    show \<open>netty_lpr_skipping r = (skipping \<and> B' = [])\<close> using h(1) B' by simp
    show \<open>B' = c # R \<Longrightarrow> \<not> netty_character_is_iso_control (c mod 256)\<close> by (intro nic) (simp add: inc)
  next
    fix line assume ln: \<open>netty_pr_outcome (netty_lpr_parse r) = Netty_parse_line line\<close>
    with hp have h: \<open>netty_lpr_skipping r = False\<close> \<open>netty_lpr_parse r = netty_header_parser_parse netty_line_parser_new_exception lp' (c # R) (Some e)\<close> by auto
    from header_parser_parse_line_sound[of netty_line_parser_new_exception lp' \<open>c # R\<close> e line] ln h(2)
    have sd: \<open>c # R = line @ [13, 10] @ netty_pr_remaining (netty_lpr_parse r)\<close> \<open>10 \<notin> set line\<close> by auto
    have \<open>line \<noteq> []\<close> using sd(1) B'(2) by (cases line) auto
    then have \<open>hd line = c\<close> using sd(1) by (cases line) auto
    show \<open>B' = line @ [13, 10] @ netty_pr_remaining (netty_lpr_parse r)\<close> using sd(1) B' by simp
    show \<open>10 \<notin> set line\<close> by fact
    show \<open>\<not> netty_lpr_skipping r\<close> using h(1) by simp
    show \<open>line \<noteq> []\<close> by fact
    show \<open>B' = c # R\<close> by fact
    show \<open>hd line = c\<close> by fact
    show \<open>\<not> netty_character_is_iso_control (c mod 256)\<close> by (intro nic) (simp add: ln)
  qed
qed

lemma line_parser_parse_start:
  fixes lp e skipping B' c R
  assumes \<open>B' = [] \<or> (B' = c # R \<and> c \<noteq> 13 \<and> c \<noteq> 10)\<close>
    \<open>B' = c # R \<Longrightarrow> \<not> skipping \<Longrightarrow> \<not> netty_character_is_iso_control (c mod 256)\<close>
  shows \<open>(netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse lp skipping B' (Some e))) = Netty_parse_incomplete \<longrightarrow>
      netty_pr_remaining (netty_lpr_parse (netty_line_parser_parse lp skipping B' (Some e))) = B' \<and>
      netty_lpr_skipping (netty_line_parser_parse lp skipping B' (Some e)) = (skipping \<and> B' = []) \<and>
      (B' = c # R \<longrightarrow> \<not> netty_character_is_iso_control (c mod 256)))
    \<and> (\<forall>line. netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse lp skipping B' (Some e))) = Netty_parse_line line \<longrightarrow>
      B' = line @ [13, 10] @ netty_pr_remaining (netty_lpr_parse (netty_line_parser_parse lp skipping B' (Some e))) \<and> 10 \<notin> set line \<and>
      \<not> netty_lpr_skipping (netty_line_parser_parse lp skipping B' (Some e)) \<and>
      line \<noteq> [] \<and> B' = c # R \<and> hd line = c \<and> \<not> netty_character_is_iso_control (c mod 256))\<close>
  by (rule line_parser_parse_start_outcome[OF assms])

section \<open>3. The theorem\<close>

definition soundness_read_initial_first_ok :: \<open>int \<Rightarrow> bool\<close> where
  \<open>soundness_read_initial_first_ok c \<longleftrightarrow> c \<noteq> 13 \<and> c \<noteq> 10 \<and> \<not> netty_character_is_iso_control (c mod 256)\<close>

text \<open>
  The cases of @{const netty_decode_read_initial} with the leading-lines result @{text leading} as a parameter.
\<close>

definition soundness_read_initial_leading :: \<open>netty_assumed_fixes \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<times> netty_leading_lines_status\<close> where
  \<open>soundness_read_initial_leading fixes st0 =
    (if netty_fix_leading_empty_lines fixes \<and> netty_ds_state st0 = Netty_skip_initial_line_chars
     then netty_skip_crlf_pairs_assumed_fix_af_25 (netty_ds_buffer st0) else (netty_ds_buffer st0, Netty_leading_lines_done))\<close>

definition soundness_read_initial_after ::
  \<open>netty_assumed_fixes \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_leading_lines_status \<Rightarrow> netty_decode_outcome\<close> where
  \<open>soundness_read_initial_after fixes config st leading =
    (case leading of
           Netty_leading_lines_rejected \<Rightarrow>
             netty_decode_failed (netty_invalid_message st (Illegal_argument_exception ''AF-25: bare CR or LF before the request line''))
         | Netty_leading_lines_waiting \<Rightarrow> Netty_decode_done st []
         | Netty_leading_lines_done \<Rightarrow>
    (let skipping = (netty_ds_state st = Netty_skip_initial_line_chars);
         r = netty_line_parser_parse (netty_ds_line_parser st) skipping (netty_ds_buffer st) (netty_default_strict_crlf_check config);
         p = netty_lpr_parse r;
         st1 = st\<lparr> netty_ds_buffer := netty_pr_remaining p, netty_ds_line_parser := netty_pr_parser p,
                    netty_ds_state := (if skipping \<and> \<not> netty_lpr_skipping r then Netty_read_initial else netty_ds_state st) \<rparr>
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
                         (st1\<lparr> netty_ds_message := Some (netty_new_request req_line),
                                netty_ds_state := Netty_read_header \<rparr>) [])))))\<close>

lemma read_initial_is_ri_after:
  \<open>netty_decode_read_initial fixes config st0 =
    soundness_read_initial_after fixes config (st0\<lparr> netty_ds_buffer := fst (soundness_read_initial_leading fixes st0) \<rparr>) (snd (soundness_read_initial_leading fixes st0))\<close>
  by (simp add: netty_decode_read_initial_def soundness_read_initial_after_def soundness_read_initial_leading_def Let_def)

theorem decode_read_initial_cases:
  assumes \<open>netty_fix_leading_empty_lines fixes\<close> \<open>netty_fix_request_target fixes\<close> \<open>netty_fix_http_version fixes\<close>
    \<open>netty_config_strict_line_parsing config\<close> \<open>netty_ds_message st0 = None\<close>
    \<open>netty_ds_state st0 = Netty_skip_initial_line_chars \<or> netty_ds_state st0 = Netty_read_initial\<close>
    \<open>netty_ds_state st0 = Netty_read_initial \<Longrightarrow> \<exists>c R. netty_ds_buffer st0 = c # R \<and> soundness_read_initial_first_ok c\<close>
    \<open>netty_ds_buffer st0 = map netty_byte_of_octet inp\<close> \<open>netty_decode_read_initial fixes config st0 = r\<close>
  shows \<open>(\<exists>k inp' lp s. r = Netty_decode_done (st0\<lparr> netty_ds_buffer := map netty_byte_of_octet inp', netty_ds_line_parser := lp, netty_ds_state := s \<rparr>) [] \<and>
        inp = repeated_crlf k @ inp' \<and> (netty_ds_state st0 = Netty_read_initial \<longrightarrow> k = 0) \<and>
        ((s = Netty_skip_initial_line_chars \<and> netty_ds_state st0 = Netty_skip_initial_line_chars \<and> (inp' = [] \<or> inp' = [cr_octet])) \<or>
         (s = Netty_read_initial \<and> (\<exists>c R. map netty_byte_of_octet inp' = c # R \<and> soundness_read_initial_first_ok c))))
    \<or> (\<exists>ex lp. r = Netty_decode_done (st0\<lparr> netty_ds_line_parser := lp, netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>)
          [Netty_http_request_object (netty_create_invalid_message\<lparr> netty_req_result := Netty_decoder_failure ex \<rparr>)])
    \<or> (\<exists>k l w0 w1 w2 rl inp' lp. r = Netty_decode_falls_through
          (st0\<lparr> netty_ds_buffer := map netty_byte_of_octet inp', netty_ds_line_parser := lp, netty_ds_state := Netty_read_header,
                 netty_ds_message := Some (netty_new_request rl) \<rparr>) [] \<and>
        inp = repeated_crlf k @ l @ crlf_s @ inp' \<and> (netty_ds_state st0 = Netty_read_initial \<longrightarrow> k = 0) \<and>
        soundness_request_line_ok l w0 w1 w2 \<and> soundness_rl_ok rl w0 w1 w2)\<close>
proof -
  let ?goal = ?thesis
  note nb = assms(8)
  have strict: \<open>netty_default_strict_crlf_check config = Some Invalid_line_separator_exception\<close>
    using assms(4) by (simp add: netty_default_strict_crlf_check_def)
  obtain B' S k where lead:
    \<open>(if netty_fix_leading_empty_lines fixes \<and> netty_ds_state st0 = Netty_skip_initial_line_chars
       then netty_skip_crlf_pairs_assumed_fix_af_25 (netty_ds_buffer st0) else (netty_ds_buffer st0, Netty_leading_lines_done)) = (B', S)\<close>
    \<open>netty_ds_buffer st0 = soundness_crlf_ints k @ B'\<close> \<open>netty_ds_state st0 = Netty_read_initial \<Longrightarrow> k = 0 \<and> S = Netty_leading_lines_done\<close>
    \<open>S = Netty_leading_lines_done \<Longrightarrow> B' = [] \<or> (\<exists>c R. B' = c # R \<and> c \<noteq> 13 \<and> c \<noteq> 10)\<close>
    \<open>netty_ds_state st0 = Netty_read_initial \<Longrightarrow> S = Netty_leading_lines_done \<Longrightarrow> \<exists>c R. B' = c # R \<and> soundness_read_initial_first_ok c\<close>
    \<open>S = Netty_leading_lines_waiting \<Longrightarrow> B' = [13]\<close>
  proof (cases \<open>netty_ds_state st0 = Netty_skip_initial_line_chars\<close>)
    case True
    obtain B1 S1 where L: \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (netty_ds_buffer st0) = (B1, S1)\<close> by fastforce
    from skip_pairs_cases[of \<open>netty_ds_buffer st0\<close>] L
    obtain k where k: \<open>netty_ds_buffer st0 = soundness_crlf_ints k @ B1\<close>
      \<open>S1 = Netty_leading_lines_done \<Longrightarrow> B1 = [] \<or> (hd B1 \<noteq> 13 \<and> hd B1 \<noteq> 10)\<close> \<open>S1 = Netty_leading_lines_waiting \<Longrightarrow> B1 = [13]\<close> by auto
    have k4: \<open>S1 = Netty_leading_lines_done \<Longrightarrow> B1 = [] \<or> (\<exists>c R. B1 = c # R \<and> c \<noteq> 13 \<and> c \<noteq> 10)\<close>
      using k(2) by (cases B1) auto
    show ?thesis
      by (rule that[of B1 S1 k]) (use True assms(1) L k k4 in simp_all)
  next
    case False
    with assms(6,7) obtain c R where \<open>netty_ds_buffer st0 = c # R\<close> \<open>soundness_read_initial_first_ok c\<close> by auto
    then show ?thesis using False assms(6) by (intro that[of \<open>netty_ds_buffer st0\<close> Netty_leading_lines_done 0]) (auto simp: soundness_read_initial_first_ok_def)
  qed
  note res = assms(9)
  have lead1: \<open>soundness_read_initial_leading fixes st0 = (B', S)\<close> using lead(1) by (simp add: soundness_read_initial_leading_def)
  obtain stB where stB_def: \<open>stB = st0\<lparr> netty_ds_buffer := B' \<rparr>\<close> by blast
  have ri: \<open>soundness_read_initial_after fixes config stB S = r\<close> using res read_initial_is_ri_after lead1 stB_def by simp
  from nb lead(2) have \<open>map netty_byte_of_octet inp = soundness_crlf_ints k @ B'\<close> by simp
  from bytes_split_crlf[OF this] obtain inp0 where inp0: \<open>inp = repeated_crlf k @ inp0\<close> \<open>map netty_byte_of_octet inp0 = B'\<close> by blast
  have sB: \<open>netty_ds_state stB = netty_ds_state st0\<close> \<open>netty_ds_line_parser stB = netty_ds_line_parser st0\<close> \<open>netty_ds_buffer stB = B'\<close>
    \<open>netty_ds_message stB = None\<close> using assms(5) by (simp_all add: stB_def)
  have inv: \<open>\<And>e st. netty_ds_message st = None \<Longrightarrow> netty_invalid_message st e =
      (st\<lparr> netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>,
       [Netty_http_request_object (netty_create_invalid_message\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)])\<close>
    by (simp add: netty_invalid_message_def)
  have badrec: \<open>\<And>lp. stB\<lparr> netty_ds_line_parser := lp, netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr> =
      st0\<lparr> netty_ds_line_parser := lp, netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>\<close>
    by (simp add: stB_def)
  have badrec0: \<open>stB\<lparr> netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr> =
      st0\<lparr> netty_ds_line_parser := netty_ds_line_parser st0, netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>\<close>
    by (simp add: stB_def)
  show ?thesis
  proof (cases S)
    case Netty_leading_lines_rejected
    then have \<open>r = Netty_decode_done (st0\<lparr> netty_ds_line_parser := netty_ds_line_parser st0, netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>)
          [Netty_http_request_object (netty_create_invalid_message\<lparr> netty_req_result := Netty_decoder_failure (Illegal_argument_exception ''AF-25: bare CR or LF before the request line'') \<rparr>)]\<close>
      using ri sB(4) by (simp add: soundness_read_initial_after_def netty_decode_failed_def inv badrec0)
    then show ?thesis by blast
  next
    case Netty_leading_lines_waiting
    with lead(6) have B: \<open>B' = [13]\<close> by simp
    with lead(3) Netty_leading_lines_waiting have st: \<open>netty_ds_state st0 = Netty_skip_initial_line_chars\<close> using assms(6) by auto
    have inp0': \<open>inp0 = [cr_octet]\<close> using inp0(2) B by (cases inp0) (auto simp: byte_eq_cr_iff)
    have rr: \<open>r = Netty_decode_done (st0\<lparr> netty_ds_buffer := map netty_byte_of_octet inp0, netty_ds_line_parser := netty_ds_line_parser st0, netty_ds_state := Netty_skip_initial_line_chars \<rparr>) []\<close>
      using ri Netty_leading_lines_waiting inp0(2) st by (cases st0) (simp add: soundness_read_initial_after_def stB_def)
    show ?thesis
      by (rule disjI1, rule exI[of _ k], rule exI[of _ inp0], rule exI[of _ \<open>netty_ds_line_parser st0\<close>], rule exI[of _ Netty_skip_initial_line_chars])
         (use rr inp0 inp0' st in auto)
  next
    case Netty_leading_lines_done
    obtain c R where cR: \<open>B' = [] \<or> (B' = c # R \<and> c \<noteq> 13 \<and> c \<noteq> 10)\<close>
      using lead(4) Netty_leading_lines_done by (cases B') auto
    define skipping where \<open>skipping = (netty_ds_state st0 = Netty_skip_initial_line_chars)\<close>
    have nic: \<open>B' = c # R \<Longrightarrow> \<not> skipping \<Longrightarrow> \<not> netty_character_is_iso_control (c mod 256)\<close>
      using lead(5) Netty_leading_lines_done assms(6) by (auto simp: skipping_def soundness_read_initial_first_ok_def)
    obtain r0 where r0_def: \<open>r0 = netty_line_parser_parse (netty_ds_line_parser st0) skipping B' (Some Invalid_line_separator_exception)\<close> by blast
    note lpp = line_parser_parse_start[OF cR nic, where lp = \<open>netty_ds_line_parser st0\<close> and e = Invalid_line_separator_exception and skipping = skipping, folded r0_def]
    define lp0 where \<open>lp0 = netty_pr_parser (netty_lpr_parse r0)\<close>
    define rem0 where \<open>rem0 = netty_pr_remaining (netty_lpr_parse r0)\<close>
    define s1 where \<open>s1 = (if skipping \<and> \<not> netty_lpr_skipping r0 then Netty_read_initial else netty_ds_state st0)\<close>
    define st1 where \<open>st1 = stB\<lparr> netty_ds_buffer := rem0, netty_ds_line_parser := lp0, netty_ds_state := s1 \<rparr>\<close>
    have st1_st0: \<open>st1 = st0\<lparr> netty_ds_buffer := rem0, netty_ds_line_parser := lp0, netty_ds_state := s1 \<rparr>\<close> by (simp add: st1_def stB_def)
    have rid_aux: \<open>soundness_read_initial_after fixes config stB Netty_leading_lines_done = (case netty_pr_outcome (netty_lpr_parse r0) of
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
                         (st1\<lparr> netty_ds_message := Some (netty_new_request req_line), netty_ds_state := Netty_read_header \<rparr>) [])))\<close>
      unfolding soundness_read_initial_after_def Let_def st1_def s1_def lp0_def rem0_def r0_def skipping_def
      by (simp only: sB(1,2,3) strict netty_leading_lines_status.case; rule refl)
    have rid: \<open>r = (case netty_pr_outcome (netty_lpr_parse r0) of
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
                         (st1\<lparr> netty_ds_message := Some (netty_new_request req_line), netty_ds_state := Netty_read_header \<rparr>) [])))\<close>
      using ri Netty_leading_lines_done rid_aux by simp
    have st1_none: \<open>netty_ds_message st1 = None\<close> using assms(5) by (simp add: st1_def stB_def)
    have bad: \<open>\<And>e. r = netty_decode_failed (netty_invalid_message st1 e) \<Longrightarrow> ?goal\<close>
    proof -
      fix e assume h: \<open>r = netty_decode_failed (netty_invalid_message st1 e)\<close>
      have h1: \<open>r = Netty_decode_done (st1\<lparr> netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>)
          [Netty_http_request_object (netty_create_invalid_message\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)]\<close>
        using h by (simp add: netty_decode_failed_def inv[OF st1_none])
      have \<open>r = Netty_decode_done (st0\<lparr> netty_ds_line_parser := lp0, netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>)
          [Netty_http_request_object (netty_create_invalid_message\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)]\<close>
        using h1 by (simp add: st1_st0)
      then show ?goal by blast
    qed
    show ?thesis
    proof (cases \<open>netty_pr_outcome (netty_lpr_parse r0)\<close>)
      case Netty_parse_incomplete
      with lpp have rem: \<open>rem0 = B'\<close> and sk: \<open>netty_lpr_skipping r0 = (skipping \<and> B' = [])\<close>
        and isoc: \<open>B' = c # R \<Longrightarrow> \<not> netty_character_is_iso_control (c mod 256)\<close> by (auto simp: rem0_def)
      have req: \<open>r = Netty_decode_done (st0\<lparr> netty_ds_buffer := B', netty_ds_line_parser := lp0,
          netty_ds_state := (if skipping \<and> B' \<noteq> [] then Netty_read_initial else netty_ds_state st0) \<rparr>) []\<close>
        using rid Netty_parse_incomplete rem sk by (simp add: st1_st0 s1_def)
      show ?thesis
      proof (cases \<open>skipping \<and> B' \<noteq> []\<close>)
        case True
        with cR have cR': \<open>B' = c # R\<close> by auto
        with isoc cR have \<open>soundness_read_initial_first_ok c\<close> by (auto simp: soundness_read_initial_first_ok_def)
        with cR' req True inp0 lead(3) show ?thesis
          by (intro disjI1 exI[of _ k] exI[of _ inp0] exI[of _ lp0] exI[of _ Netty_read_initial]) auto
      next
        case False
        show ?thesis
        proof (cases skipping)
          case True
          with False have B0: \<open>B' = []\<close> by simp
          with inp0(2) have inp00: \<open>inp0 = []\<close> by simp
          have \<open>r = Netty_decode_done (st0\<lparr> netty_ds_buffer := map netty_byte_of_octet inp0, netty_ds_line_parser := lp0, netty_ds_state := Netty_skip_initial_line_chars \<rparr>) []\<close>
            using req False B0 inp0 True unfolding skipping_def by (cases st0) simp
          then show ?thesis using inp0 inp00 True unfolding skipping_def
            by (intro disjI1 exI[of _ k] exI[of _ inp0] exI[of _ lp0] exI[of _ Netty_skip_initial_line_chars]) auto
        next
          case False': False
          then have st: \<open>netty_ds_state st0 = Netty_read_initial\<close> using assms(6) unfolding skipping_def by simp
          from lead(5)[OF st Netty_leading_lines_done]
          obtain c' R' where \<open>B' = c' # R'\<close> \<open>soundness_read_initial_first_ok c'\<close> by blast
          then have \<open>r = Netty_decode_done (st0\<lparr> netty_ds_buffer := map netty_byte_of_octet inp0, netty_ds_line_parser := lp0, netty_ds_state := Netty_read_initial \<rparr>) []\<close>
            using req False' st inp0 by (cases st0) simp
          with \<open>B' = c' # R'\<close> \<open>soundness_read_initial_first_ok c'\<close>
          show ?thesis using st inp0 lead(3)
            by (intro disjI1 exI[of _ k] exI[of _ inp0] exI[of _ lp0] exI[of _ Netty_read_initial]) auto
        qed
      qed
    next
      case (Netty_parse_throws e)
      then show ?thesis using rid by (intro bad[of e]) simp
    next
      case (Netty_parse_line line)
      have ln: \<open>B' = line @ [13, 10] @ rem0 \<and> 10 \<notin> set line \<and> line \<noteq> [] \<and> B' = c # R \<and> hd line = c
          \<and> \<not> netty_character_is_iso_control (c mod 256)\<close> using lpp Netty_parse_line unfolding rem0_def by blast
      show ?thesis
      proof (cases \<open>netty_split_initial_line netty_is_decoding_request line\<close>)
        case (Netty_throws e)
        then show ?thesis using rid Netty_parse_line by (intro bad[of e]) simp
      next
        case (Netty_returns il)
        note ret1 = Netty_returns
        obtain w0 w1 w2 where il: \<open>il = (w0, w1, w2)\<close> by (rule prod_cases3)
        show ?thesis
        proof (cases \<open>netty_request_decoder_create_message fixes il\<close>)
          case (Netty_throws e)
          then show ?thesis using rid Netty_parse_line ret1 by (intro bad[of e]) simp
        next
          case (Netty_returns rl)
          note ret2 = Netty_returns
          note cm = ret2[unfolded il]
          have rr: \<open>r = Netty_decode_falls_through (st1\<lparr> netty_ds_message := Some (netty_new_request rl), netty_ds_state := Netty_read_header \<rparr>) []\<close>
            using rid Netty_parse_line ret1 ret2 by simp
          have whole: \<open>map netty_byte_of_octet inp0 = line @ [13, 10] @ rem0\<close> using inp0(2) ln by simp
          have all: \<open>\<forall>x \<in> set (map netty_byte_of_octet inp0). netty_byte_of_octet (netty_octet_of_byte x) = x\<close>
            using byte_octet_byte by auto
          have lsub: \<open>\<forall>x \<in> set line. netty_byte_of_octet (netty_octet_of_byte x) = x\<close>
            and rsub: \<open>\<forall>x \<in> set rem0. netty_byte_of_octet (netty_octet_of_byte x) = x\<close>
            using all whole by auto
          have mapline: \<open>map netty_byte_of_octet (map netty_octet_of_byte line) = line\<close> using lsub by (induction line) auto
          have maprem: \<open>map netty_byte_of_octet (map netty_octet_of_byte rem0) = rem0\<close> using rsub by (induction rem0) auto
          have inp00: \<open>inp0 = map netty_octet_of_byte line @ crlf_s @ map netty_octet_of_byte rem0\<close>
          proof -
            have \<open>inp0 = map netty_octet_of_byte (map netty_byte_of_octet inp0)\<close> by (simp add: netty_octet_byte_roundtrip comp_def)
            also have \<open>\<dots> = map netty_octet_of_byte (line @ [13, 10] @ rem0)\<close> by (simp only: whole)
            finally show ?thesis by (simp add: cr_octet_of_byte lf_octet_of_byte)
          qed
          have sp': \<open>netty_split_initial_line True (map netty_byte_of_octet (map netty_octet_of_byte line)) = Netty_returns (w0, w1, w2)\<close>
            using ret1 il mapline by (simp add: netty_is_decoding_request_def)
          note sound = request_line_words_sound[OF assms(2,3) sp' cm]
          have hdl: \<open>\<not> netty_iso_control (hd (map netty_octet_of_byte line))\<close>
          proof -
            obtain R' where lineeq: \<open>line = c # R'\<close> using ln by (cases line) auto
            have cc: \<open>netty_byte_of_octet (netty_octet_of_byte c) = c\<close> using lsub lineeq by auto
            from ln have \<open>\<not> netty_character_is_iso_control (netty_byte_of_octet (netty_octet_of_byte c) mod 256)\<close> using cc by simp
            then show ?thesis using lineeq iso_control_iff by simp
          qed
          have nolf: \<open>lf_octet \<notin> set (map netty_octet_of_byte line)\<close>
          proof
            assume \<open>lf_octet \<in> set (map netty_octet_of_byte line)\<close>
            then obtain x where x: \<open>x \<in> set line\<close> \<open>netty_octet_of_byte x = lf_octet\<close> by auto
            from x(2) have \<open>netty_byte_of_octet (netty_octet_of_byte x) = 10\<close> by (simp add: byte_eq_lf_iff)
            with lsub x(1) have \<open>x = 10\<close> by simp
            with x(1) ln show False by simp
          qed
          have rlok: \<open>soundness_request_line_ok (map netty_octet_of_byte line) w0 w1 w2\<close>
            using sound hdl nolf http_versions_in_grammar by (auto simp: soundness_request_line_ok_def)
          have rr': \<open>r = Netty_decode_falls_through (st0\<lparr> netty_ds_buffer := map netty_byte_of_octet (map netty_octet_of_byte rem0), netty_ds_line_parser := lp0,
              netty_ds_state := Netty_read_header, netty_ds_message := Some (netty_new_request rl) \<rparr>) []\<close>
            using rr maprem by (simp add: st1_st0)
          show ?thesis
            by (rule disjI2, rule disjI2, rule exI[of _ k], rule exI[of _ \<open>map netty_octet_of_byte line\<close>], rule exI[of _ w0], rule exI[of _ w1], rule exI[of _ w2],
                rule exI[of _ rl], rule exI[of _ \<open>map netty_octet_of_byte rem0\<close>], rule exI[of _ lp0])
               (use rr' inp0 inp00 rlok create_message_text[OF assms(3) cm] lead(3) Netty_leading_lines_done assms(6) in \<open>auto simp: skipping_def\<close>)
        qed
      qed
    qed
  qed
qed

end
