theory Request_Line
  imports Contract_Statement HTTP_Profile.Peer_ES_Shape
begin

section \<open>Request line: soundness (decoder hands over => the profile reads the same line)\<close>

text \<open>
  Part 1 of 2 (soundness). Contents, top-down:
  \<^enum> Section 1: facts about single octets (Netty's separator table is the profile's @{const is_ws_sep}; a Netty token octet is a @{const tchar}).
  \<^enum> Section 2: the scanning loops of @{verbatim \<open>splitInitialLine\<close>} (HttpObjectDecoder.java L1133-1165) as list decompositions.
  \<^enum> Section 3: @{text split_initial_line_decomposition}: a line accepted by the splitter is @{text \<open>P w0 S1 w1 S2 w2\<close>} (separator runs and three words).
  \<^enum> Section 4: @{text request_line_words_sound}: accepted by split and createMessage (AF-03, AF-06) => the profile's @{const lenient_start_line} gives exactly @{text \<open>w0 SP w1 SP w2\<close>}
    with the words in the grammar and the version HTTP/1.0 or HTTP/1.1.
\<close>

section \<open>1. Octets\<close>

lemma ws_sep_iff_netty_sp_lenient: \<open>is_ws_sep c \<longleftrightarrow> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
  by (rule spec[of _ c], eval)

lemma netty_ows_is_control_or_whitespace: \<open>netty_is_ows b \<Longrightarrow> netty_is_control_or_whitespace_ascii_char b\<close>
  unfolding netty_is_ows_def by (auto simp: netty_is_control_or_whitespace_ascii_char_def) eval+

lemma netty_octet_byte_roundtrip: \<open>netty_octet_of_byte (netty_byte_of_octet c) = c\<close>
  by (rule spec[of _ c], eval)

lemma netty_control_or_whitespace_iff: \<open>netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet c) \<longleftrightarrow> netty_control_or_whitespace c\<close>
  unfolding netty_control_or_whitespace_def by (rule spec[of _ c], eval)

section \<open>2. The scanning loops\<close>

text \<open>
  @{const netty_find_non_sp_lenient} (@{verbatim \<open>findNonSPLenient\<close>}) skips a run of lenient separators and throws on any other whitespace;
  @{const netty_find_sp_lenient} (@{verbatim \<open>findSPLenient\<close>}) stops at the first lenient separator. Both stop at the limit @{text n}.
\<close>

lemma find_non_sp_lenient_returns:
  assumes \<open>netty_find_non_sp_lenient sb i n = Netty_returns j\<close> \<open>i \<le> n\<close>
  shows \<open>i \<le> j \<and> j \<le> n \<and> (\<forall>k. i \<le> k \<longrightarrow> k < j \<longrightarrow> netty_is_sp_lenient (sb ! k)) \<and> (j < n \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j))\<close>
  using assms
proof (induction sb i n rule: netty_find_non_sp_lenient.induct)
  case (1 sb i n)
  show ?case
  proof (cases \<open>i < n\<close>)
    case lt: True
    show ?thesis
    proof (cases \<open>netty_is_sp_lenient (sb ! i)\<close>)
      case sp: True
      from 1(2) lt sp have r: \<open>netty_find_non_sp_lenient sb (Suc i) n = Netty_returns j\<close> by (simp add: netty_find_non_sp_lenient.simps)
      from 1(1)[OF lt sp r] lt have ih: \<open>Suc i \<le> j \<and> j \<le> n \<and> (\<forall>k. Suc i \<le> k \<longrightarrow> k < j \<longrightarrow> netty_is_sp_lenient (sb ! k)) \<and> (j < n \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j))\<close> by simp
      have \<open>\<forall>k. i \<le> k \<longrightarrow> k < j \<longrightarrow> netty_is_sp_lenient (sb ! k)\<close>
      proof (intro allI impI)
        fix k assume k: \<open>i \<le> k\<close> \<open>k < j\<close>
        show \<open>netty_is_sp_lenient (sb ! k)\<close> using sp ih k by (cases \<open>k = i\<close>) auto
      qed
      then show ?thesis using ih by auto
    next
      case nsp: False
      then show ?thesis using 1(2) lt by (auto simp: netty_find_non_sp_lenient.simps split: if_splits)
    qed
  next
    case False
    then show ?thesis using 1(2,3) by (simp add: netty_find_non_sp_lenient.simps)
  qed
qed

lemma find_sp_lenient_bounds:
  assumes \<open>netty_find_sp_lenient sb i n = j\<close> \<open>i \<le> n\<close>
  shows \<open>i \<le> j \<and> j \<le> n \<and> (\<forall>k. i \<le> k \<longrightarrow> k < j \<longrightarrow> \<not> netty_is_sp_lenient (sb ! k)) \<and> (j < n \<longrightarrow> netty_is_sp_lenient (sb ! j))\<close>
  using assms
proof (induction sb i n arbitrary: j rule: netty_find_sp_lenient.induct)
  case (1 sb i n)
  show ?case
  proof (cases \<open>i < n\<close>)
    case lt: True
    show ?thesis
    proof (cases \<open>netty_is_sp_lenient (sb ! i)\<close>)
      case True
      then show ?thesis using lt 1(2) by (simp add: netty_find_sp_lenient.simps)
    next
      case nsp: False
      from 1(2) lt nsp have r: \<open>netty_find_sp_lenient sb (Suc i) n = j\<close> by (simp add: netty_find_sp_lenient.simps)
      note ih = 1(1)[OF lt nsp r Suc_leI[OF lt]]
      have \<open>\<forall>k. i \<le> k \<longrightarrow> k < j \<longrightarrow> \<not> netty_is_sp_lenient (sb ! k)\<close>
      proof (intro allI impI)
        fix k assume k: \<open>i \<le> k\<close> \<open>k < j\<close>
        show \<open>\<not> netty_is_sp_lenient (sb ! k)\<close> using nsp ih k by (cases \<open>k = i\<close>) auto
      qed
      then show ?thesis using ih by auto
    qed
  next
    case False
    then show ?thesis using 1(2,3) by (simp add: netty_find_sp_lenient.simps)
  qed
qed

section \<open>3. Token characters\<close>

text \<open>
  Netty's token test (@{verbatim \<open>HttpUtil.isValidTokenChar\<close>}, a 128-bit table) is the profile's @{const tchar} on octets; hence a non-empty string of valid token
  characters is exactly a @{const token}, and so a @{const method} and a @{const field_name}.
\<close>

lemma lang_tchar_singleton: \<open>w \<in> lang tchar \<Longrightarrow> \<exists>c. w = [c]\<close>
  unfolding tchar_def by (auto simp: DIGIT_def ALPHA_def lang_Octet dest: lang_ci_octet_singleton)

lemma lang_tchar_iff_netty_valid: \<open>[c] \<in> lang tchar \<longleftrightarrow> netty_is_valid_token_char (netty_byte_of_octet c)\<close>
  by (rule spec[of _ c], simp only: lang_iff_rm, eval)

lemma lang_token_iff_netty_valid:
  \<open>w \<in> lang token \<longleftrightarrow> w \<noteq> [] \<and> (\<forall>c \<in> set w. netty_is_valid_token_char (netty_byte_of_octet c))\<close>
  unfolding token_def by (simp add: lang_Plus1_singletons[OF lang_tchar_singleton] lang_tchar_iff_netty_valid)

section \<open>4. Decomposition of an accepted initial line\<close>

text \<open>
  Notation: @{text \<open>soundness_segment l i j\<close>} is the slice @{text \<open>[i, j)\<close>} of the octets of the line; the Java bytes are @{text \<open>map netty_byte_of_octet l\<close>}.
\<close>

definition soundness_segment :: \<open>octet list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> octet list\<close> where
  \<open>soundness_segment l i j = take (j - i) (drop i l)\<close>

lemma drop_seg: \<open>i \<le> j \<Longrightarrow> j \<le> length l \<Longrightarrow> drop i l = soundness_segment l i j @ drop j l\<close>
  unfolding soundness_segment_def by (metis append_take_drop_id drop_drop le_add_diff_inverse add.commute)

lemma soundness_segment_all:
  assumes \<open>i \<le> j\<close> \<open>j \<le> length l\<close> \<open>\<forall>k. i \<le> k \<longrightarrow> k < j \<longrightarrow> P (l ! k)\<close>
  shows \<open>\<forall>c \<in> set (soundness_segment l i j). P c\<close>
proof
  fix c assume \<open>c \<in> set (soundness_segment l i j)\<close>
  then obtain m where m: \<open>m < length (soundness_segment l i j)\<close> \<open>c = soundness_segment l i j ! m\<close> by (auto simp: in_set_conv_nth)
  from m(1) assms(1,2) have \<open>i + m < j\<close> by (simp add: soundness_segment_def)
  with m(2) assms show \<open>P c\<close> by (auto simp: soundness_segment_def)
qed

lemma byte_nth: \<open>k < length l \<Longrightarrow> map netty_byte_of_octet l ! k = netty_byte_of_octet (l ! k)\<close> by simp

lemma lang_ascii_string_seg:
  \<open>netty_lang_ascii_string (map netty_byte_of_octet l) i len = soundness_segment l i (i + len)\<close>
  by (simp add: netty_lang_ascii_string_def soundness_segment_def take_map drop_map o_def netty_octet_byte_roundtrip)

lemma all_ws_sep_find_non:
  assumes \<open>netty_find_non_sp_lenient (map netty_byte_of_octet l) i (length l) = Netty_returns j\<close> \<open>i \<le> length l\<close>
  shows \<open>i \<le> j \<and> j \<le> length l \<and> list_all is_ws_sep (soundness_segment l i j) \<and> (j < length l \<longrightarrow> \<not> is_ws_sep (l ! j))\<close>
proof -
  note b = find_non_sp_lenient_returns[OF assms]
  have \<open>\<forall>c \<in> set (soundness_segment l i j). is_ws_sep c\<close>
    by (rule soundness_segment_all[OF _ _ allI[OF impI[OF impI]]]) (use b ws_sep_iff_netty_sp_lenient in \<open>auto simp: byte_nth\<close>)
  with b show ?thesis by (auto simp: list_all_iff ws_sep_iff_netty_sp_lenient)
qed

lemma no_ws_sep_find:
  assumes \<open>netty_find_sp_lenient (map netty_byte_of_octet l) i (length l) = j\<close> \<open>i \<le> length l\<close>
  shows \<open>i \<le> j \<and> j \<le> length l \<and> (\<forall>c \<in> set (soundness_segment l i j). \<not> is_ws_sep c) \<and> (j < length l \<longrightarrow> is_ws_sep (l ! j))\<close>
proof -
  note b = find_sp_lenient_bounds[OF assms]
  have \<open>\<forall>c \<in> set (soundness_segment l i j). \<not> is_ws_sep c\<close>
    by (rule soundness_segment_all[OF _ _ allI[OF impI[OF impI]]]) (use b ws_sep_iff_netty_sp_lenient in \<open>auto simp: byte_nth\<close>)
  with b show ?thesis by (auto simp: ws_sep_iff_netty_sp_lenient)
qed

lemma netty_bind_returns: \<open>netty_bind m f = Netty_returns y \<Longrightarrow> \<exists>x. m = Netty_returns x \<and> f x = Netty_returns y\<close>
  by (cases m) (auto simp: netty_bind_def)

lemma netty_bind_cases: \<open>netty_bind m f = Netty_returns y \<Longrightarrow> (\<And>x. m = Netty_returns x \<Longrightarrow> f x = Netty_returns y \<Longrightarrow> P) \<Longrightarrow> P\<close>
  by (cases m) (auto simp: netty_bind_def)

lemma ws_sep_control_or_whitespace: \<open>is_ws_sep c \<Longrightarrow> netty_control_or_whitespace c\<close>
proof -
  have \<open>\<forall>c. is_ws_sep c \<longrightarrow> netty_control_or_whitespace c\<close> by eval
  then show \<open>is_ws_sep c \<Longrightarrow> netty_control_or_whitespace c\<close> by blast
qed

lemma lang_ascii_string_segment: \<open>i \<le> j \<Longrightarrow> netty_lang_ascii_string (map netty_byte_of_octet l) i (j - i) = soundness_segment l i j\<close>
  by (simp add: lang_ascii_string_seg)

lemma find_end_of_string_full:
  assumes \<open>start < result\<close> \<open>\<not> netty_is_ows (sb ! result)\<close>
  shows \<open>netty_find_end_of_string_loop sb start result = result + 1\<close>
  using assms by (simp add: netty_find_end_of_string_loop.simps)

text \<open>
  The splitter's three words: after a (possibly empty) run of separators @{text P}, the method word @{text a} (no separator), a separator run, the target word @{text b}
  (no separator), a separator run, and the rest @{text c} up to the end of the line. @{text c} may itself contain separators (then the version check fails later).
\<close>

lemma split_initial_line_decomposition:
  assumes \<open>netty_split_initial_line True (map netty_byte_of_octet l) = Netty_returns (a, b, c)\<close>
  shows \<open>\<exists>P S1 S2. l = P @ a @ S1 @ b @ S2 @ c \<and> list_all is_ws_sep P \<and> list_all is_ws_sep S1 \<and> list_all is_ws_sep S2
           \<and> a \<noteq> [] \<and> (\<forall>x \<in> set a. \<not> is_ws_sep x) \<and> (\<forall>x \<in> set b. \<not> is_ws_sep x) \<and> l \<noteq> [] \<and> \<not> netty_control_or_whitespace (last l)
           \<and> (b \<noteq> [] \<longrightarrow> S1 \<noteq> []) \<and> (c \<noteq> [] \<longrightarrow> S2 \<noteq> [])\<close>
proof -
  define n where \<open>n = length l\<close>
  define bs where \<open>bs = map netty_byte_of_octet l\<close>
  have l_ne: \<open>l \<noteq> []\<close> using assms by (auto simp: netty_split_initial_line_def)
  have lastb: \<open>last bs = netty_byte_of_octet (last l)\<close> using l_ne by (simp add: bs_def last_map)
  have notctl: \<open>\<not> netty_control_or_whitespace (last l)\<close>
    using assms l_ne by (auto simp: netty_split_initial_line_def lastb netty_control_or_whitespace_iff[symmetric] bs_def[symmetric] split: if_splits)
  have n_pos: \<open>0 < n\<close> using l_ne by (simp add: n_def)
  define K where \<open>K = (\<lambda>a_start. let a_end = netty_find_sp_lenient bs a_start n in
              netty_bind (netty_find_non_sp_lenient bs a_end n) (\<lambda>b_start. let b_end = netty_find_sp_lenient bs b_start n in
                netty_bind (netty_find_non_sp_lenient bs b_end n) (\<lambda>c_start. Netty_returns
                  (netty_split_initial_line_words bs 0 n a_start a_end b_start b_end c_start))))\<close>
  have a0: \<open>netty_bind (netty_find_non_sp_lenient bs 0 n) K = Netty_returns (a, b, c)\<close>
    using assms l_ne notctl
    by (simp add: netty_split_initial_line_def K_def bs_def n_def last_map netty_control_or_whitespace_iff)
  obtain as where as: \<open>netty_find_non_sp_lenient bs 0 n = Netty_returns as\<close>
    and r1: \<open>K as = Netty_returns (a, b, c)\<close>
    by (rule netty_bind_cases[OF a0]) (rule that; assumption)
  define ae where \<open>ae = netty_find_sp_lenient bs as n\<close>
  note r1' = r1[unfolded K_def Let_def, folded ae_def]
  obtain bst where bst: \<open>netty_find_non_sp_lenient bs ae n = Netty_returns bst\<close>
    and r2: \<open>netty_bind (netty_find_non_sp_lenient bs (netty_find_sp_lenient bs bst n) n) (\<lambda>c_start. Netty_returns
                  (netty_split_initial_line_words bs 0 n as ae bst (netty_find_sp_lenient bs bst n) c_start)) = Netty_returns (a, b, c)\<close>
    by (rule netty_bind_cases[OF r1']) (rule that; assumption)
  define be where \<open>be = netty_find_sp_lenient bs bst n\<close>
  note r2' = r2[folded be_def]
  obtain cs where cst: \<open>netty_find_non_sp_lenient bs be n = Netty_returns cs\<close>
    and r3: \<open>netty_split_initial_line_words bs 0 n as ae bst be cs = (a, b, c)\<close>
    by (rule netty_bind_cases[OF r2']) (rule that; simp)
  have bsl: \<open>bs = map netty_byte_of_octet l\<close> and nl: \<open>n = length l\<close> by (simp_all add: bs_def n_def)
  have z: \<open>0 \<le> length l\<close> by simp
  have F1: \<open>0 \<le> as \<and> as \<le> length l \<and> list_all is_ws_sep (soundness_segment l 0 as) \<and> (as < length l \<longrightarrow> \<not> is_ws_sep (l ! as))\<close>
    by (rule all_ws_sep_find_non[OF as[unfolded bsl nl] z])
  have as_lt: \<open>as < n\<close>
  proof (rule ccontr)
    assume \<open>\<not> as < n\<close>
    with F1 have \<open>as = n\<close> by (simp add: nl)
    with F1 have \<open>list_all is_ws_sep (soundness_segment l 0 (length l))\<close> by (simp add: nl)
    then have \<open>is_ws_sep (last l)\<close> using l_ne by (simp add: soundness_segment_def list_all_iff)
    with notctl ws_sep_control_or_whitespace show False by blast
  qed
  have F2: \<open>as \<le> ae \<and> ae \<le> length l \<and> (\<forall>c \<in> set (soundness_segment l as ae). \<not> is_ws_sep c) \<and> (ae < length l \<longrightarrow> is_ws_sep (l ! ae))\<close>
    by (rule no_ws_sep_find[OF _ F1[THEN conjunct2, THEN conjunct1]]) (simp add: ae_def bs_def n_def)
  have ae_gt: \<open>as < ae\<close>
  proof (rule ccontr)
    assume \<open>\<not> as < ae\<close>
    with F2 as_lt have \<open>ae = as\<close> \<open>is_ws_sep (l ! as)\<close> by (auto simp: nl)
    with F1 as_lt show False by (simp add: nl)
  qed
  have F3: \<open>ae \<le> bst \<and> bst \<le> length l \<and> list_all is_ws_sep (soundness_segment l ae bst) \<and> (bst < length l \<longrightarrow> \<not> is_ws_sep (l ! bst))\<close>
    by (rule all_ws_sep_find_non[OF bst[unfolded bsl nl] F2[THEN conjunct2, THEN conjunct1]])
  have F4: \<open>bst \<le> be \<and> be \<le> length l \<and> (\<forall>c \<in> set (soundness_segment l bst be). \<not> is_ws_sep c) \<and> (be < length l \<longrightarrow> is_ws_sep (l ! be))\<close>
    by (rule no_ws_sep_find[OF _ F3[THEN conjunct2, THEN conjunct1]]) (simp add: be_def bs_def n_def)
  have F5: \<open>be \<le> cs \<and> cs \<le> length l \<and> list_all is_ws_sep (soundness_segment l be cs) \<and> (cs < length l \<longrightarrow> \<not> is_ws_sep (l ! cs))\<close>
    by (rule all_ws_sep_find_non[OF cst[unfolded bsl nl] F4[THEN conjunct2, THEN conjunct1]])
  have a_eq: \<open>a = soundness_segment l as ae\<close> and b_eq: \<open>b = soundness_segment l bst be\<close>
    using r3 F2 F4 F3 by (simp_all add: netty_split_initial_line_words_def Let_def netty_split_first_word_initial_line_def
        netty_split_second_word_initial_line_def bs_def lang_ascii_string_segment split: if_splits prod.splits)
  have c_eq: \<open>c = drop cs l\<close>
  proof (cases \<open>cs < length l\<close>)
    case True
    have lastows: \<open>\<not> netty_is_ows (bs ! (n - 1))\<close>
      using notctl n_pos lastb netty_ows_is_control_or_whitespace netty_control_or_whitespace_iff
      by (metis bs_def last_conv_nth length_map map_is_Nil_conv l_ne nl n_def)
    have ord: \<open>ae \<le> bst\<close> \<open>bst \<le> be\<close> \<open>be \<le> cs\<close> using F3 F4 F5 by simp_all
    have \<open>max (cs - 1) 0 < n - 1\<close> using True ord ae_gt by (simp add: nl n_def)
    then have ce: \<open>netty_find_end_of_string bs (max (cs - 1) 0) n = n\<close>
      using lastows n_pos by (simp add: netty_find_end_of_string_def find_end_of_string_full)
    from r3 True ce show ?thesis
      by (simp add: netty_split_initial_line_words_def Let_def netty_split_third_word_initial_line_def bs_def nl lang_ascii_string_seg
          soundness_segment_def n_def)
  next
    case False
    with F5 have \<open>cs = length l\<close> by simp
    with r3 show ?thesis
      by (simp add: netty_split_initial_line_words_def Let_def nl netty_find_end_of_string_def netty_find_end_of_string_loop.simps)
  qed
  have h: \<open>l = soundness_segment l 0 as @ a @ soundness_segment l ae bst @ b @ soundness_segment l be cs @ c\<close>
    using drop_seg[of 0 as l] drop_seg[of as ae l] drop_seg[of ae bst l] drop_seg[of bst be l] drop_seg[of be cs l] F1 F2 F3 F4 F5 a_eq b_eq c_eq
    by simp
  have a_ne: \<open>a \<noteq> []\<close> using ae_gt a_eq as_lt by (simp add: soundness_segment_def n_def)
  have sa: \<open>\<forall>x \<in> set a. \<not> is_ws_sep x\<close> using F2 a_eq by simp
  have sb: \<open>\<forall>x \<in> set b. \<not> is_ws_sep x\<close> using F4 b_eq by simp
  have p0: \<open>list_all is_ws_sep (soundness_segment l 0 as)\<close> using F1 by simp
  have p1: \<open>list_all is_ws_sep (soundness_segment l ae bst)\<close> using F3 by simp
  have p2: \<open>list_all is_ws_sep (soundness_segment l be cs)\<close> using F5 by simp
  have s1: \<open>b \<noteq> [] \<longrightarrow> soundness_segment l ae bst \<noteq> []\<close>
  proof
    assume \<open>b \<noteq> []\<close>
    with b_eq F4 have lt: \<open>bst < be\<close> \<open>be \<le> length l\<close> by (auto simp: soundness_segment_def)
    from F2 F3 lt have \<open>ae \<le> bst\<close> \<open>ae < length l\<close> by simp_all
    then have \<open>ae \<noteq> bst\<close> using F2 F3 lt by auto
    with \<open>ae \<le> bst\<close> lt show \<open>soundness_segment l ae bst \<noteq> []\<close> by (simp add: soundness_segment_def)
  qed
  have s2: \<open>c \<noteq> [] \<longrightarrow> soundness_segment l be cs \<noteq> []\<close>
  proof
    assume \<open>c \<noteq> []\<close>
    with c_eq have lt: \<open>cs < length l\<close> by auto
    from F4 F5 have \<open>be \<le> cs\<close> by simp
    moreover from F4 F5 lt have \<open>be \<noteq> cs\<close> by auto
    ultimately show \<open>soundness_segment l be cs \<noteq> []\<close> using lt by (simp add: soundness_segment_def)
  qed
  show ?thesis
    by (rule exI[of _ \<open>soundness_segment l 0 as\<close>], rule exI[of _ \<open>soundness_segment l ae bst\<close>], rule exI[of _ \<open>soundness_segment l be cs\<close>])
       (intro conjI; fact)
qed

section \<open>5. The profile reads the same three words\<close>

lemma split_words_acc_skip_separators: \<open>list_all is_ws_sep P \<Longrightarrow> split_words_acc [] (P @ r) = split_words_acc [] r\<close>
  by (induction P) auto

lemma split_words_acc_three_words:
  assumes \<open>list_all is_ws_sep P\<close> \<open>list_all is_ws_sep S1\<close> \<open>list_all is_ws_sep S2\<close> \<open>S1 \<noteq> []\<close> \<open>S2 \<noteq> []\<close>
    \<open>a \<noteq> []\<close> \<open>b \<noteq> []\<close> \<open>c \<noteq> []\<close> \<open>\<forall>x \<in> set a. \<not> is_ws_sep x\<close> \<open>\<forall>x \<in> set b. \<not> is_ws_sep x\<close> \<open>\<forall>x \<in> set c. \<not> is_ws_sep x\<close>
  shows \<open>split_words_acc [] (P @ a @ S1 @ b @ S2 @ c) = [a, b, c]\<close>
proof -
  obtain s1 S1' where S1: \<open>S1 = s1 # S1'\<close> using assms(4) by (cases S1) auto
  obtain s2 S2' where S2: \<open>S2 = s2 # S2'\<close> using assms(5) by (cases S2) auto
  from assms(2) S1 have s1: \<open>is_ws_sep s1\<close> \<open>list_all is_ws_sep S1'\<close> by simp_all
  from assms(3) S2 have s2: \<open>is_ws_sep s2\<close> \<open>list_all is_ws_sep S2'\<close> by simp_all
  show ?thesis
    using assms(6-11) s1 s2
    by (simp add: S1 S2 split_words_acc_skip_separators[OF assms(1)] split_words_acc_run split_words_acc_skip_separators split_words_acc_tail)
qed

lemma method_token_constants: \<open>\<forall>m \<in> set netty_http_method_constants. m \<in> lang method\<close>
  unfolding method_def lang_token_iff_netty_valid by eval

lemma http_versions_in_grammar: \<open>''HTTP/1.0'' \<in> lang HTTP_version\<close> \<open>''HTTP/1.1'' \<in> lang HTTP_version\<close>
  by (simp_all only: lang_iff_rm) eval+

lemma validate_token_none_iff:
  \<open>netty_validate_char_sequence_token w = None \<longleftrightarrow> (\<forall>c \<in> set w. netty_is_valid_token_char (netty_byte_of_octet c))\<close>
  by (auto simp: netty_validate_char_sequence_token_def netty_first_index_def)

text \<open>
  The grammar facts the decoder establishes about the three words once @{const netty_create_message} and the AF-03 check have accepted them.
\<close>

lemma create_message_words:
  assumes \<open>netty_fix_request_target fixes\<close> \<open>netty_fix_http_version fixes\<close>
    \<open>netty_request_decoder_create_message fixes (w0, w1, w2) = Netty_returns rl\<close>
  shows \<open>w0 \<in> lang method\<close> \<open>w1 \<in> lang request_target\<close> \<open>w2 = ''HTTP/1.0'' \<or> w2 = ''HTTP/1.1''\<close>
proof -
  obtain rl0 where rl0: \<open>netty_create_message fixes (w0, w1, w2) = Netty_returns rl0\<close>
    and chk: \<open>(if netty_fix_request_target fixes
                then netty_bind (netty_check_request_target_assumed_fix_af_03 (netty_rl_uri rl0)) (\<lambda>_. Netty_returns rl0)
                else Netty_returns rl0) = Netty_returns rl\<close>
    using assms(3) unfolding netty_request_decoder_create_message_def
    by (rule netty_bind_cases) (rule that; assumption)
  from chk assms(1) have uri_ok: \<open>netty_check_request_target_assumed_fix_af_03 (netty_rl_uri rl0) = Netty_returns ()\<close>
    by (cases \<open>netty_check_request_target_assumed_fix_af_03 (netty_rl_uri rl0)\<close>) (auto simp: netty_bind_def)
  obtain version where ver: \<open>netty_http_version_value_of fixes w2 = Netty_returns version\<close>
    and r2: \<open>netty_bind (netty_http_method_value_of w0) (\<lambda>request_method. case netty_validate_request_line_tokens request_method w1 of
             Some e \<Rightarrow> Netty_throws e
           | None \<Rightarrow> Netty_returns \<lparr> netty_rl_method = request_method, netty_rl_uri = w1, netty_rl_version = version \<rparr>) = Netty_returns rl0\<close>
    using rl0 unfolding netty_create_message_def by (simp only: prod.case) (rule netty_bind_cases, assumption, rule that; assumption)
  obtain meth where meth: \<open>netty_http_method_value_of w0 = Netty_returns meth\<close>
    using r2 by (rule netty_bind_cases) (rule that; assumption)
  from ver assms(2) show \<open>w2 = ''HTTP/1.0'' \<or> w2 = ''HTTP/1.1''\<close>
    by (auto simp: netty_http_version_value_of_def netty_http_version_value_of_assumed_fix_af_06_def netty_http_version_version0_def split: if_splits option.splits)
  from meth have \<open>meth = w0\<close> \<open>w0 \<in> set netty_http_method_constants \<or> (w0 \<noteq> [] \<and> netty_validate_char_sequence_token w0 = None)\<close>
    by (auto simp: netty_http_method_value_of_def netty_http_method_new_def split: if_splits option.splits)
  then show \<open>w0 \<in> lang method\<close>
    using method_token_constants
    by (auto simp: method_def lang_token_iff_netty_valid validate_token_none_iff)
  from r2 meth have \<open>netty_rl_uri rl0 = w1\<close>
    by (auto simp: netty_bind_def split: option.splits)
  with uri_ok show \<open>w1 \<in> lang request_target\<close>
    by (auto simp: netty_check_request_target_assumed_fix_af_03_def netty_octets_match_iff split: if_splits)
qed

lemma request_line_words_sound:
  assumes \<open>netty_fix_request_target fixes\<close> \<open>netty_fix_http_version fixes\<close>
    \<open>netty_split_initial_line True (map netty_byte_of_octet l) = Netty_returns (w0, w1, w2)\<close>
    \<open>netty_request_decoder_create_message fixes (w0, w1, w2) = Netty_returns rl\<close>
  shows \<open>w0 \<in> lang method \<and> w1 \<in> lang request_target \<and> (w2 = ''HTTP/1.0'' \<or> w2 = ''HTTP/1.1'')
         \<and> split_words_acc [] l = [w0, w1, w2] \<and> lenient_start_line l = w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2
         \<and> l \<noteq> [] \<and> \<not> netty_control_or_whitespace (last l)\<close>
proof -
  note cm = create_message_words[OF assms(1,2,4)]
  from split_initial_line_decomposition[OF assms(3)]
  obtain P S1 S2 where
    l: \<open>l = P @ w0 @ S1 @ w1 @ S2 @ w2\<close> \<open>list_all is_ws_sep P\<close> \<open>list_all is_ws_sep S1\<close> \<open>list_all is_ws_sep S2\<close>
    \<open>w0 \<noteq> []\<close> \<open>\<forall>x \<in> set w0. \<not> is_ws_sep x\<close> \<open>\<forall>x \<in> set w1. \<not> is_ws_sep x\<close> \<open>l \<noteq> []\<close> \<open>\<not> netty_control_or_whitespace (last l)\<close>
    \<open>w1 \<noteq> [] \<longrightarrow> S1 \<noteq> []\<close> \<open>w2 \<noteq> [] \<longrightarrow> S2 \<noteq> []\<close> by blast
  have w1ne: \<open>w1 \<noteq> []\<close> using target_facts(1)[OF cm(2)] .
  have w2ne: \<open>w2 \<noteq> []\<close> using cm(3) by auto
  have w2sep: \<open>\<forall>x \<in> set w2. \<not> is_ws_sep x\<close> 
  proof -
    have \<open>\<forall>x \<in> set ''HTTP/1.0''. \<not> is_ws_sep x\<close> \<open>\<forall>x \<in> set ''HTTP/1.1''. \<not> is_ws_sep x\<close> by eval+
    then show ?thesis using cm(3) by auto
  qed
  have words: \<open>split_words_acc [] l = [w0, w1, w2]\<close>
    unfolding l(1) by (rule split_words_acc_three_words) (use l w1ne w2ne w2sep in auto)
  show ?thesis using cm l words by (simp add: lenient_start_line_def)
qed

end
