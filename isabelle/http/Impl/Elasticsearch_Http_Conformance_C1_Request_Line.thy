theory Elasticsearch_Http_Conformance_C1_Request_Line
  imports Elasticsearch_Http_Conformance_C1_Segmentation "../Requirements/Bare_LF_Stream"
begin

section \<open>Overview\<close>

text \<open>
  The request-line rows of claim C1, proved from the stream to the trace for every cutting into reads, in the scope of a \<^emph>\<open>clean head\<close> (@{const es_clean_head}) whose request line is made of
  \<^emph>\<open>visible words\<close>: the line is @{text \<open>w0 SP w1 SP w2\<close>} (or @{text \<open>w0 SP w1\<close>} for the HTTP/0.9 row) and every word is a non-empty run of visible ASCII octets (0x21 to 0x7E, @{text es_visible_octet}).
  Inside this scope Netty's three-way split of the line (@{const netty_split_initial_line}) is regular, so the only way the decoder can accept the line is that each word passes its own check
  (method token, request-target, HTTP-version); a defective line that is outside the scope (control characters, other whitespace, several separators) is not covered here.

  \<^bold>\<open>Layers.\<close>
  \<^enum> Section 1: the split of a line of visible words, at the level of Netty's index arithmetic.
  \<^enum> Section 2: what the decoder accepts: if @{const netty_request_decoder_create_message} returns, then the method is a token, the request-target matches the grammar (AF-03) and the version is
    HTTP/1.0 or HTTP/1.1 (AF-06). Hence a visible-word line that is not in @{const request_line}, or that has no version, is a @{const es_bad_request_line}.
  \<^enum> Section 3: the requirement rows fire on such a stream: R9112-2.2-10 (the grammar, with Netty's leniency) and R9112-C.1-01 (the HTTP/0.9 line).
  \<^enum> Section 4: the trace theorems for all segmentations: one generic statement and its instances for the method token, the request-target and the HTTP-version, and for HTTP/0.9.
\<close>

section \<open>1. The split of a line of visible words\<close>

definition es_visible_octet :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>es_visible_octet c = (32 < octet_code c \<and> octet_code c < 127)\<close>

definition es_visible_word :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>es_visible_word w = (w \<noteq> [] \<and> (\<forall>c \<in> set w. es_visible_octet c))\<close>

lemma es_octet_of_byte_roundtrip: \<open>netty_octet_of_byte (netty_byte_of_octet c) = c\<close>
proof -
  have \<open>\<forall>c::octet. netty_octet_of_byte (netty_byte_of_octet c) = c\<close> by eval
  then show ?thesis by blast
qed

lemma es_visible_byte_facts:
  assumes \<open>es_visible_octet c\<close>
  shows \<open>\<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> \<open>\<not> netty_is_whitespace (netty_byte_of_octet c)\<close>
    \<open>\<not> netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet c)\<close> \<open>\<not> netty_is_ows (netty_byte_of_octet c)\<close>
proof -
  have \<open>\<forall>c::octet. es_visible_octet c \<longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet c) \<and> \<not> netty_is_whitespace (netty_byte_of_octet c) \<and>
    \<not> netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet c) \<and> \<not> netty_is_ows (netty_byte_of_octet c)\<close>
    by eval
  with assms show \<open>\<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> \<open>\<not> netty_is_whitespace (netty_byte_of_octet c)\<close>
    \<open>\<not> netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet c)\<close> \<open>\<not> netty_is_ows (netty_byte_of_octet c)\<close> by blast+
qed

lemma es_sp_byte_facts: \<open>netty_is_sp_lenient 32\<close> \<open>\<not> netty_is_ows 32 \<longrightarrow> False\<close>
  by eval (simp add: netty_is_ows_def)


subsection \<open>The scanning loops on a run of visible bytes\<close>

lemma es_find_sp_lenient_stops:
  assumes \<open>\<forall>j. i \<le> j \<and> j < i + n \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j)\<close> \<open>i + n < limit\<close> \<open>netty_is_sp_lenient (sb ! (i + n))\<close>
  shows \<open>netty_find_sp_lenient sb i limit = i + n\<close>
  using assms
proof (induction n arbitrary: i)
  case 0
  then show ?case by (subst netty_find_sp_lenient.simps) simp
next
  case (Suc n)
  have \<open>\<not> netty_is_sp_lenient (sb ! i)\<close> using Suc.prems(1) by simp
  moreover have \<open>netty_find_sp_lenient sb (Suc i) limit = Suc i + n\<close>
    using Suc.prems by (intro Suc.IH) auto
  ultimately show ?case using Suc.prems(2) by (subst netty_find_sp_lenient.simps) simp
qed

lemma es_find_sp_lenient_runs_out:
  assumes \<open>\<forall>j. i \<le> j \<and> j < limit \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j)\<close>
  shows \<open>netty_find_sp_lenient sb i limit = limit\<close>
  using assms
proof (induction \<open>limit - i\<close> arbitrary: i)
  case 0
  then show ?case by (subst netty_find_sp_lenient.simps) simp
next
  case (Suc n)
  then have lt: \<open>i < limit\<close> by arith
  have \<open>\<not> netty_is_sp_lenient (sb ! i)\<close> using Suc.prems lt by simp
  moreover have \<open>netty_find_sp_lenient sb (Suc i) limit = limit\<close>
    using Suc.prems Suc.hyps(2) by (intro Suc.hyps(1)) auto
  ultimately show ?case using lt by (subst netty_find_sp_lenient.simps) simp
qed

lemma es_find_non_sp_lenient_at:
  assumes \<open>i < limit\<close> \<open>\<not> netty_is_sp_lenient (sb ! i)\<close> \<open>\<not> netty_is_whitespace (sb ! i)\<close>
  shows \<open>netty_find_non_sp_lenient sb i limit = Netty_returns i\<close>
  using assms by (subst netty_find_non_sp_lenient.simps) simp

lemma es_find_non_sp_lenient_after_separator:
  assumes \<open>Suc i < limit\<close> \<open>netty_is_sp_lenient (sb ! i)\<close> \<open>\<not> netty_is_sp_lenient (sb ! Suc i)\<close> \<open>\<not> netty_is_whitespace (sb ! Suc i)\<close>
  shows \<open>netty_find_non_sp_lenient sb i limit = Netty_returns (Suc i)\<close>
  using assms by (subst netty_find_non_sp_lenient.simps) (simp add: es_find_non_sp_lenient_at)

lemma es_find_non_sp_lenient_at_end: \<open>netty_find_non_sp_lenient sb limit limit = Netty_returns limit\<close>
  by (subst netty_find_non_sp_lenient.simps) simp

lemma es_find_end_of_string_visible_last:
  assumes \<open>start < limit - 1\<close> \<open>0 < limit\<close> \<open>\<not> netty_is_ows (sb ! (limit - 1))\<close>
  shows \<open>netty_find_end_of_string sb start limit = limit\<close>
  using assms
  unfolding netty_find_end_of_string_def by (subst netty_find_end_of_string_loop.simps) simp


lemma es_visible_word_bytes:
  assumes \<open>es_visible_word w\<close> \<open>k < length w\<close>
  shows \<open>\<not> netty_is_sp_lenient (netty_byte_of_octet (w ! k))\<close> \<open>\<not> netty_is_whitespace (netty_byte_of_octet (w ! k))\<close>
    \<open>\<not> netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet (w ! k))\<close> \<open>\<not> netty_is_ows (netty_byte_of_octet (w ! k))\<close>
proof -
  from assms have \<open>es_visible_octet (w ! k)\<close> by (auto simp: es_visible_word_def)
  from es_visible_byte_facts[OF this] show \<open>\<not> netty_is_sp_lenient (netty_byte_of_octet (w ! k))\<close> \<open>\<not> netty_is_whitespace (netty_byte_of_octet (w ! k))\<close>
    \<open>\<not> netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet (w ! k))\<close> \<open>\<not> netty_is_ows (netty_byte_of_octet (w ! k))\<close> .
qed

subsection \<open>Three words, and two words\<close>

text \<open>
  The word hooks of @{verbatim \<open>splitInitialLine\<close>} read the signed bytes back as chars (@{const netty_lang_ascii_string}); for octets this is the identity (@{thm es_octet_of_byte_roundtrip}).
  Bytes of a visible word are neither a lenient SP nor whitespace nor control, so the scan of @{text \<open>w0 SP w1 SP w2\<close>} finds the words where they are.
\<close>

lemma es_lang_ascii_string_infix:
  assumes \<open>w \<noteq> []\<close>
  shows \<open>netty_lang_ascii_string (netty_bytes_of_string (p @ w @ q)) (length p) (length w) = w\<close>
  using assms
  by (simp add: netty_lang_ascii_string_def netty_bytes_of_string_def drop_map take_map es_octet_of_byte_roundtrip comp_def)

lemma es_netty_byte_sp_value: \<open>netty_byte_of_octet sp_octet = 32\<close>
  using es_netty_byte_sp by blast

lemma es_split_two_visible_words:
  assumes \<open>es_visible_word w0\<close> \<open>es_visible_word w1\<close>
  shows \<open>netty_split_initial_line True (netty_bytes_of_string (w0 @ [sp_octet] @ w1)) = Netty_returns (w0, w1, [])\<close>
proof -
  define n0 where \<open>n0 = length w0\<close>
  define n1 where \<open>n1 = length w1\<close>
  define L where \<open>L = w0 @ [sp_octet] @ w1\<close>
  define sb where \<open>sb = netty_bytes_of_string L\<close>
  have n0: \<open>0 < n0\<close> and n1: \<open>0 < n1\<close> using assms by (auto simp: es_visible_word_def n0_def n1_def)
  have len: \<open>length sb = n0 + 1 + n1\<close> by (simp add: sb_def L_def netty_bytes_of_string_def n0_def n1_def)
  have nth_w0: \<open>j < n0 \<Longrightarrow> sb ! j = netty_byte_of_octet (w0 ! j)\<close> for j
    by (simp add: sb_def L_def netty_bytes_of_string_def n0_def nth_append)
  have nth_sp: \<open>sb ! n0 = 32\<close> by (simp add: sb_def L_def netty_bytes_of_string_def n0_def nth_append es_netty_byte_sp_value)
  have nth_w1: \<open>j < n1 \<Longrightarrow> sb ! (n0 + 1 + j) = netty_byte_of_octet (w1 ! j)\<close> for j
    by (simp add: sb_def L_def netty_bytes_of_string_def n0_def n1_def nth_append)
  have sp32: \<open>netty_is_sp_lenient 32\<close> by eval
  have vw0: \<open>k < n0 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w0 ! k)) \<and> \<not> netty_is_whitespace (netty_byte_of_octet (w0 ! k))\<close> for k
    using es_visible_word_bytes(1,2)[OF assms(1), of k] by (simp add: n0_def)
  have vw1: \<open>k < n1 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w1 ! k)) \<and> \<not> netty_is_whitespace (netty_byte_of_octet (w1 ! k))\<close> for k
    using es_visible_word_bytes(1,2)[OF assms(2), of k] by (simp add: n1_def)
  have sb_ne: \<open>sb \<noteq> []\<close> using len by auto
  have last_ok: \<open>\<not> netty_is_control_or_whitespace_ascii_char (last sb)\<close>
  proof -
    have \<open>last sb = sb ! (n0 + 1 + (n1 - 1))\<close> using len n1 sb_ne by (simp add: last_conv_nth)
    also have \<open>\<dots> = netty_byte_of_octet (w1 ! (n1 - 1))\<close> using nth_w1[of \<open>n1 - 1\<close>] n1 by simp
    finally show ?thesis using es_visible_word_bytes(3)[OF assms(2), of \<open>n1 - 1\<close>] n1 by (simp add: n1_def)
  qed
  have a_start: \<open>netty_find_non_sp_lenient sb 0 (length sb) = Netty_returns 0\<close>
    using nth_w0[of 0] vw0[of 0] n0 len
    by (intro es_find_non_sp_lenient_at) auto
  have a_end: \<open>netty_find_sp_lenient sb 0 (length sb) = n0\<close>
  proof -
    have \<open>netty_find_sp_lenient sb 0 (length sb) = 0 + n0\<close>
    proof (rule es_find_sp_lenient_stops)
      show \<open>\<forall>j. 0 \<le> j \<and> j < 0 + n0 \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j)\<close> using nth_w0 vw0 by simp
      show \<open>0 + n0 < length sb\<close> using len by simp
      show \<open>netty_is_sp_lenient (sb ! (0 + n0))\<close> using nth_sp sp32 by simp
    qed
    then show ?thesis by simp
  qed
  have b_start: \<open>netty_find_non_sp_lenient sb n0 (length sb) = Netty_returns (Suc n0)\<close>
    using nth_sp sp32 nth_w1[of 0] vw1[of 0] n1 len
    by (intro es_find_non_sp_lenient_after_separator) auto
  have b_end: \<open>netty_find_sp_lenient sb (Suc n0) (length sb) = length sb\<close>
  proof (rule es_find_sp_lenient_runs_out, intro allI impI)
    fix j assume j: \<open>Suc n0 \<le> j \<and> j < length sb\<close>
    then obtain k where k: \<open>j = n0 + 1 + k\<close> \<open>k < n1\<close> using len by (metis Suc_eq_plus1 le_iff_add less_add_eq_less add.assoc add_less_cancel_left)
    show \<open>\<not> netty_is_sp_lenient (sb ! j)\<close> using k nth_w1 vw1 by simp
  qed
  have c_start: \<open>netty_find_non_sp_lenient sb (length sb) (length sb) = Netty_returns (length sb)\<close> by (rule es_find_non_sp_lenient_at_end)
  have w0_str: \<open>netty_split_first_word_initial_line sb 0 n0 = w0\<close>
    unfolding netty_split_first_word_initial_line_def sb_def L_def using es_lang_ascii_string_infix[of w0 \<open>[]\<close> \<open>[sp_octet] @ w1\<close>] n0 by (simp add: n0_def)
  have w1_str: \<open>netty_split_second_word_initial_line sb (Suc n0) (length sb - Suc n0) = w1\<close>
    unfolding netty_split_second_word_initial_line_def sb_def L_def
    using es_lang_ascii_string_infix[of w1 \<open>w0 @ [sp_octet]\<close> \<open>[]\<close>] n1 len by (simp add: n0_def n1_def sb_def L_def)
  have c_end: \<open>netty_find_end_of_string sb (max (length sb - 1) 0) (length sb) = 0\<close>
    by (subst netty_find_end_of_string_def, subst netty_find_end_of_string_loop.simps) simp
  have goal_eq: \<open>netty_bytes_of_string (w0 @ [sp_octet] @ w1) = sb\<close> by (simp add: sb_def L_def)
  show ?thesis
    unfolding goal_eq
    using sb_ne last_ok a_start a_end b_start b_end c_start w0_str w1_str c_end n0 len
    by (simp del: netty_find_sp_lenient.simps netty_find_non_sp_lenient.simps netty_find_end_of_string_loop.simps add: netty_split_initial_line_def netty_bind_def netty_split_initial_line_words_def Let_def)
qed

lemma es_split_three_visible_words:
  assumes \<open>es_visible_word w0\<close> \<open>es_visible_word w1\<close> \<open>es_visible_word w2\<close>
  shows \<open>netty_split_initial_line True (netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)) = Netty_returns (w0, w1, w2)\<close>
proof -
  define n0 where \<open>n0 = length w0\<close>
  define n1 where \<open>n1 = length w1\<close>
  define n2 where \<open>n2 = length w2\<close>
  define L where \<open>L = w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2\<close>
  define sb where \<open>sb = netty_bytes_of_string L\<close>
  have n0: \<open>0 < n0\<close> and n1: \<open>0 < n1\<close> and n2: \<open>0 < n2\<close> using assms by (auto simp: es_visible_word_def n0_def n1_def n2_def)
  define e1 where \<open>e1 = n0 + 1 + n1\<close>
  have len: \<open>length sb = e1 + 1 + n2\<close> by (simp add: sb_def L_def netty_bytes_of_string_def n0_def n1_def n2_def e1_def)
  have nth_w0: \<open>j < n0 \<Longrightarrow> sb ! j = netty_byte_of_octet (w0 ! j)\<close> for j
    by (simp add: sb_def L_def netty_bytes_of_string_def n0_def nth_append)
  have nth_sp: \<open>sb ! n0 = 32\<close> by (simp add: sb_def L_def netty_bytes_of_string_def n0_def nth_append es_netty_byte_sp_value)
  have nth_w1: \<open>j < n1 \<Longrightarrow> sb ! (n0 + 1 + j) = netty_byte_of_octet (w1 ! j)\<close> for j
    by (simp add: sb_def L_def netty_bytes_of_string_def n0_def n1_def nth_append)
  have nth_sp2: \<open>sb ! e1 = 32\<close> by (simp add: sb_def L_def netty_bytes_of_string_def n0_def n1_def e1_def nth_append es_netty_byte_sp_value)
  have nth_w2: \<open>j < n2 \<Longrightarrow> sb ! (e1 + 1 + j) = netty_byte_of_octet (w2 ! j)\<close> for j
    by (simp add: sb_def L_def netty_bytes_of_string_def n0_def n1_def n2_def e1_def nth_append)
  have sp32: \<open>netty_is_sp_lenient 32\<close> by eval
  have vw0: \<open>k < n0 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w0 ! k)) \<and> \<not> netty_is_whitespace (netty_byte_of_octet (w0 ! k))\<close> for k
    using es_visible_word_bytes(1,2)[OF assms(1), of k] by (simp add: n0_def)
  have vw1: \<open>k < n1 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w1 ! k)) \<and> \<not> netty_is_whitespace (netty_byte_of_octet (w1 ! k))\<close> for k
    using es_visible_word_bytes(1,2)[OF assms(2), of k] by (simp add: n1_def)
  have vw2: \<open>k < n2 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w2 ! k)) \<and> \<not> netty_is_whitespace (netty_byte_of_octet (w2 ! k))\<close> for k
    using es_visible_word_bytes(1,2)[OF assms(3), of k] by (simp add: n2_def)
  have sb_ne: \<open>sb \<noteq> []\<close> using len by auto
  have last_eq: \<open>last sb = netty_byte_of_octet (w2 ! (n2 - 1))\<close>
  proof -
    have \<open>last sb = sb ! (e1 + 1 + (n2 - 1))\<close> using len n2 sb_ne by (simp add: last_conv_nth)
    then show ?thesis using nth_w2[of \<open>n2 - 1\<close>] n2 by simp
  qed
  have last_ok: \<open>\<not> netty_is_control_or_whitespace_ascii_char (last sb)\<close> and last_not_ows: \<open>\<not> netty_is_ows (last sb)\<close>
    using es_visible_word_bytes(3,4)[OF assms(3), of \<open>n2 - 1\<close>] n2 by (simp_all add: n2_def last_eq)
  have a_start: \<open>netty_find_non_sp_lenient sb 0 (length sb) = Netty_returns 0\<close>
    using nth_w0[of 0] vw0[of 0] n0 len
    by (intro es_find_non_sp_lenient_at) auto
  have a_end: \<open>netty_find_sp_lenient sb 0 (length sb) = n0\<close>
  proof -
    have \<open>netty_find_sp_lenient sb 0 (length sb) = 0 + n0\<close>
    proof (rule es_find_sp_lenient_stops)
      show \<open>\<forall>j. 0 \<le> j \<and> j < 0 + n0 \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j)\<close> using nth_w0 vw0 by simp
      show \<open>0 + n0 < length sb\<close> using len n1 by (simp add: e1_def)
      show \<open>netty_is_sp_lenient (sb ! (0 + n0))\<close> using nth_sp sp32 by simp
    qed
    then show ?thesis by simp
  qed
  have b_start: \<open>netty_find_non_sp_lenient sb n0 (length sb) = Netty_returns (Suc n0)\<close>
    using nth_sp sp32 nth_w1[of 0] vw1[of 0] n1 len
    by (intro es_find_non_sp_lenient_after_separator) (auto simp: e1_def)
  have b_end: \<open>netty_find_sp_lenient sb (Suc n0) (length sb) = e1\<close>
  proof -
    have \<open>netty_find_sp_lenient sb (Suc n0) (length sb) = Suc n0 + n1\<close>
    proof (rule es_find_sp_lenient_stops)
      show \<open>\<forall>j. Suc n0 \<le> j \<and> j < Suc n0 + n1 \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j)\<close>
      proof (intro allI impI)
        fix j assume j: \<open>Suc n0 \<le> j \<and> j < Suc n0 + n1\<close>
        then obtain k where \<open>j = n0 + 1 + k\<close> \<open>k < n1\<close> by (metis Suc_eq_plus1 add.assoc le_iff_add less_add_eq_less add_less_cancel_left)
        then show \<open>\<not> netty_is_sp_lenient (sb ! j)\<close> using nth_w1 vw1 by simp
      qed
      show \<open>Suc n0 + n1 < length sb\<close> using len n2 by (simp add: e1_def)
      show \<open>netty_is_sp_lenient (sb ! (Suc n0 + n1))\<close> using nth_sp2 sp32 by (simp add: e1_def)
    qed
    then show ?thesis by (simp add: e1_def)
  qed
  have c_start: \<open>netty_find_non_sp_lenient sb e1 (length sb) = Netty_returns (Suc e1)\<close>
    using nth_sp2 sp32 nth_w2[of 0] vw2[of 0] n2 len
    by (intro es_find_non_sp_lenient_after_separator) auto
  have c_end: \<open>netty_find_end_of_string sb (max (Suc e1 - 1) 0) (length sb) = length sb\<close>
    using n2 len last_not_ows sb_ne by (intro es_find_end_of_string_visible_last) (auto simp: last_conv_nth)
  have w0_str: \<open>netty_split_first_word_initial_line sb 0 n0 = w0\<close>
    unfolding netty_split_first_word_initial_line_def sb_def L_def
    using es_lang_ascii_string_infix[of w0 \<open>[]\<close> \<open>[sp_octet] @ w1 @ [sp_octet] @ w2\<close>] n0 by (simp add: n0_def)
  have w1_str: \<open>netty_split_second_word_initial_line sb (Suc n0) n1 = w1\<close>
    unfolding netty_split_second_word_initial_line_def sb_def L_def
    using es_lang_ascii_string_infix[of w1 \<open>w0 @ [sp_octet]\<close> \<open>[sp_octet] @ w2\<close>] n1 by (simp add: n0_def n1_def)
  have w2_str: \<open>netty_split_third_word_initial_line sb (Suc e1) (length sb - Suc e1) = w2\<close>
    unfolding netty_split_third_word_initial_line_def sb_def L_def
    using es_lang_ascii_string_infix[of w2 \<open>w0 @ [sp_octet] @ w1 @ [sp_octet]\<close> \<open>[]\<close>] n2 len
    by (simp add: n0_def n1_def n2_def e1_def sb_def L_def netty_bytes_of_string_def)
  have goal_eq: \<open>netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) = sb\<close> by (simp add: sb_def L_def)
  show ?thesis
    unfolding goal_eq
    using sb_ne last_ok a_start a_end b_start b_end c_start c_end w0_str w1_str w2_str n0 n2 len
    by (simp del: netty_find_sp_lenient.simps netty_find_non_sp_lenient.simps netty_find_end_of_string_loop.simps
        add: netty_split_initial_line_def netty_bind_def netty_split_initial_line_words_def Let_def e1_def)
qed

section \<open>2. What the decoder accepts\<close>

text \<open>
  If the decoder accepts a request line (@{const netty_request_decoder_create_message} returns, with the assumed fixes AF-03 and AF-06), then each of the three words is in the grammar of its
  nonterminal. Taking the contrapositive: a line with a word outside the grammar is rejected (@{const es_bad_request_line}), provided the split recovers that word (Section 1).
\<close>

lemma es_tchar_of_valid_token_char: \<open>netty_is_valid_token_char (netty_byte_of_octet c) \<Longrightarrow> [c] \<in> lang tchar\<close>
proof -
  have \<open>\<forall>c::octet. netty_is_valid_token_char (netty_byte_of_octet c) \<longrightarrow> netty_octets_match tchar [c]\<close> by eval
  then show \<open>netty_is_valid_token_char (netty_byte_of_octet c) \<Longrightarrow> [c] \<in> lang tchar\<close> by (auto simp: netty_octets_match_iff)
qed

lemma es_token_of_valid_token_chars:
  assumes \<open>w \<noteq> []\<close> \<open>\<forall>c \<in> set w. netty_is_valid_token_char (netty_byte_of_octet c)\<close>
  shows \<open>w \<in> lang token\<close>
proof -
  have \<open>concat (map (\<lambda>c. [c]) w) = w\<close> by (induction w) simp_all
  moreover have \<open>set (map (\<lambda>c. [c]) w) \<subseteq> lang tchar\<close> using assms(2) es_tchar_of_valid_token_char by auto
  ultimately show ?thesis using assms(1) by (auto simp: token_def Plus1_def Suc_le_eq intro!: exI[of _ \<open>map (\<lambda>c. [c]) w\<close>])
qed

lemma es_method_accepted_is_token:
  assumes \<open>netty_http_method_value_of w = Netty_returns m\<close>
  shows \<open>w \<in> lang method\<close>
proof (cases \<open>w \<in> set netty_http_method_constants\<close>)
  case True
  have \<open>\<forall>c \<in> set netty_http_method_constants. netty_octets_match method c\<close> by eval
  with True show ?thesis by (auto simp: netty_octets_match_iff)
next
  case False
  with assms have new: \<open>netty_http_method_new w = Netty_returns m\<close> by (simp add: netty_http_method_value_of_def)
  then have \<open>w \<noteq> []\<close> \<open>netty_validate_char_sequence_token w = None\<close>
    by (auto simp: netty_http_method_new_def split: option.splits if_splits)
  then have \<open>w \<noteq> []\<close> \<open>\<forall>c \<in> set w. netty_is_valid_token_char (netty_byte_of_octet c)\<close>
    by (auto simp: netty_validate_char_sequence_token_def netty_first_index_def split: if_splits)
  then show ?thesis by (simp add: method_def es_token_of_valid_token_chars)
qed

lemma es_version_accepted_is_http_version:
  assumes \<open>netty_http_version_value_of_assumed_fix_af_06 w = Netty_returns v\<close>
  shows \<open>w \<in> lang HTTP_version\<close>
proof -
  from assms have shape: \<open>length w = 8\<close> \<open>take 5 w = ''HTTP/''\<close> \<open>w ! 6 = CHR 0x2E\<close> \<open>netty_character_is_digit (w ! 5)\<close> \<open>netty_character_is_digit (w ! 7)\<close>
    by (auto simp: netty_http_version_value_of_assumed_fix_af_06_def split: if_splits)
  obtain a b c where tl: \<open>drop 5 w = [a, b, c]\<close>
    using shape(1) by (cases \<open>drop 5 w\<close>) (auto simp: length_Suc_conv numeral_eq_Suc)
  have w_eq: \<open>w = ''HTTP/'' @ [a, b, c]\<close> using shape(2) tl by (metis append_take_drop_id)
  then have \<open>w ! 5 = a\<close> \<open>w ! 6 = b\<close> \<open>w ! 7 = c\<close> by simp_all
  with shape have b: \<open>b = CHR 0x2E\<close> and da: \<open>netty_character_is_digit a\<close> and dc: \<open>netty_character_is_digit c\<close> by simp_all
  have digits: \<open>\<forall>d::octet. netty_character_is_digit d \<longrightarrow> d \<in> set ''0123456789''\<close> by eval
  have table: \<open>\<forall>x \<in> set ''0123456789''. \<forall>y \<in> set ''0123456789''. netty_octets_match HTTP_version (''HTTP/'' @ [x, CHR 0x2E, y])\<close> by eval
  from digits da dc table have \<open>netty_octets_match HTTP_version (''HTTP/'' @ [a, CHR 0x2E, c])\<close> by blast
  then show ?thesis using w_eq b by (simp add: netty_octets_match_iff)
qed

lemma es_create_message_returns_grammar:
  assumes \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close>
    \<open>netty_request_decoder_create_message variant (w0, w1, w2) = Netty_returns r\<close>
  shows \<open>w0 \<in> lang method\<close> \<open>w1 \<in> lang request_target\<close> \<open>w2 \<in> lang HTTP_version\<close>
proof -
  from assms(3) obtain m v where
    v: \<open>netty_http_version_value_of_assumed_fix_af_06 w2 = Netty_returns v\<close> and
    m: \<open>netty_http_method_value_of w0 = Netty_returns m\<close> and
    t: \<open>netty_check_request_target_assumed_fix_af_03 w1 = Netty_returns ()\<close>
    using assms(1,2)
    by (auto simp: netty_request_decoder_create_message_def netty_create_message_def netty_http_version_value_of_def netty_bind_def
        split: netty_result.splits option.splits if_splits)
  show \<open>w0 \<in> lang method\<close> by (rule es_method_accepted_is_token[OF m])
  show \<open>w2 \<in> lang HTTP_version\<close> by (rule es_version_accepted_is_http_version[OF v])
  show \<open>w1 \<in> lang request_target\<close> using t by (auto simp: netty_check_request_target_assumed_fix_af_03_def netty_octets_match_iff split: if_splits)
qed

section \<open>3. A bad word makes the line bad, and the grammar row fires\<close>

text \<open>
  The words of a request line of visible words are exactly what the split returns (Section 1). If one of them is outside its nonterminal the decoder throws on the line (Section 2).
\<close>

definition es_visible_request_line :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>es_visible_request_line w0 w1 w2 = (es_visible_word w0 \<and> es_visible_word w1 \<and> es_visible_word w2)\<close>

definition es_words_in_grammar :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>es_words_in_grammar w0 w1 w2 = (w0 \<in> lang method \<and> w1 \<in> lang request_target \<and> w2 \<in> lang HTTP_version)\<close>

theorem es_bad_request_line_of_word_outside_grammar:
  assumes \<open>es_visible_request_line w0 w1 w2\<close> \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close> \<open>\<not> es_words_in_grammar w0 w1 w2\<close>
  shows \<open>es_bad_request_line variant (netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2))\<close>
proof -
  from assms(1) have split: \<open>netty_split_initial_line netty_is_decoding_request (netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)) = Netty_returns (w0, w1, w2)\<close>
    unfolding netty_is_decoding_request_def using es_split_three_visible_words by (auto simp: es_visible_request_line_def)
  have \<open>\<exists>exception. netty_request_decoder_create_message variant (w0, w1, w2) = Netty_throws exception\<close>
  proof (cases \<open>netty_request_decoder_create_message variant (w0, w1, w2)\<close>)
    case (Netty_returns r)
    from es_create_message_returns_grammar[OF assms(2,3) Netty_returns] assms(4)
    show ?thesis by (simp add: es_words_in_grammar_def)
  next
    case (Netty_throws e)
    then show ?thesis by blast
  qed
  with split show ?thesis by (auto simp: es_bad_request_line_def)
qed

subsection \<open>The grammar row fires\<close>

lemma es_octets_not_sp_method: \<open>octets_satisfy (\<lambda>c. c \<noteq> sp_octet) method\<close>
  unfolding method_def by eval

lemma es_octets_not_sp_version: \<open>octets_satisfy (\<lambda>c. c \<noteq> sp_octet) HTTP_version\<close>
  unfolding HTTP_version_def by eval

lemma es_sp_not_in_method: \<open>m \<in> lang method \<Longrightarrow> sp_octet \<notin> set m\<close>
  using octets_satisfy_lang[OF es_octets_not_sp_method] by (auto simp: not_lf_octets)

lemma es_sp_not_in_version: \<open>v \<in> lang HTTP_version \<Longrightarrow> sp_octet \<notin> set v\<close>
  using octets_satisfy_lang[OF es_octets_not_sp_version] by auto

lemma es_words_aux_word_then_sp:
  assumes \<open>\<forall>c \<in> set w. \<not> is_ws_sep c\<close>
  shows \<open>words_aux cur (w @ sp_octet # r) = (if cur = [] \<and> w = [] then words_aux [] r else rev (rev w @ cur) # words_aux [] r)\<close>
  using assms by (induction w arbitrary: cur) (simp_all add: is_ws_sep_def ows_octet_def)

lemma es_words_aux_last_word:
  assumes \<open>\<forall>c \<in> set w. \<not> is_ws_sep c\<close>
  shows \<open>words_aux cur w = (if cur = [] \<and> w = [] then [] else [rev (rev w @ cur)])\<close>
  using assms by (induction w arbitrary: cur) simp_all

lemma es_visible_word_not_ws_sep: \<open>es_visible_word w \<Longrightarrow> \<forall>c \<in> set w. \<not> is_ws_sep c\<close>
proof -
  have \<open>\<forall>c::octet. es_visible_octet c \<longrightarrow> \<not> is_ws_sep c\<close> by eval
  then show \<open>es_visible_word w \<Longrightarrow> ?thesis\<close> by (auto simp: es_visible_word_def)
qed

lemma es_visible_word_not_repaired: \<open>es_visible_word w \<Longrightarrow> \<forall>c \<in> set w. c \<noteq> cr_octet \<and> c \<noteq> nul_octet\<close>
proof -
  have \<open>\<forall>c::octet. es_visible_octet c \<longrightarrow> c \<noteq> cr_octet \<and> c \<noteq> nul_octet\<close> by eval
  then show \<open>es_visible_word w \<Longrightarrow> ?thesis\<close> by (auto simp: es_visible_word_def)
qed

lemma es_visible_word_no_sp: \<open>es_visible_word w \<Longrightarrow> sp_octet \<notin> set w\<close>
proof -
  have \<open>\<forall>c::octet. es_visible_octet c \<longrightarrow> c \<noteq> sp_octet\<close> by eval
  then show \<open>es_visible_word w \<Longrightarrow> ?thesis\<close> by (auto simp: es_visible_word_def)
qed

lemma es_split_at_first_sp:
  assumes \<open>sp_octet \<notin> set x\<close> \<open>sp_octet \<notin> set z\<close> \<open>x @ sp_octet # y = z @ sp_octet # w\<close>
  shows \<open>x = z \<and> y = w\<close>
  using assms
proof (induction x arbitrary: z)
  case Nil
  then show ?case by (cases z) auto
next
  case (Cons a x)
  then show ?case by (cases z) auto
qed

text \<open>
  Without leniency the normalisation is the identity (@{thm normalise_no_leniency}), so the stream is already the request line, CRLF and the rest.
\<close>

lemma es_normalise_of_visible_request_line:
  assumes \<open>es_clean_head raw (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) header_block tail\<close> \<open>es_visible_request_line w0 w1 w2\<close>
  shows \<open>\<exists>rest. normalise no_leniency raw = (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ crlf_octets @ rest\<close>
  using assms(1) by (auto simp: normalise_no_leniency es_clean_head_def)

theorem es_fires_grammar_row_of_bad_visible_line:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>es_clean_head raw (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) header_block tail\<close> \<open>es_visible_request_line w0 w1 w2\<close>
    \<open>\<not> es_words_in_grammar w0 w1 w2\<close>
  shows \<open>fires cfg raw Grammar\<close>
proof -
  from es_normalise_of_visible_request_line[OF assms(2,3)]
  obtain rest where norm: \<open>normalise no_leniency raw = (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ crlf_octets @ rest\<close> ..
  from assms(3) have v: \<open>es_visible_word w0\<close> \<open>es_visible_word w1\<close> \<open>es_visible_word w2\<close> by (simp_all add: es_visible_request_line_def)
  have \<open>normalise no_leniency raw \<in> lang HTTP_message_request \<Longrightarrow> False\<close>
  proof -
    assume \<open>normalise no_leniency raw \<in> lang HTTP_message_request\<close>
    from parses_request_complete[OF this] obtain req where \<open>parses_request (normalise no_leniency raw) req\<close> ..
    then obtain lines where m: \<open>req_method req \<in> lang method\<close> and t: \<open>req_target req \<in> lang request_target\<close> and ver: \<open>req_version req \<in> lang HTTP_version\<close>
      and eq: \<open>normalise no_leniency raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
        concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
      unfolding parses_request_def by blast
    have nolf_req: \<open>lf_octet \<notin> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ [cr_octet])\<close>
      using request_line_contains_no_lf[OF m t ver] by simp
    have nolf_line: \<open>lf_octet \<notin> set ((w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ [cr_octet])\<close>
      using assms(2) by (auto simp: es_clean_head_def)
    have \<open>(req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ [cr_octet]) @ [lf_octet] @
        (concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req) =
        ((w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) @ [cr_octet]) @ [lf_octet] @ rest\<close>
      using eq norm by simp
    from first_lf_unique[OF nolf_req nolf_line this]
    have \<open>req_method req @ sp_octet # req_target req @ sp_octet # req_version req = w0 @ sp_octet # w1 @ sp_octet # w2\<close> by simp
    from es_split_at_first_sp[OF es_sp_not_in_method[OF m] es_visible_word_no_sp[OF v(1)] this]
    have mw: \<open>req_method req = w0\<close> and rest_eq: \<open>req_target req @ sp_octet # req_version req = w1 @ sp_octet # w2\<close> by simp_all
    have rev_eq: \<open>rev (req_version req) @ sp_octet # rev (req_target req) = rev w2 @ sp_octet # rev w1\<close> using arg_cong[where f = rev, OF rest_eq] by simp
    have nsp: \<open>sp_octet \<notin> set (rev (req_version req))\<close> \<open>sp_octet \<notin> set (rev w2)\<close> using es_sp_not_in_version[OF ver] es_visible_word_no_sp[OF v(3)] by simp_all
    from es_split_at_first_sp[OF nsp rev_eq] have vw: \<open>req_version req = w2\<close> and tw: \<open>req_target req = w1\<close> by simp_all
    from m t ver mw tw vw assms(4) show False by (simp add: es_words_in_grammar_def)
  qed
  then show ?thesis using assms(1) by (auto simp: fires.simps)
qed

subsection \<open>The HTTP/0.9 row fires\<close>

text \<open>
  Row R9112-C.1-01 (@{const pred_R9112_C_1_01}): the first line is @{text \<open>method SP request-target\<close>}. It is a lexical check on the head lines, which in a clean head are the first line and the header block.
\<close>

lemma es_fires_http_09_row:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>es_clean_head raw first_line header_block tail\<close> \<open>first_line \<in> lang request_line_09\<close>
  shows \<open>fires cfg raw (Lexical pred_R9112_C_1_01)\<close>
  using es_head_lines_of_clean_head[OF assms(2)] assms(1,3) by (simp add: fires.simps pred_R9112_C_1_01_def)

lemma es_method_octets_visible: \<open>octets_satisfy es_visible_octet method\<close>
  unfolding method_def token_def tchar_def by (simp add: es_visible_octet_def) eval

lemma es_request_target_octets_visible: \<open>octets_satisfy es_visible_octet request_target\<close>
  unfolding request_target_def by (simp add: es_visible_octet_def) eval

lemma es_method_nonempty: \<open>[] \<notin> lang method\<close>
  unfolding lang_iff_rm by eval

lemma es_request_target_nonempty: \<open>[] \<notin> lang request_target\<close>
  unfolding lang_iff_rm by eval

lemma es_method_and_target_visible:
  assumes \<open>w0 \<in> lang method\<close> \<open>w1 \<in> lang request_target\<close> \<open>w0 \<noteq> []\<close> \<open>w1 \<noteq> []\<close>
  shows \<open>es_visible_word w0\<close> \<open>es_visible_word w1\<close>
  using octets_satisfy_lang[OF es_method_octets_visible assms(1)] octets_satisfy_lang[OF es_request_target_octets_visible assms(2)] assms(3,4)
  by (auto simp: es_visible_word_def)

lemma es_http_09_line_is_bad:
  assumes \<open>es_visible_word w0\<close> \<open>es_visible_word w1\<close> \<open>netty_fix_http_version variant\<close>
  shows \<open>es_bad_request_line variant (netty_bytes_of_string (w0 @ [sp_octet] @ w1))\<close>
proof -
  have split: \<open>netty_split_initial_line netty_is_decoding_request (netty_bytes_of_string (w0 @ [sp_octet] @ w1)) = Netty_returns (w0, w1, [])\<close>
    using es_split_two_visible_words[OF assms(1,2)] by (simp add: netty_is_decoding_request_def)
  have \<open>\<exists>exception. netty_request_decoder_create_message variant (w0, w1, []) = Netty_throws exception\<close>
    using assms(3)
    by (simp add: netty_request_decoder_create_message_def netty_create_message_def netty_http_version_value_of_def
        netty_http_version_value_of_assumed_fix_af_06_def netty_bind_def)
  with split show ?thesis by (auto simp: es_bad_request_line_def)
qed

section \<open>4. Trace theorems for all segmentations\<close>

text \<open>
  Each theorem has the shape of @{thm es_c1_trace_of_ws_before_colon_row_for_all_segmentations}: any execution of the machine whose received bytes form a clean head with a defective request line is rejected
  with the status and close of the row that the line violates. The extra scope hypothesis @{text \<open>netty_fix_request_target\<close>} (AF-03) is needed because without the fix the decoder accepts targets
  outside the grammar (see the exception entry for the request target); it is part of the assumed-fixes decoder variant.
\<close>

lemma grammar_row_in_table: \<open>(rq_R9112_2_2_10, Grammar) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

lemma http_09_row_in_table: \<open>(rq_R9112_C_1_01, Lexical pred_R9112_C_1_01) \<in> set requirement_table\<close>
  by (simp add: requirement_table_def)

theorem es_c1_trace_of_bad_visible_request_line_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>netty_fix_request_target (es_mc_decoder_variant config)\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) header_block tail\<close> \<open>es_visible_request_line w0 w1 w2\<close>
    \<open>\<not> es_words_in_grammar w0 w1 w2\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof (rule es_c1_trace_of_violated_row[OF assms(1,2)])
  show \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close>
    unfolding es_row_prescribes_rejection_def
    by (rule exI[of _ rq_R9112_2_2_10], rule exI[of _ Grammar],
        intro conjI grammar_row_in_table assms(6) es_fires_grammar_row_of_bad_visible_line[OF assms(5,8,9,10)] assms(7))
      (simp add: rq_R9112_2_2_10_def mkreq_def requirement_template_def)
  from assms(3) have fixed: \<open>netty_fix_http_version (es_mc_decoder_variant config)\<close> by (simp add: es_bridge_scope_def)
  from es_bad_request_line_of_word_outside_grammar[OF assms(9) fixed assms(4) assms(10)]
  have \<open>es_head_defect (es_mc_decoder_variant config) (netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)) (map netty_bytes_of_string header_block)\<close>
    by (simp add: es_head_defect_def)
  then show \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
    by (rule es_decoder_fails_first_head_of_clean_defective_head[OF assms(3,8)])
qed

corollary es_c1_trace_of_bad_method_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>netty_fix_request_target (es_mc_decoder_variant config)\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) header_block tail\<close> \<open>es_visible_request_line w0 w1 w2\<close> \<open>w0 \<notin> lang method\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations) (auto simp: es_words_in_grammar_def)

corollary es_c1_trace_of_bad_request_target_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>netty_fix_request_target (es_mc_decoder_variant config)\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) header_block tail\<close> \<open>es_visible_request_line w0 w1 w2\<close> \<open>w1 \<notin> lang request_target\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations) (auto simp: es_words_in_grammar_def)

corollary es_c1_trace_of_bad_http_version_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>netty_fix_request_target (es_mc_decoder_variant config)\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) header_block tail\<close> \<open>es_visible_request_line w0 w1 w2\<close> \<open>w2 \<notin> lang HTTP_version\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations) (auto simp: es_words_in_grammar_def)

theorem es_c1_trace_of_http_09_row_for_all_segmentations:
  assumes \<open>es_machine_execution config state trace\<close> \<open>es_mc_pipeline_variant config = es_variant_assumed_fixes\<close> \<open>es_bridge_scope config\<close>
    \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_C_1_01\<close> \<open>rq_close rq_R9112_C_1_01 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) first_line header_block tail\<close> \<open>first_line \<in> lang request_line_09\<close> \<open>first_line \<noteq> []\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
proof -
  from assms(8) obtain m t where mt: \<open>first_line = m @ [sp_octet] @ t\<close> \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close>
    unfolding request_line_09_def by (auto simp: SP_def lang_Octet)
  have ne: \<open>m \<noteq> []\<close> \<open>t \<noteq> []\<close> using mt(2,3) es_method_nonempty es_request_target_nonempty by auto
  from es_method_and_target_visible[OF mt(2,3) ne]
  have v: \<open>es_visible_word m\<close> \<open>es_visible_word t\<close> .
  show ?thesis
  proof (rule es_c1_trace_of_violated_row[OF assms(1,2)])
    show \<open>es_row_prescribes_rejection closing_origins cfg sel (received_bytes trace)\<close>
      unfolding es_row_prescribes_rejection_def
      by (rule exI[of _ rq_R9112_C_1_01], rule exI[of _ \<open>Lexical pred_R9112_C_1_01\<close>],
          intro conjI http_09_row_in_table assms(5) es_fires_http_09_row[OF assms(4,7,8)] assms(6))
        (simp add: rq_R9112_C_1_01_def mkreq_def requirement_template_def)
    from assms(3) have fixed: \<open>netty_fix_http_version (es_mc_decoder_variant config)\<close> by (simp add: es_bridge_scope_def)
    from es_http_09_line_is_bad[OF v fixed] mt(1)
    have \<open>es_head_defect (es_mc_decoder_variant config) (netty_bytes_of_string first_line) (map netty_bytes_of_string header_block)\<close>
      by (simp add: es_head_defect_def)
    then show \<open>es_decoder_fails_first_head config (received_bytes trace)\<close>
      by (rule es_decoder_fails_first_head_of_clean_defective_head[OF assms(3,7)])
  qed
qed

section \<open>5. The assumed-fixes machine\<close>

text \<open>
  The scope hypotheses of Section 4 that concern the configuration all hold for @{const es_machine_assumed_fixes}, so the theorems specialise to it without them.
\<close>

lemma es_machine_assumed_fixes_fixes_request_target: \<open>netty_fix_request_target (es_mc_decoder_variant es_machine_assumed_fixes)\<close>
  by (simp add: es_machine_assumed_fixes_def netty_variant_assumed_fixes_def)

theorem es_c1_trace_of_bad_visible_request_line_assumed_fixes:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_2_2_10\<close> \<open>rq_close rq_R9112_2_2_10 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2) header_block tail\<close> \<open>es_visible_request_line w0 w1 w2\<close>
    \<open>\<not> es_words_in_grammar w0 w1 w2\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms es_machine_assumed_fixes_fixes_request_target
  by (intro es_c1_trace_of_bad_visible_request_line_for_all_segmentations[where config = es_machine_assumed_fixes])
    (simp_all add: es_machine_assumed_fixes_def es_bridge_scope_assumed_fixes[unfolded es_machine_assumed_fixes_def])

theorem es_c1_trace_of_http_09_row_assumed_fixes:
  assumes \<open>es_machine_execution es_machine_assumed_fixes state trace\<close> \<open>lenient cfg = no_leniency\<close> \<open>sel rq_R9112_C_1_01\<close> \<open>rq_close rq_R9112_C_1_01 \<in> closing_origins\<close>
    \<open>es_clean_head (received_bytes trace) first_line header_block tail\<close> \<open>first_line \<in> lang request_line_09\<close> \<open>first_line \<noteq> []\<close>
  shows \<open>malformed_input_rejected closing_origins cfg sel trace\<close>
  using assms
  by (intro es_c1_trace_of_http_09_row_for_all_segmentations[where config = es_machine_assumed_fixes])
    (simp_all add: es_machine_assumed_fixes_def es_bridge_scope_assumed_fixes[unfolded es_machine_assumed_fixes_def])

end
