theory Elasticsearch_Http_Request_Line_Agreement
  imports Elasticsearch_Http_Conformance_C1_Request_Line Elasticsearch_Http_Line_Terminator_Agreement
begin

section \<open>Overview\<close>

text \<open>
  Characterisation of C1, second component: the \<^emph>\<open>request line\<close>, for an arbitrary line of bytes (no ``visible words'' assumption). The specification side is not a new definition; it is
  the existing grammar of the request (@{const parses_request}, @{const complete_request}, @{const stream_malformed}) specialised to its first line, and the one request-line row
  that is not a grammar rule (R9110-6.2-06, @{const pred_R9110_6_2_06}, a MAY: the server can refuse a major version it does not serve, and Elasticsearch does, with a 505).

  RFC 9112 \<section>3: @{verbatim \<open>request-line = method SP request-target SP HTTP-version\<close>}; \<section>3.1: @{verbatim \<open>method = token\<close>}; \<section>3.2 @{verbatim \<open>request-target\<close>}; \<section>2.3
  @{verbatim \<open>HTTP-version = HTTP-name "/" DIGIT "." DIGIT\<close>}. Under the strict-parser policy (AF-20, AF-21, AF-06, AF-03) the decoder accepts a line exactly when it is of this form.

  \<^enum> Section 1, specification side. @{text es_request_line_in_grammar} (the line is @{text \<open>method SP request-target SP HTTP-version\<close>}) and @{text es_request_line_accepted_by_spec}
    (additionally the version row does not fire). @{text request_line_outside_grammar_stream_malformed}: a stream whose first line, up to the first CRLF, is not in the grammar, is malformed.
    This covers bare CR, doubled SP, HTAB or other separators, leading or trailing white space, a missing word, and HTTP/0.9, with one proof.
  \<^enum> Section 2, the split. @{text es_split_three_words_found}: on a line @{text \<open>w0 SP w1 SP w2\<close>} whose words are non-empty and contain no lenient separator, the split of
    @{const netty_split_initial_line} returns exactly the three words; @{text es_split_of_shape}: without the extra conditions it throws or returns the three words (never anything else).
  \<^enum> Section 3, the AF-21 shape test. @{text es_af21_shape_decomposition}, @{text es_af21_shape_of_decomposition}, @{text es_octet_decomposition_of_shape}: the computable shape test
    is equivalent to the decomposition @{text \<open>w0 SP w1 SP w2\<close>} into non-empty words without SP or any other lenient separator.
  \<^enum> Section 4, soundness. @{text es_request_line_stage_accepts_only_spec_lines}: if the request-line stage hands over to the header phase, the line is accepted by the specification
    (@{text es_create_message_accepted_by_spec}: method token, request-target and HTTP-version of the grammar, major version 1).
  \<^enum> Section 5, completeness. @{text es_request_line_stage_accepts_spec_lines}: a line accepted by the specification and within the length limit (AF-18) is handed over to the header phase
    (the helpers show that the line parser returns a line that fits, that a token is a valid method, that the version has major 1 and that a request-target of the grammar is encoding-safe).
  \<^enum> Section 6, agreement. @{text es_request_line_agreement}: the stage hands over exactly the lines the specification accepts; @{text es_request_line_outside_grammar_rejected}: a stream whose first
    line is not in the grammar is malformed for the specification and the decoder fails the stage. The version row is a MAY, so a line of the grammar with major version other than 1
    is accepted by the grammar and refused by the decoder with a 505: a choice permitted by RFC 9110 \<section>6.2, not a divergence.
\<close>

section \<open>1. Specification side\<close>

definition es_request_line_in_grammar :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>es_request_line_in_grammar line =
    (\<exists>m t v. line = m @ [sp_octet] @ t @ [sp_octet] @ v \<and> m \<in> lang method \<and> t \<in> lang request_target \<and> v \<in> lang HTTP_version)\<close>

text \<open>
  The version row R9110-6.2-06 (``A server can send a 505 (HTTP Version Not Supported) response if it wishes, for any reason, to refuse service of the client's major protocol version'') is
  a MAY and so not in the default selection of rows; a server that uses it refuses every line whose major version is not 1. Elasticsearch does (AF-06), so the decoder's notion
  of acceptable line is the grammar together with the version row not firing.
\<close>

definition es_request_line_accepted_by_spec :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>es_request_line_accepted_by_spec line =
    (\<exists>m t v. line = m @ [sp_octet] @ t @ [sp_octet] @ v \<and> m \<in> lang method \<and> t \<in> lang request_target \<and> v \<in> lang HTTP_version \<and>
       \<not> pred_R9110_6_2_06 default_config (mk_req m t v [] []))\<close>

lemma es_request_line_accepted_in_grammar: \<open>es_request_line_accepted_by_spec line \<Longrightarrow> es_request_line_in_grammar line\<close>
  unfolding es_request_line_accepted_by_spec_def es_request_line_in_grammar_def by blast

lemma es_request_line_in_grammar_iff_lang: \<open>es_request_line_in_grammar line \<longleftrightarrow> line \<in> lang request_line\<close>
  unfolding es_request_line_in_grammar_def request_line_def SP_def by (simp add: lang_Octet) blast

lemma es_parses_request_request_line:
  assumes \<open>parses_request raw req\<close>
  obtains remainder where \<open>raw = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ [cr_octet] @ [lf_octet] @ remainder\<close>
    \<open>lf_octet \<notin> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close>
    \<open>es_request_line_in_grammar (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close>
proof -
  from assms obtain lines where
    m: \<open>req_method req \<in> lang method\<close> and t: \<open>req_target req \<in> lang request_target\<close> and v: \<open>req_version req \<in> lang HTTP_version\<close> and
    raw: \<open>raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def by blast
  have \<open>raw = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ [cr_octet] @ [lf_octet] @
      (concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req)\<close>
    using raw by simp
  moreover have \<open>lf_octet \<notin> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close>
    by (rule request_line_contains_no_lf[OF m t v])
  moreover have \<open>es_request_line_in_grammar (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close>
    unfolding es_request_line_in_grammar_def using m t v by blast
  ultimately show thesis by (rule that)
qed

text \<open>
  RFC 9112 \<section>3 and \<section>2.2: the first line of a request is the octets up to the first CRLF. If the first LF of the stream follows a CR that ends a line not in the grammar, no prefix
  of the stream and no extension of it is a complete request (a complete request would have the same first line, by uniqueness of the first LF), so the stream is malformed.
\<close>

theorem request_line_outside_grammar_stream_malformed:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>raw = line @ [cr_octet] @ [lf_octet] @ rest\<close> \<open>lf_octet \<notin> set line\<close> \<open>\<not> es_request_line_in_grammar line\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  have key: \<open>\<not> complete_request cfg sel msg\<close> if rel: \<open>(\<exists>tail. raw = msg @ tail) \<or> (\<exists>ext. msg = raw @ ext)\<close> for msg
  proof
    assume \<open>complete_request cfg sel msg\<close>
    then obtain req where \<open>parses_request (normalise (lenient cfg) msg) req\<close> unfolding complete_request_def by blast
    with assms(1) have \<open>parses_request msg req\<close> by (simp only: normalise_no_leniency)
    from es_parses_request_request_line[OF this] obtain remainder where
      msg: \<open>msg = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ [cr_octet] @ [lf_octet] @ remainder\<close> and
      nolf: \<open>lf_octet \<notin> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close> and
      grammar: \<open>es_request_line_in_grammar (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close> .
    let ?l = \<open>req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req\<close>
    have nolf1: \<open>lf_octet \<notin> set (?l @ [cr_octet])\<close> using nolf by simp
    have nolf2: \<open>lf_octet \<notin> set (line @ [cr_octet])\<close> using assms(3) by simp
    from rel have \<open>?l @ [cr_octet] = line @ [cr_octet]\<close>
    proof
      assume \<open>\<exists>tail. raw = msg @ tail\<close>
      then obtain tail where \<open>raw = msg @ tail\<close> by blast
      with msg assms(2) have \<open>(line @ [cr_octet]) @ [lf_octet] @ rest = (?l @ [cr_octet]) @ [lf_octet] @ (remainder @ tail)\<close> by simp
      from first_lf_unique[OF nolf2 nolf1 this] show ?thesis by simp
    next
      assume \<open>\<exists>ext. msg = raw @ ext\<close>
      then obtain ext where \<open>msg = raw @ ext\<close> by blast
      with msg assms(2) have \<open>(?l @ [cr_octet]) @ [lf_octet] @ remainder = (line @ [cr_octet]) @ [lf_octet] @ (rest @ ext)\<close> by simp
      from first_lf_unique[OF nolf1 nolf2 this] show ?thesis by simp
    qed
    then have \<open>?l = line\<close> by simp
    with grammar assms(4) show False by simp
  qed
  show ?thesis unfolding stream_malformed_def stream_incomplete_def stream_well_formed_def using key by blast
qed

section \<open>2. The split of a line of three words\<close>

lemma es_ows_is_sp_lenient: \<open>netty_is_ows b \<Longrightarrow> netty_is_sp_lenient b\<close>
  unfolding netty_is_ows_def by (auto simp: netty_is_sp_lenient_def) eval+

text \<open>
  @{const netty_split_initial_line} on a line @{text \<open>w0 SP w1 SP w2\<close>} whose words are non-empty and contain no lenient separator, so that each scan stops at the SP that
  ends its word. The scans that skip separators (@{const netty_find_non_sp_lenient}) throw at a whitespace byte that is not a lenient separator (HTAB, VT, FF, CR and SP are;
  the other whitespace bytes, such as 0x1C to 0x1F, are not), so the first byte of a word must not be one; the final check rejects a line whose last byte is a control or whitespace
  byte. Under those conditions the split returns the three words.
\<close>

lemma es_split_three_words_found:
  assumes \<open>w0 \<noteq> []\<close> \<open>w1 \<noteq> []\<close> \<open>w2 \<noteq> []\<close>
    \<open>\<forall>c \<in> set w0. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> \<open>\<forall>c \<in> set w1. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
    \<open>\<forall>c \<in> set w2. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
    \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w0))\<close> \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w1))\<close>
    \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w2))\<close> \<open>\<not> netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet (last w2))\<close>
  shows \<open>netty_split_initial_line True (netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)) = Netty_returns (w0, w1, w2)\<close>
proof -
  define n0 where \<open>n0 = length w0\<close>
  define n1 where \<open>n1 = length w1\<close>
  define n2 where \<open>n2 = length w2\<close>
  define L where \<open>L = w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2\<close>
  define sb where \<open>sb = netty_bytes_of_string L\<close>
  have n0: \<open>0 < n0\<close> and n1: \<open>0 < n1\<close> and n2: \<open>0 < n2\<close> using assms(1-3) by (auto simp: n0_def n1_def n2_def)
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
  have vw0: \<open>k < n0 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w0 ! k))\<close> for k
    by (rule bspec[OF assms(4)]) (simp add: n0_def)
  have vw1: \<open>k < n1 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w1 ! k))\<close> for k
    by (rule bspec[OF assms(5)]) (simp add: n1_def)
  have vw2: \<open>k < n2 \<Longrightarrow> \<not> netty_is_sp_lenient (netty_byte_of_octet (w2 ! k))\<close> for k
    by (rule bspec[OF assms(6)]) (simp add: n2_def)
  have fw0: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (w0 ! 0))\<close> using assms(7,1) by (simp add: hd_conv_nth)
  have fw1: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (w1 ! 0))\<close> using assms(8,2) by (simp add: hd_conv_nth)
  have fw2: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (w2 ! 0))\<close> using assms(9,3) by (simp add: hd_conv_nth)
  have sb_ne: \<open>sb \<noteq> []\<close> using len by auto
  have last_eq: \<open>last sb = netty_byte_of_octet (w2 ! (n2 - 1))\<close>
  proof -
    have \<open>last sb = sb ! (e1 + 1 + (n2 - 1))\<close> using len n2 sb_ne by (simp add: last_conv_nth)
    then show ?thesis using nth_w2[of \<open>n2 - 1\<close>] n2 by simp
  qed
  have last_ok: \<open>\<not> netty_is_control_or_whitespace_ascii_char (last sb)\<close>
    using assms(10,3) n2 by (simp add: last_eq last_conv_nth n2_def)
  have last_not_ows: \<open>\<not> netty_is_ows (last sb)\<close>
    using es_ows_is_sp_lenient vw2[of \<open>n2 - 1\<close>] n2 by (auto simp: last_eq)
  have a_start: \<open>netty_find_non_sp_lenient sb 0 (length sb) = Netty_returns 0\<close>
    using nth_w0[of 0] vw0[of 0] fw0 n0 len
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
    using nth_sp sp32 nth_w1[of 0] vw1[of 0] fw1 n1 len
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
    using nth_sp2 sp32 nth_w2[of 0] vw2[of 0] fw2 n2 len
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

text \<open>
  The complete statement for such a line: the split either throws (a word starts with a whitespace byte that is not a lenient separator, or the line ends in a control or whitespace
  byte) or returns the three words.
\<close>

lemma es_split_of_shape:
  assumes \<open>w0 \<noteq> []\<close> \<open>w1 \<noteq> []\<close> \<open>w2 \<noteq> []\<close>
    \<open>\<forall>c \<in> set w0. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> \<open>\<forall>c \<in> set w1. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
    \<open>\<forall>c \<in> set w2. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
  shows \<open>(\<exists>e. netty_split_initial_line True (netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)) = Netty_throws e) \<or>
    netty_split_initial_line True (netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)) = Netty_returns (w0, w1, w2)\<close>
proof (cases \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w0)) \<and> \<not> netty_is_whitespace (netty_byte_of_octet (hd w1)) \<and>
    \<not> netty_is_whitespace (netty_byte_of_octet (hd w2)) \<and> \<not> netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet (last w2))\<close>)
  case True
  then show ?thesis using es_split_three_words_found[OF assms] by blast
next
  case False
  define sb where \<open>sb = netty_bytes_of_string (w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2)\<close>
  show ?thesis
  proof (cases \<open>netty_is_control_or_whitespace_ascii_char (netty_byte_of_octet (last w2))\<close>)
    case True
    have lsb: \<open>last sb = netty_byte_of_octet (last w2)\<close> using assms(3) by (simp add: sb_def netty_bytes_of_string_def last_map)
    have \<open>\<exists>e. netty_split_initial_line True sb = Netty_throws e\<close>
      using True lsb by (cases \<open>sb = []\<close>) (simp_all add: netty_split_initial_line_def)
    then show ?thesis unfolding sb_def by blast
  next
    case last_ok: False
    define n0 where \<open>n0 = length w0\<close>
    define n1 where \<open>n1 = length w1\<close>
    define n2 where \<open>n2 = length w2\<close>
    define e1 where \<open>e1 = n0 + 1 + n1\<close>
    have n0: \<open>0 < n0\<close> and n1: \<open>0 < n1\<close> and n2: \<open>0 < n2\<close> using assms(1-3) by (auto simp: n0_def n1_def n2_def)
    have len: \<open>length sb = e1 + 1 + n2\<close> by (simp add: sb_def netty_bytes_of_string_def n0_def n1_def n2_def e1_def)
    have nth_w0: \<open>sb ! 0 = netty_byte_of_octet (hd w0)\<close> using assms(1) by (cases w0) (simp_all add: sb_def netty_bytes_of_string_def)
    have nth_sp: \<open>sb ! n0 = 32\<close> by (simp add: sb_def netty_bytes_of_string_def n0_def nth_append es_netty_byte_sp_value)
    have nth_w1: \<open>sb ! Suc n0 = netty_byte_of_octet (hd w1)\<close> using assms(2)
      by (cases w1) (simp_all add: sb_def netty_bytes_of_string_def n0_def nth_append)
    have nth_sp2: \<open>sb ! e1 = 32\<close> by (simp add: sb_def netty_bytes_of_string_def n0_def n1_def e1_def nth_append es_netty_byte_sp_value)
    have nth_w2: \<open>sb ! Suc e1 = netty_byte_of_octet (hd w2)\<close> using assms(3)
      by (cases w2) (simp_all add: sb_def netty_bytes_of_string_def n0_def n1_def e1_def nth_append)
    have sp32: \<open>netty_is_sp_lenient 32\<close> by eval
    have vh0: \<open>\<not> netty_is_sp_lenient (netty_byte_of_octet (hd w0))\<close> using assms(1,4) by auto
    have vh1: \<open>\<not> netty_is_sp_lenient (netty_byte_of_octet (hd w1))\<close> using assms(2,5) by auto
    have vh2: \<open>\<not> netty_is_sp_lenient (netty_byte_of_octet (hd w2))\<close> using assms(3,6) by auto
    have sb_ne: \<open>sb \<noteq> []\<close> using len by auto
    have last_not: \<open>\<not> netty_is_control_or_whitespace_ascii_char (last sb)\<close>
      using last_ok assms(3) by (simp add: sb_def netty_bytes_of_string_def last_map)
    have a_end: \<open>netty_find_sp_lenient sb 0 (length sb) = n0\<close>
    proof -
      have \<open>netty_find_sp_lenient sb 0 (length sb) = 0 + n0\<close>
      proof (rule es_find_sp_lenient_stops)
        show \<open>\<forall>j. 0 \<le> j \<and> j < 0 + n0 \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j)\<close>
          using assms(4) by (auto simp: sb_def netty_bytes_of_string_def n0_def nth_append)
        show \<open>0 + n0 < length sb\<close> using len n1 by (simp add: e1_def)
        show \<open>netty_is_sp_lenient (sb ! (0 + n0))\<close> using nth_sp sp32 by simp
      qed
      then show ?thesis by simp
    qed
    have b_end: \<open>netty_find_sp_lenient sb (Suc n0) (length sb) = e1\<close>
    proof -
      have \<open>netty_find_sp_lenient sb (Suc n0) (length sb) = Suc n0 + n1\<close>
      proof (rule es_find_sp_lenient_stops)
        show \<open>\<forall>j. Suc n0 \<le> j \<and> j < Suc n0 + n1 \<longrightarrow> \<not> netty_is_sp_lenient (sb ! j)\<close>
        proof (intro allI impI)
          fix j assume j: \<open>Suc n0 \<le> j \<and> j < Suc n0 + n1\<close>
          have jl: \<open>j - Suc n0 < length w1\<close> using j n1_def by arith
          have \<open>sb ! j = netty_byte_of_octet (w1 ! (j - Suc n0))\<close> using j jl
            by (simp add: sb_def netty_bytes_of_string_def n0_def n1_def nth_append)
          moreover have \<open>w1 ! (j - Suc n0) \<in> set w1\<close> using jl by simp
          ultimately show \<open>\<not> netty_is_sp_lenient (sb ! j)\<close> using assms(5) by auto
        qed
        show \<open>Suc n0 + n1 < length sb\<close> using len n2 by (simp add: e1_def)
        show \<open>netty_is_sp_lenient (sb ! (Suc n0 + n1))\<close> using nth_sp2 sp32 by (simp add: e1_def)
      qed
      then show ?thesis by (simp add: e1_def)
    qed
    have throws0: \<open>netty_is_whitespace (netty_byte_of_octet (hd w0)) \<Longrightarrow> \<exists>e. netty_split_initial_line True sb = Netty_throws e\<close>
    proof -
      assume ws: \<open>netty_is_whitespace (netty_byte_of_octet (hd w0))\<close>
      have \<open>netty_find_non_sp_lenient sb 0 (length sb) = Netty_throws (Illegal_argument_exception ''Invalid separator'')\<close>
        using nth_w0 vh0 ws len by (subst netty_find_non_sp_lenient.simps) auto
      then show ?thesis using last_not sb_ne by (auto simp: netty_split_initial_line_def netty_bind_def)
    qed
    have a_start: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w0)) \<Longrightarrow> netty_find_non_sp_lenient sb 0 (length sb) = Netty_returns 0\<close>
      using nth_w0 vh0 len by (intro es_find_non_sp_lenient_at) auto
    have throws1: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w0)) \<Longrightarrow> netty_is_whitespace (netty_byte_of_octet (hd w1)) \<Longrightarrow>
        \<exists>e. netty_split_initial_line True sb = Netty_throws e\<close>
    proof -
      assume fw0: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w0))\<close> and ws: \<open>netty_is_whitespace (netty_byte_of_octet (hd w1))\<close>
      have \<open>netty_find_non_sp_lenient sb n0 (length sb) = Netty_throws (Illegal_argument_exception ''Invalid separator'')\<close>
        using nth_sp sp32 nth_w1 vh1 ws len n1
        by (subst netty_find_non_sp_lenient.simps, subst netty_find_non_sp_lenient.simps) (auto simp: e1_def)
      then show ?thesis using last_not sb_ne a_start[OF fw0] a_end by (auto simp del: netty_find_sp_lenient.simps netty_find_non_sp_lenient.simps netty_find_end_of_string_loop.simps simp: netty_split_initial_line_def netty_bind_def Let_def)
    qed
    have throws2: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w0)) \<Longrightarrow> \<not> netty_is_whitespace (netty_byte_of_octet (hd w1)) \<Longrightarrow>
        netty_is_whitespace (netty_byte_of_octet (hd w2)) \<Longrightarrow> \<exists>e. netty_split_initial_line True sb = Netty_throws e\<close>
    proof -
      assume fw0: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w0))\<close> and fw1: \<open>\<not> netty_is_whitespace (netty_byte_of_octet (hd w1))\<close>
        and ws: \<open>netty_is_whitespace (netty_byte_of_octet (hd w2))\<close>
      have b_start: \<open>netty_find_non_sp_lenient sb n0 (length sb) = Netty_returns (Suc n0)\<close>
        using nth_sp sp32 nth_w1 vh1 fw1 len n1 by (intro es_find_non_sp_lenient_after_separator) (auto simp: e1_def)
      have \<open>netty_find_non_sp_lenient sb e1 (length sb) = Netty_throws (Illegal_argument_exception ''Invalid separator'')\<close>
        using nth_sp2 sp32 nth_w2 vh2 ws len n2 by (subst netty_find_non_sp_lenient.simps, subst netty_find_non_sp_lenient.simps) auto
      then show ?thesis using last_not sb_ne a_start[OF fw0] a_end b_start b_end by (auto simp del: netty_find_sp_lenient.simps netty_find_non_sp_lenient.simps netty_find_end_of_string_loop.simps simp: netty_split_initial_line_def netty_bind_def Let_def)
    qed
    show ?thesis using throws0 throws1 throws2 False last_ok by (auto simp: sb_def)
  qed
qed

section \<open>3. The AF-21 shape test and the decomposition of a line\<close>

text \<open>
  The assumed fix of AF-21 is a computable test on the signed bytes of the line. It is equivalent to the decomposition @{text \<open>w0 SP w1 SP w2\<close>} into three non-empty words without
  SP and without any other lenient separator, which is what the split of Section 2 needs.
\<close>

lemma es_split_at_first_byte:
  assumes \<open>drop (length (takeWhile (\<lambda>b. b \<noteq> x) xs)) xs \<noteq> []\<close>
  shows \<open>xs = takeWhile (\<lambda>b. b \<noteq> x) xs @ x # drop (Suc (length (takeWhile (\<lambda>b. b \<noteq> x) xs))) xs\<close>
    \<open>x \<notin> set (takeWhile (\<lambda>b. b \<noteq> x) xs)\<close>
proof -
  have dw: \<open>drop (length (takeWhile (\<lambda>b. b \<noteq> x) xs)) xs = dropWhile (\<lambda>b. b \<noteq> x) xs\<close> by (simp add: dropWhile_eq_drop)
  with assms have \<open>\<not> (hd (dropWhile (\<lambda>b. b \<noteq> x) xs) \<noteq> x)\<close> by (intro hd_dropWhile) auto
  then have \<open>hd (drop (length (takeWhile (\<lambda>b. b \<noteq> x) xs)) xs) = x\<close> using dw by simp
  then have \<open>drop (length (takeWhile (\<lambda>b. b \<noteq> x) xs)) xs = x # drop (Suc (length (takeWhile (\<lambda>b. b \<noteq> x) xs))) xs\<close>
    using assms by (cases \<open>drop (length (takeWhile (\<lambda>b. b \<noteq> x) xs)) xs\<close>) (auto simp: drop_Suc drop_tl)
  then show \<open>xs = takeWhile (\<lambda>b. b \<noteq> x) xs @ x # drop (Suc (length (takeWhile (\<lambda>b. b \<noteq> x) xs))) xs\<close>
    by (metis append_take_drop_id takeWhile_eq_take)
  show \<open>x \<notin> set (takeWhile (\<lambda>b. b \<noteq> x) xs)\<close> by (auto dest: set_takeWhileD)
qed

lemma es_af21_shape_decomposition:
  assumes \<open>netty_strict_request_line_shape_assumed_fix_af_21 line\<close>
  obtains a b c where \<open>line = a @ 32 # b @ 32 # c\<close> \<open>a \<noteq> []\<close> \<open>b \<noteq> []\<close> \<open>c \<noteq> []\<close> \<open>32 \<notin> set a\<close> \<open>32 \<notin> set b\<close> \<open>32 \<notin> set c\<close>
    \<open>\<forall>x \<in> set a \<union> set b \<union> set c. \<not> netty_is_sp_lenient x\<close>
proof -
  define a where \<open>a = takeWhile (\<lambda>b. b \<noteq> 32) line\<close>
  define r1 where \<open>r1 = drop (length a) line\<close>
  define b where \<open>b = takeWhile (\<lambda>x. x \<noteq> 32) (drop 1 r1)\<close>
  define r2 where \<open>r2 = drop (1 + length b) r1\<close>
  define c where \<open>c = drop 1 r2\<close>
  from assms have sh: \<open>a \<noteq> []\<close> \<open>r1 \<noteq> []\<close> \<open>b \<noteq> []\<close> \<open>r2 \<noteq> []\<close> \<open>c \<noteq> []\<close> \<open>32 \<notin> set c\<close> \<open>\<forall>x \<in> set line. x = 32 \<or> \<not> netty_is_sp_lenient x\<close>
    unfolding netty_strict_request_line_shape_assumed_fix_af_21_def Let_def a_def r1_def b_def r2_def c_def by simp_all
  have e1: \<open>line = a @ 32 # drop (Suc (length a)) line\<close> and na: \<open>32 \<notin> set a\<close>
    using es_split_at_first_byte[of 32 line] sh(2) unfolding a_def r1_def by simp_all
  have d1: \<open>drop 1 r1 = drop (Suc (length a)) line\<close> by (simp add: r1_def)
  have e2: \<open>drop 1 r1 = b @ 32 # drop (Suc (length b)) (drop 1 r1)\<close> and nb: \<open>32 \<notin> set b\<close>
    using es_split_at_first_byte[of 32 \<open>drop 1 r1\<close>] sh(4) unfolding b_def r2_def by (simp_all add: drop_drop add.commute)
  have d2: \<open>c = drop (Suc (length b)) (drop 1 r1)\<close> by (simp add: c_def r2_def drop_drop add.commute)
  have line: \<open>line = a @ 32 # b @ 32 # c\<close> using e1 d1 e2 d2 by simp
  have \<open>\<forall>x \<in> set a \<union> set b \<union> set c. \<not> netty_is_sp_lenient x\<close>
  proof
    fix x assume x: \<open>x \<in> set a \<union> set b \<union> set c\<close>
    then have \<open>x \<in> set line\<close> using line by auto
    moreover have \<open>x \<noteq> 32\<close> using x na nb sh(6) by auto
    ultimately show \<open>\<not> netty_is_sp_lenient x\<close> using sh(7) by blast
  qed
  then show thesis using that[OF line sh(1) sh(3) sh(5) na nb sh(6)] by blast
qed

lemma es_takeWhile_before_first_byte: \<open>x \<notin> set a \<Longrightarrow> takeWhile (\<lambda>b. b \<noteq> x) (a @ x # r) = a\<close>
  by (induction a) auto

lemma es_af21_shape_of_decomposition:
  assumes \<open>a \<noteq> []\<close> \<open>b \<noteq> []\<close> \<open>c \<noteq> []\<close> \<open>32 \<notin> set a\<close> \<open>32 \<notin> set b\<close> \<open>32 \<notin> set c\<close> \<open>\<forall>x \<in> set a \<union> set b \<union> set c. \<not> netty_is_sp_lenient x\<close>
  shows \<open>netty_strict_request_line_shape_assumed_fix_af_21 (a @ 32 # b @ 32 # c)\<close>
proof -
  have ta: \<open>takeWhile (\<lambda>x. x \<noteq> 32) (a @ 32 # b @ 32 # c) = a\<close> using assms(4) by (rule es_takeWhile_before_first_byte)
  have tb: \<open>takeWhile (\<lambda>x. x \<noteq> 32) (b @ 32 # c) = b\<close> using assms(5) by (rule es_takeWhile_before_first_byte)
  show ?thesis
    using assms ta tb
    by (auto simp: netty_strict_request_line_shape_assumed_fix_af_21_def Let_def)
qed

lemma es_octet_decomposition_of_shape:
  assumes \<open>netty_strict_request_line_shape_assumed_fix_af_21 (netty_bytes_of_string l)\<close>
  obtains w0 w1 w2 where \<open>l = w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2\<close> \<open>w0 \<noteq> []\<close> \<open>w1 \<noteq> []\<close> \<open>w2 \<noteq> []\<close>
    \<open>sp_octet \<notin> set w0\<close> \<open>sp_octet \<notin> set w1\<close> \<open>sp_octet \<notin> set w2\<close>
    \<open>\<forall>c \<in> set w0. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> \<open>\<forall>c \<in> set w1. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
    \<open>\<forall>c \<in> set w2. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
proof -
  from es_af21_shape_decomposition[OF assms] obtain a b c where
    eq: \<open>netty_bytes_of_string l = a @ 32 # b @ 32 # c\<close> and ne: \<open>a \<noteq> []\<close> \<open>b \<noteq> []\<close> \<open>c \<noteq> []\<close> and nsp: \<open>32 \<notin> set a\<close> \<open>32 \<notin> set b\<close> \<open>32 \<notin> set c\<close> and
    len: \<open>\<forall>x \<in> set a \<union> set b \<union> set c. \<not> netty_is_sp_lenient x\<close> by blast
  from eq obtain w0 r0 where l0: \<open>l = w0 @ r0\<close> \<open>map netty_byte_of_octet w0 = a\<close> \<open>map netty_byte_of_octet r0 = 32 # b @ 32 # c\<close>
    unfolding netty_bytes_of_string_def by (auto simp: map_eq_append_conv)
  from l0(3) obtain s0 r1 where r0: \<open>r0 = s0 # r1\<close> \<open>netty_byte_of_octet s0 = 32\<close> \<open>map netty_byte_of_octet r1 = b @ 32 # c\<close> by (auto simp: map_eq_Cons_conv)
  from r0(3) obtain w1 r2 where r1: \<open>r1 = w1 @ r2\<close> \<open>map netty_byte_of_octet w1 = b\<close> \<open>map netty_byte_of_octet r2 = 32 # c\<close> by (auto simp: map_eq_append_conv)
  from r1(3) obtain s1 w2 where r2: \<open>r2 = s1 # w2\<close> \<open>netty_byte_of_octet s1 = 32\<close> \<open>map netty_byte_of_octet w2 = c\<close> by (auto simp: map_eq_Cons_conv)
  have s0: \<open>s0 = sp_octet\<close> and s1: \<open>s1 = sp_octet\<close> using r0(2) r2(2) es_netty_byte_sp by blast+
  have l: \<open>l = w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2\<close> using l0(1) r0(1) r1(1) r2(1) s0 s1 by simp
  have sa: \<open>set a = netty_byte_of_octet ` set w0\<close> and sb: \<open>set b = netty_byte_of_octet ` set w1\<close> and sc: \<open>set c = netty_byte_of_octet ` set w2\<close>
    using l0(2) r1(2) r2(3) by auto
  show thesis
  proof (rule that[OF l])
    show \<open>w0 \<noteq> []\<close> \<open>w1 \<noteq> []\<close> \<open>w2 \<noteq> []\<close> using ne l0(2) r1(2) r2(3) by auto
    show \<open>sp_octet \<notin> set w0\<close> using nsp(1) sa es_netty_byte_sp_value by auto
    show \<open>sp_octet \<notin> set w1\<close> using nsp(2) sb es_netty_byte_sp_value by auto
    show \<open>sp_octet \<notin> set w2\<close> using nsp(3) sc es_netty_byte_sp_value by auto
    show \<open>\<forall>c \<in> set w0. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> using len sa by auto
    show \<open>\<forall>c \<in> set w1. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> using len sb by auto
    show \<open>\<forall>c \<in> set w2. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> using len sc by auto
  qed
qed

section \<open>4. Soundness: the stage hands over only lines the specification accepts\<close>

text \<open>
  The version check of AF-06 lets only major version 1 through (the Java quote is with the definition of @{const netty_http_version_value_of_assumed_fix_af_06}), which is exactly
  the version row R9110-6.2-06 not firing.
\<close>

lemma es_version_accepted_major_one:
  assumes \<open>netty_http_version_value_of_assumed_fix_af_06 w = Netty_returns v\<close>
  shows \<open>length w = 8\<close> \<open>octet_code (w ! 5) = 49\<close>
  using assms by (auto simp: netty_http_version_value_of_assumed_fix_af_06_def split: if_splits)

lemma es_create_message_accepted_by_spec:
  assumes \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close>
    \<open>netty_request_decoder_create_message variant (w0, w1, w2) = Netty_returns r\<close>
  shows \<open>w0 \<in> lang method\<close> \<open>w1 \<in> lang request_target\<close> \<open>w2 \<in> lang HTTP_version\<close> \<open>\<not> pred_R9110_6_2_06 default_config (mk_req w0 w1 w2 [] [])\<close>
proof -
  show \<open>w0 \<in> lang method\<close> \<open>w1 \<in> lang request_target\<close> \<open>w2 \<in> lang HTTP_version\<close> using es_create_message_returns_grammar[OF assms] by blast+
  from assms(3) obtain v where v: \<open>netty_http_version_value_of_assumed_fix_af_06 w2 = Netty_returns v\<close>
    using assms(1)
    by (auto simp: netty_request_decoder_create_message_def netty_create_message_def netty_http_version_value_of_def netty_bind_def
        split: netty_result.splits option.splits if_splits)
  from es_version_accepted_major_one[OF v] show \<open>\<not> pred_R9110_6_2_06 default_config (mk_req w0 w1 w2 [] [])\<close>
    by (simp add: pred_R9110_6_2_06_def mk_req_def ver_major_def)
qed

theorem es_request_line_stage_accepts_only_spec_lines:
  assumes \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st = netty_bytes_of_string l @ 13 # 10 # rest\<close> \<open>lf_octet \<notin> set l\<close>
    \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close>
    \<open>netty_fix_leading_crlf variant\<close> \<open>netty_fix_request_line_separators variant\<close> \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close>
    \<open>netty_decode_read_initial variant config st = Netty_decode_falls_through st1 outputs\<close>
  shows \<open>es_request_line_accepted_by_spec l\<close>
proof (cases l)
  case Nil
  with assms show ?thesis
    by (simp add: netty_decode_read_initial_def netty_leading_crlf_rejected_assumed_fix_af_20_def netty_bytes_of_string_def netty_decode_failed_def)
next
  case (Cons x l')
  have hd1: \<open>netty_byte_of_octet x \<noteq> 13\<close> and hd2: \<open>netty_byte_of_octet x \<noteq> 10\<close>
  proof -
    show \<open>netty_byte_of_octet x \<noteq> 13\<close>
      using assms Cons by (auto simp: netty_decode_read_initial_def netty_leading_crlf_rejected_assumed_fix_af_20_def netty_bytes_of_string_def netty_decode_failed_def)
    show \<open>netty_byte_of_octet x \<noteq> 10\<close> using assms(3) Cons es_netty_byte_lf by auto
  qed
  let ?line = \<open>netty_bytes_of_string l\<close>
  have not_af20: \<open>\<not> netty_leading_crlf_rejected_assumed_fix_af_20 variant st\<close>
    using assms(2) Cons hd1 hd2 by (auto simp: netty_leading_crlf_rejected_assumed_fix_af_20_def netty_bytes_of_string_def)
  have ne: \<open>?line \<noteq> []\<close> and h13: \<open>hd ?line \<noteq> 13\<close> and h10: \<open>hd ?line \<noteq> 10\<close> using Cons hd1 hd2 by (auto simp: netty_bytes_of_string_def)
  have no10: \<open>10 \<notin> set ?line\<close>
  proof
    assume \<open>10 \<in> set ?line\<close>
    then obtain c where \<open>c \<in> set l\<close> \<open>netty_byte_of_octet c = 10\<close> by (auto simp: netty_bytes_of_string_def)
    then have \<open>c = lf_octet\<close> using es_netty_byte_lf[of c] by simp
    with \<open>c \<in> set l\<close> assms(3) show False by simp
  qed
  note parse = es_line_parser_parse_clean_line[OF ne h13 h10 no10 assms(4), where rest = rest and strict_exception = strict_exception]
  let ?parsed = \<open>netty_line_parser_parse (netty_ds_line_parser st) True (?line @ 13 # 10 # rest) (Some strict_exception)\<close>
  have skip: \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> using assms(1) .
  show ?thesis
  proof (cases \<open>netty_pr_outcome (netty_lpr_parse ?parsed)\<close>)
    case Netty_parse_incomplete
    with parse show ?thesis by simp
  next
    case (Netty_parse_throws exception)
    with assms not_af20 show ?thesis by (simp add: netty_decode_read_initial_def Let_def netty_decode_failed_def)
  next
    case (Netty_parse_line parsed_line)
    with parse have pl: \<open>parsed_line = ?line\<close> by auto
    show ?thesis
    proof (cases \<open>netty_strict_request_line_shape_assumed_fix_af_21 ?line\<close>)
      case False
      with assms not_af20 Netty_parse_line pl show ?thesis by (simp add: netty_decode_read_initial_def Let_def netty_decode_failed_def)
    next
      case True
      from es_octet_decomposition_of_shape[OF True]
      obtain w0 w1 w2 where
        l: \<open>l = w0 @ [sp_octet] @ w1 @ [sp_octet] @ w2\<close> and ne3: \<open>w0 \<noteq> []\<close> \<open>w1 \<noteq> []\<close> \<open>w2 \<noteq> []\<close> and
        nsp: \<open>\<forall>c \<in> set w0. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> \<open>\<forall>c \<in> set w1. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close>
        \<open>\<forall>c \<in> set w2. \<not> netty_is_sp_lenient (netty_byte_of_octet c)\<close> by blast
      show ?thesis
      proof (cases \<open>netty_split_initial_line netty_is_decoding_request ?line\<close>)
        case (Netty_throws exception)
        with assms not_af20 True Netty_parse_line pl
        show ?thesis by (simp add: netty_decode_read_initial_def Let_def netty_decode_failed_def)
      next
        case (Netty_returns initial_line)
        from es_split_of_shape[OF ne3 nsp] Netty_returns
        have words: \<open>initial_line = (w0, w1, w2)\<close>
          using l by (simp add: netty_is_decoding_request_def)
        show ?thesis
        proof (cases \<open>netty_request_decoder_create_message variant initial_line\<close>)
          case (Netty_throws exception)
          with assms not_af20 True Netty_parse_line pl Netty_returns
          show ?thesis by (simp add: netty_decode_read_initial_def Let_def netty_decode_failed_def)
        next
          case (Netty_returns created_line)
          have created: \<open>netty_request_decoder_create_message variant (w0, w1, w2) = Netty_returns created_line\<close> using Netty_returns words by simp
          note g = es_create_message_accepted_by_spec[OF assms(8,9) created]
          show ?thesis unfolding es_request_line_accepted_by_spec_def
            by (intro exI[of _ w0] exI[of _ w1] exI[of _ w2] conjI) (use l g in simp_all)
        qed
      qed
    qed
  qed
qed

section \<open>5. Completeness: the stage hands over every line the specification accepts\<close>

lemma es_ci_octet_slash: \<open>ci_octet (CHR ''/'') = Octet (CHR ''/'')\<close> by eval

lemma es_ci_octet_dot: \<open>ci_octet (CHR ''.'') = Octet (CHR ''.'')\<close> by eval

lemma es_http_version_shape:
  assumes \<open>v \<in> lang HTTP_version\<close>
  obtains a c where \<open>v = ''HTTP/'' @ [a, CHR 0x2E, c]\<close> \<open>0x30 \<le> octet_code a\<close> \<open>octet_code a \<le> 0x39\<close> \<open>0x30 \<le> octet_code c\<close> \<open>octet_code c \<le> 0x39\<close>
  using assms by (auto simp: HTTP_version_def HTTP_name_def DIGIT_def lang_Octets lang_Octet es_ci_octet_slash es_ci_octet_dot)


lemma es_version_value_of_accepted:
  assumes \<open>v \<in> lang HTTP_version\<close> \<open>\<not> pred_R9110_6_2_06 default_config (mk_req m t v [] [])\<close>
  shows \<open>\<exists>version. netty_http_version_value_of_assumed_fix_af_06 v = Netty_returns version\<close>
proof -
  from es_http_version_shape[OF assms(1)] obtain a c where
    v: \<open>v = ''HTTP/'' @ [a, CHR 0x2E, c]\<close> and a: \<open>0x30 \<le> octet_code a\<close> \<open>octet_code a \<le> 0x39\<close> and c: \<open>0x30 \<le> octet_code c\<close> \<open>octet_code c \<le> 0x39\<close> .
  have major: \<open>octet_code a = 49\<close> using assms(2) a v by (simp add: pred_R9110_6_2_06_def mk_req_def ver_major_def)
  show ?thesis using v a c major
    by (auto simp: netty_http_version_value_of_assumed_fix_af_06_def netty_character_is_digit_def)
qed

lemma es_method_octets_valid_token_chars: \<open>octets_satisfy (\<lambda>c. netty_is_valid_token_char (netty_byte_of_octet c)) method\<close>
  unfolding method_def token_def tchar_def by (simp add: es_visible_octet_def) eval

lemma es_method_value_of_accepted:
  assumes \<open>w \<in> lang method\<close>
  shows \<open>\<exists>m. netty_http_method_value_of w = Netty_returns m\<close>
proof (cases \<open>w \<in> set netty_http_method_constants\<close>)
  case True
  then show ?thesis by (simp add: netty_http_method_value_of_def)
next
  case False
  have valid: \<open>\<forall>c \<in> set w. netty_is_valid_token_char (netty_byte_of_octet c)\<close> using octets_satisfy_lang[OF es_method_octets_valid_token_chars assms] by blast
  have \<open>w \<noteq> []\<close> using assms es_method_nonempty by auto
  with False valid show ?thesis
    by (auto simp: netty_http_method_value_of_def netty_http_method_new_def netty_validate_char_sequence_token_def netty_first_index_def)
qed

lemma es_create_message_of_accepted:
  assumes \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close> \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close>
    \<open>\<not> pred_R9110_6_2_06 default_config (mk_req m t v [] [])\<close>
  shows \<open>\<exists>r. netty_request_decoder_create_message variant (m, t, v) = Netty_returns r\<close>
proof -
  from es_version_value_of_accepted[OF assms(5,6)]
  obtain version where ver: \<open>netty_http_version_value_of_assumed_fix_af_06 v = Netty_returns version\<close> by blast
  from es_method_value_of_accepted[OF assms(3)] obtain meth where meth: \<open>netty_http_method_value_of m = Netty_returns meth\<close> by blast
  have nz: \<open>t \<noteq> []\<close> using assms(4) es_request_target_nonempty by auto
  have safe: \<open>netty_is_encoding_safe_start_line_token t\<close>
  proof -
    have \<open>\<forall>c \<in> set t. es_visible_octet c\<close> using octets_satisfy_lang[OF es_request_target_octets_visible assms(4)] by blast
    then show ?thesis by (auto simp: netty_is_encoding_safe_start_line_token_def list_all_iff es_visible_octet_def)
  qed
  have uri: \<open>netty_check_request_target_assumed_fix_af_03 t = Netty_returns ()\<close> using assms(4) by (simp add: netty_check_request_target_assumed_fix_af_03_def netty_octets_match_iff)
  show ?thesis using assms(1,2) ver meth safe uri
    by (simp add: netty_request_decoder_create_message_def netty_create_message_def netty_http_version_value_of_def netty_bind_def netty_validate_request_line_tokens_def)
qed

subsection \<open>The line parser returns a line that fits\<close>

lemma es_header_parser_parse_crlf_line_exact:
  assumes \<open>10 \<notin> set (line :: int list)\<close> \<open>length line \<le> netty_hp_max_length parser - netty_hp_size parser\<close>
  shows \<open>netty_pr_outcome (netty_header_parser_parse new_exception parser (line @ 13 # 10 # rest) strict_crlf_check) = Netty_parse_line line\<close>
proof -
  let ?remaining_size = \<open>netty_hp_max_length parser - netty_hp_size parser\<close>
  have in_window: \<open>Suc (length line) < min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close> using assms(2) by simp
  have fits: \<open>line \<noteq> [] \<Longrightarrow> \<not> netty_hp_max_length parser < netty_hp_size parser + length line\<close>
  proof -
    assume \<open>line \<noteq> []\<close>
    then have \<open>0 < length line\<close> by simp
    with assms(2) show ?thesis by arith
  qed
  show ?thesis
    using es_buffer_index_of_line_feed[OF assms(1), of rest \<open>min (?remaining_size + 2) (length (line @ 13 # 10 # rest))\<close>] in_window assms(2) fits
    by (cases \<open>line = []\<close>) (simp_all add: netty_header_parser_parse_def Let_def)
qed

lemma es_visible_octet_not_iso_control: \<open>es_visible_octet c \<Longrightarrow> \<not> netty_character_is_iso_control (netty_byte_of_octet c mod 256)\<close>
proof -
  have \<open>\<forall>c::octet. es_visible_octet c \<longrightarrow> \<not> netty_character_is_iso_control (netty_byte_of_octet c mod 256)\<close> by eval
  then show \<open>es_visible_octet c \<Longrightarrow> ?thesis\<close> by blast
qed

lemma es_line_parser_parse_exact:
  assumes \<open>line \<noteq> []\<close> \<open>hd line \<noteq> 13\<close> \<open>hd line \<noteq> 10\<close> \<open>10 \<notin> set line\<close> \<open>\<not> netty_character_is_iso_control (hd line mod 256)\<close>
    \<open>length line \<le> netty_hp_max_length parser\<close>
  shows \<open>netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse parser True (line @ 13 # 10 # rest) (Some strict_exception))) = Netty_parse_line line\<close>
proof -
  obtain first_byte later where line: \<open>line = first_byte # later\<close> using assms(1) by (cases line) auto
  have first: \<open>netty_for_each_byte netty_find_non_crlf (first_byte # later @ 13 # 10 # rest) (min (netty_hp_max_length parser) (length (first_byte # later @ 13 # 10 # rest))) = Some 0\<close>
    using assms line by (intro es_for_each_byte_first_non_crlf) auto
  have parse: \<open>netty_line_parser_parse parser True (line @ 13 # 10 # rest) (Some strict_exception) =
      \<lparr> netty_lpr_parse = netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) (line @ 13 # 10 # rest) (Some strict_exception),
        netty_lpr_skipping = False \<rparr>\<close>
    using assms(5) first line
    by (simp add: netty_line_parser_parse_def netty_line_parser_skip_line_chars_def Let_def netty_header_parser_reset_def)
  show ?thesis
    using es_header_parser_parse_crlf_line_exact[OF assms(4), where parser = \<open>netty_header_parser_reset parser\<close> and new_exception = netty_line_parser_new_exception and rest = rest
      and strict_crlf_check = \<open>Some strict_exception\<close>] assms(6) parse
    by (simp add: netty_header_parser_reset_def)
qed


subsection \<open>Completeness of the request-line stage\<close>

lemma es_version_octets_visible: \<open>octets_satisfy es_visible_octet HTTP_version\<close>
  unfolding HTTP_version_def by (simp add: es_visible_octet_def) eval

lemma es_visible_octet_not_crlf: \<open>es_visible_octet c \<Longrightarrow> netty_byte_of_octet c \<noteq> 13 \<and> netty_byte_of_octet c \<noteq> 10\<close>
proof -
  have \<open>\<forall>c::octet. es_visible_octet c \<longrightarrow> netty_byte_of_octet c \<noteq> 13 \<and> netty_byte_of_octet c \<noteq> 10\<close> by eval
  then show \<open>es_visible_octet c \<Longrightarrow> ?thesis\<close> by blast
qed

lemma es_visible_word_shape_bytes:
  assumes \<open>es_visible_word w\<close>
  shows \<open>32 \<notin> set (netty_bytes_of_string w)\<close> \<open>\<forall>x \<in> set (netty_bytes_of_string w). \<not> netty_is_sp_lenient x\<close>
proof -
  have sp: \<open>netty_is_sp_lenient 32\<close> by eval
  show \<open>\<forall>x \<in> set (netty_bytes_of_string w). \<not> netty_is_sp_lenient x\<close>
  proof
    fix x assume \<open>x \<in> set (netty_bytes_of_string w)\<close>
    then obtain c where c: \<open>c \<in> set w\<close> \<open>x = netty_byte_of_octet c\<close> by (auto simp: netty_bytes_of_string_def)
    then show \<open>\<not> netty_is_sp_lenient x\<close> using assms es_visible_byte_facts(1) by (auto simp: es_visible_word_def)
  qed
  then show \<open>32 \<notin> set (netty_bytes_of_string w)\<close> using sp by auto
qed

theorem es_request_line_stage_accepts_spec_lines:
  assumes \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st = netty_bytes_of_string l @ 13 # 10 # rest\<close>
    \<open>length l \<le> netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close>
    \<open>netty_fix_leading_crlf variant\<close> \<open>netty_fix_request_line_separators variant\<close> \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close>
    \<open>es_request_line_accepted_by_spec l\<close>
  shows \<open>\<exists>st1 outputs. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 outputs\<close>
proof -
  from assms(9) obtain m t v where
    l: \<open>l = m @ [sp_octet] @ t @ [sp_octet] @ v\<close> and m: \<open>m \<in> lang method\<close> and t: \<open>t \<in> lang request_target\<close> and v: \<open>v \<in> lang HTTP_version\<close> and
    pred: \<open>\<not> pred_R9110_6_2_06 default_config (mk_req m t v [] [])\<close>
    unfolding es_request_line_accepted_by_spec_def by blast
  have vm: \<open>es_visible_word m\<close> and vt: \<open>es_visible_word t\<close>
    using es_method_and_target_visible[OF m t] m t es_method_nonempty es_request_target_nonempty by auto
  have vv: \<open>es_visible_word v\<close>
    using octets_satisfy_lang[OF es_version_octets_visible v] es_http_version_shape[OF v] by (auto simp: es_visible_word_def)
  have no_lf: \<open>lf_octet \<notin> set l\<close> unfolding l by (rule request_line_contains_no_lf[OF m t v])
  obtain c0 m' where m0: \<open>m = c0 # m'\<close> using vm by (cases m) (auto simp: es_visible_word_def)
  have c0: \<open>es_visible_octet c0\<close> using vm m0 by (simp add: es_visible_word_def)
  let ?line = \<open>netty_bytes_of_string l\<close>
  have l_cons: \<open>l = c0 # (m' @ [sp_octet] @ t @ [sp_octet] @ v)\<close> using l m0 by simp
  have ne: \<open>?line \<noteq> []\<close> and hd_line: \<open>hd ?line = netty_byte_of_octet c0\<close> using l_cons by (simp_all add: netty_bytes_of_string_def)
  have h13: \<open>hd ?line \<noteq> 13\<close> and h10: \<open>hd ?line \<noteq> 10\<close> using hd_line es_visible_octet_not_crlf[OF c0] by simp_all
  have no10: \<open>10 \<notin> set ?line\<close>
  proof
    assume \<open>10 \<in> set ?line\<close>
    then obtain c where \<open>c \<in> set l\<close> \<open>netty_byte_of_octet c = 10\<close> by (auto simp: netty_bytes_of_string_def)
    then have \<open>c = lf_octet\<close> using es_netty_byte_lf[of c] by simp
    with \<open>c \<in> set l\<close> no_lf show False by simp
  qed
  have not_af20: \<open>\<not> netty_leading_crlf_rejected_assumed_fix_af_20 variant st\<close>
    using assms(2) ne h13 h10 by (cases \<open>?line\<close>) (auto simp: netty_leading_crlf_rejected_assumed_fix_af_20_def)
  have parse: \<open>netty_pr_outcome (netty_lpr_parse (netty_line_parser_parse (netty_ds_line_parser st) True (?line @ 13 # 10 # rest) (Some strict_exception))) = Netty_parse_line ?line\<close>
  proof (rule es_line_parser_parse_exact[OF ne h13 h10 no10])
    show \<open>\<not> netty_character_is_iso_control (hd ?line mod 256)\<close> using es_visible_octet_not_iso_control[OF c0] hd_line by simp
    show \<open>length ?line \<le> netty_hp_max_length (netty_ds_line_parser st)\<close> using assms(3) by (simp add: netty_bytes_of_string_def)
  qed
  have shape: \<open>netty_strict_request_line_shape_assumed_fix_af_21 ?line\<close>
  proof -
    have \<open>?line = netty_bytes_of_string m @ 32 # netty_bytes_of_string t @ 32 # netty_bytes_of_string v\<close>
      by (simp add: l netty_bytes_of_string_def es_netty_byte_sp_value)
    moreover have \<open>netty_strict_request_line_shape_assumed_fix_af_21 (netty_bytes_of_string m @ 32 # netty_bytes_of_string t @ 32 # netty_bytes_of_string v)\<close>
      using es_visible_word_shape_bytes[OF vm] es_visible_word_shape_bytes[OF vt] es_visible_word_shape_bytes[OF vv] vm vt vv
      by (intro es_af21_shape_of_decomposition) (auto simp: es_visible_word_def netty_bytes_of_string_def)
    ultimately show ?thesis by simp
  qed
  have split: \<open>netty_split_initial_line netty_is_decoding_request ?line = Netty_returns (m, t, v)\<close>
    using es_split_three_visible_words[OF vm vt vv] by (simp add: l netty_is_decoding_request_def)
  from es_create_message_of_accepted[OF assms(7,8) m t v pred]
  obtain r where created: \<open>netty_request_decoder_create_message variant (m, t, v) = Netty_returns r\<close> by blast
  show ?thesis
    using assms(1,2,4,6) not_af20 parse shape split created
    by (simp add: netty_decode_read_initial_def Let_def)
qed

section \<open>6. Agreement\<close>

theorem es_request_line_agreement:
  assumes \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st = netty_bytes_of_string l @ 13 # 10 # rest\<close> \<open>lf_octet \<notin> set l\<close>
    \<open>length l \<le> netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close>
    \<open>netty_fix_leading_crlf variant\<close> \<open>netty_fix_request_line_separators variant\<close> \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close>
  shows \<open>(\<exists>st1 outputs. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 outputs) \<longleftrightarrow> es_request_line_accepted_by_spec l\<close>
proof
  assume \<open>\<exists>st1 outputs. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 outputs\<close>
  then obtain st1 outputs where \<open>netty_decode_read_initial variant config st = Netty_decode_falls_through st1 outputs\<close> by blast
  then show \<open>es_request_line_accepted_by_spec l\<close>
    using es_request_line_stage_accepts_only_spec_lines[OF assms(1,2,3,5,6,7,8,9,10)] by blast
next
  assume \<open>es_request_line_accepted_by_spec l\<close>
  then show \<open>\<exists>st1 outputs. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 outputs\<close>
    by (rule es_request_line_stage_accepts_spec_lines[OF assms(1,2,4,6,7,8,9,10)])
qed

theorem es_request_line_outside_grammar_rejected:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>raw = l @ [cr_octet] @ [lf_octet] @ rest_octets\<close> \<open>lf_octet \<notin> set l\<close> \<open>\<not> es_request_line_in_grammar l\<close>
    \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st = netty_bytes_of_string l @ 13 # 10 # netty_bytes_of_string rest_octets\<close>
    \<open>length l \<le> netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>0 < netty_hp_max_length (netty_ds_line_parser st)\<close> \<open>netty_default_strict_crlf_check config = Some strict_exception\<close>
    \<open>netty_fix_leading_crlf variant\<close> \<open>netty_fix_request_line_separators variant\<close> \<open>netty_fix_http_version variant\<close> \<open>netty_fix_request_target variant\<close>
  shows \<open>stream_malformed cfg sel raw\<close> \<open>\<exists>st1 outputs. netty_decode_read_initial variant config st = Netty_decode_done st1 outputs\<close>
proof -
  show \<open>stream_malformed cfg sel raw\<close> by (rule request_line_outside_grammar_stream_malformed[OF assms(1-4)])
  have \<open>\<not> es_request_line_accepted_by_spec l\<close> using assms(4) es_request_line_accepted_in_grammar by blast
  then have \<open>\<not> (\<exists>st1 outputs. netty_decode_read_initial variant config st = Netty_decode_falls_through st1 outputs)\<close>
    using es_request_line_agreement[OF assms(5) assms(6) assms(3) assms(7-13)] by blast
  then show \<open>\<exists>st1 outputs. netty_decode_read_initial variant config st = Netty_decode_done st1 outputs\<close>
    by (cases \<open>netty_decode_read_initial variant config st\<close>) auto
qed

end
