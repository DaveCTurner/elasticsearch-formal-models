theory Framing_Stage
  imports Header_Finish
begin

section \<open>Framing selection: what readHeaders decides from the Content-Length and Transfer-Encoding fields\<close>

text \<open>
  Overview, top-down. After the header section @{const netty_read_headers_finish} has chosen the body framing. @{text framing_sound} says,
  for ES's configuration and the AF-07 fix, in terms of the (unchanged) header list @{text H} with @{text CLs} its Content-Length and @{text TEs}
  its Transfer-Encoding field values:
  \<^enum> Content-Length: with no field the content length is @{text \<open>-1\<close>}; with a field there is exactly one, it is all digits, and the content
    length is its @{verbatim \<open>Long.parseLong\<close>} value (Section 1; RFC 9112 section 6.3 rule 5, 6.3 rule 3 for the digit-only syntax).
  \<^enum> Transfer-Encoding: with a field the next state is READ_CHUNK_SIZE, the request is HTTP/1.1, has no Content-Length, some member is
    @{verbatim \<open>chunked\<close>}, @{verbatim \<open>chunked\<close>} occurs once and last, and no member has the coding name @{verbatim \<open>chunked\<close>} with parameters (AF-31)
    (Section 2; RFC 9112 section 6.1, 6.3 rules 3 and 4, 7.1).
  \<^enum> Without a Transfer-Encoding field the state is READ_FIXED_LENGTH_CONTENT when the content length is not negative, otherwise READ_VARIABLE_LENGTH_CONTENT
    (Section 2).
  The CONNECT rule (AF-26, Section 3) says a CONNECT request has no Transfer-Encoding and content length at most 0.
\<close>

section \<open>1. The Content-Length step\<close>

lemma foldl_digits_nonneg: \<open>0 \<le> (a::int) \<Longrightarrow> 0 \<le> foldl (\<lambda>acc c. acc * 10 + int (octet_code c - 48)) a ds\<close>
  by (induction ds arbitrary: a) (auto intro: add_nonneg_nonneg)

lemma parse_long_digits_nonneg:
  \<open>netty_parse_long_digits ds False = Netty_returns v \<Longrightarrow> 0 \<le> v\<close>
  unfolding netty_parse_long_digits_def Let_def
  using foldl_digits_nonneg[of 0 ds] by (auto split: if_splits)

lemma long_parse_long_digits_nonneg:
  assumes \<open>list_all netty_character_is_digit s\<close> \<open>netty_long_parse_long s = Netty_returns v\<close>
  shows \<open>0 \<le> v\<close>
proof (cases s)
  case Nil with assms show ?thesis by (simp add: netty_long_parse_long_def netty_parse_long_digits_def)
next
  case (Cons c cs)
  with assms(1) have \<open>c \<noteq> CHR 0x2D\<close> \<open>c \<noteq> CHR 0x2B\<close> by (auto simp: netty_character_is_digit_def octet_code_def)
  with assms(2) Cons have \<open>netty_parse_long_digits s False = Netty_returns v\<close> by (simp add: netty_long_parse_long_def)
  from parse_long_digits_nonneg[OF this] show ?thesis .
qed

theorem content_length_step_value:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_fix_websocket_content_length fixes\<close>
    \<open>netty_read_headers_content_length fixes config st = Netty_st_ok st1\<close>
  shows \<open>soundness_finish_same st st1 \<and>
    (let CLs = netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length in
     (CLs = [] \<and> netty_ds_content_length st1 = - 1) \<or>
     (\<exists>f. CLs = [f] \<and> list_all netty_character_is_digit f \<and> netty_long_parse_long f = Netty_returns (netty_ds_content_length st1) \<and>
          0 \<le> netty_ds_content_length st1))\<close>
proof -
  have fs: \<open>soundness_finish_same st st1\<close> by (rule content_length_step_same[OF assms(1,3)])
  show ?thesis
  proof (cases \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = []\<close>)
    case True
    have r: \<open>netty_read_headers_content_length fixes config st = Netty_st_ok (st\<lparr> netty_ds_content_length := - 1 \<rparr>)\<close>
      using True assms(2)
      by (simp add: netty_read_headers_content_length_def Let_def netty_get_web_socket_content_length_in_def
          netty_get_web_socket_content_length_assumed_fix_af_07_def)
    from assms(3) r have \<open>st1 = st\<lparr> netty_ds_content_length := - 1 \<rparr>\<close> by simp
    then show ?thesis using fs True by (simp add: Let_def)
  next
    case False
    define F where \<open>F = netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length\<close>
    have F: \<open>F \<noteq> []\<close> using False unfolding F_def by simp
    from F obtain cl where nr: \<open>netty_normalize_and_get_content_length F False = Netty_returns cl\<close>
      using assms(1,3) by (cases \<open>netty_normalize_and_get_content_length F False\<close>)
        (auto simp: netty_read_headers_content_length_def Let_def F_def[symmetric])
    from content_length_single_no_rewrite[OF F this]
    obtain f where f: \<open>F = [f]\<close>
      by (cases F; cases \<open>tl F\<close>) auto
    from nr f have p: \<open>netty_content_length_value_parse f = Netty_returns cl\<close> \<open>CHR 0x2C \<notin> set f\<close>
      by (auto simp: netty_normalize_and_get_content_length_def Let_def split: if_splits)
    from content_length_parse_digits[OF p(1)] have d: \<open>list_all netty_character_is_digit f\<close> \<open>netty_long_parse_long f = Netty_returns cl\<close> by blast+
    have \<open>netty_ds_content_length st1 = cl\<close>
    proof -
      from content_length_single_no_rewrite[OF F nr] f
      have \<open>netty_is_length_equal (netty_string_trim f) cl\<close> by simp
      then have r: \<open>netty_read_headers_content_length fixes config st = Netty_st_ok (st\<lparr> netty_ds_content_length := cl \<rparr>)\<close>
        using F nr f assms(1) by (simp add: netty_read_headers_content_length_def Let_def F_def[symmetric])
      from assms(3) this have \<open>st1 = st\<lparr> netty_ds_content_length := cl \<rparr>\<close> by simp
      then show ?thesis by simp
    qed
    then show ?thesis using fs f d long_parse_long_digits_nonneg[OF d] unfolding F_def[symmetric] by (auto simp: Let_def)
  qed
qed

section \<open>2. The Transfer-Encoding step and the choice of the body state\<close>

definition soundness_is_http_1_1 :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>soundness_is_http_1_1 st =
    (case netty_ds_message st of
       Some m \<Rightarrow> netty_hv_identity (netty_rl_version (netty_req_line m)) = Netty_http_1_1_constant
     | None \<Rightarrow> False)\<close>

theorem transfer_encoding_step_value:
  assumes \<open>netty_config_use_rfc9112_transfer_encoding config\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>netty_read_headers_transfer_encoding fixes config st = Netty_st_ok st1\<close>
  shows \<open>soundness_finish_same st st1 \<and>
    (let H = netty_ds_headers st;
         TEs = netty_headers_get_all H netty_header_name_transfer_encoding;
         CLs = netty_headers_get_all H netty_header_name_content_length in
     (TEs = [] \<and> netty_ds_content_length st1 = netty_ds_content_length st \<and> (if 0 \<le> netty_ds_content_length st then netty_ds_state st1 = Netty_read_fixed_length_content
                      else netty_ds_state st1 = Netty_read_variable_length_content)) \<or>
     (TEs \<noteq> [] \<and> soundness_is_http_1_1 st \<and> CLs = [] \<and> netty_ds_state st1 = Netty_read_chunk_size \<and>
      netty_is_transfer_encoding_chunked_in fixes H \<and> netty_is_last_transfer_encoding_chunked_in fixes TEs = Netty_returns True \<and>
      \<not> netty_te_has_chunked_parameters fixes TEs))\<close>
proof -
  have fs: \<open>soundness_finish_same st st1\<close> by (rule transfer_encoding_step_same[OF assms(1,3)])
  note a = assms(3)[unfolded netty_read_headers_transfer_encoding_def Let_def]
  show ?thesis
  proof (cases \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding = []\<close>)
    case True
    then have nte: \<open>\<not> netty_headers_contains (netty_ds_headers st) netty_header_name_transfer_encoding\<close>
      by (simp add: netty_headers_contains_def)
    have nc: \<open>\<not> netty_is_transfer_encoding_chunked_in fixes (netty_ds_headers st)\<close> using True by (simp add: netty_is_transfer_encoding_chunked_in_def)
    have nt: \<open>\<not> netty_te_has_chunked_parameters fixes []\<close> by (simp add: netty_te_has_chunked_parameters_def)
    show ?thesis
    proof (cases \<open>0 \<le> netty_ds_content_length st\<close>)
      case True2: True
      from a nte nc True True2 have \<open>st1 = st\<lparr> netty_ds_state := Netty_read_fixed_length_content \<rparr>\<close>
        by (simp add: netty_te_has_chunked_parameters_def)
      then show ?thesis using fs True True2 by (simp add: Let_def)
    next
      case False2: False
      from a nte nc True False2 have \<open>st1 = st\<lparr> netty_ds_state := Netty_read_variable_length_content \<rparr>\<close>
        by (simp add: netty_te_has_chunked_parameters_def)
      then show ?thesis using fs True False2 by (simp add: Let_def)
    qed
  next
    case False
    then have te: \<open>netty_headers_contains (netty_ds_headers st) netty_header_name_transfer_encoding\<close> by (simp add: netty_headers_contains_def)
    from a te assms(1,2) have h11: \<open>soundness_is_http_1_1 st\<close>
      by (cases \<open>soundness_is_http_1_1 st\<close>)
         (auto simp: soundness_is_http_1_1_def netty_te_has_chunked_parameters_def netty_is_decoding_request_def split: if_splits)
    from a te assms(1,2) h11 have np: \<open>\<not> netty_te_has_chunked_parameters fixes (netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding)\<close>
      by (auto simp: soundness_is_http_1_1_def split: if_splits)
    from a te assms(1,2) h11 np have ch: \<open>netty_is_transfer_encoding_chunked_in fixes (netty_ds_headers st)\<close>
      by (auto simp: soundness_is_http_1_1_def netty_is_decoding_request_def split: if_splits)
    then obtain lc where lc: \<open>netty_is_last_transfer_encoding_chunked_in fixes (netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding) = Netty_returns lc\<close>
      using a te assms(1,2) h11 np
      by (cases \<open>netty_is_last_transfer_encoding_chunked_in fixes (netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding)\<close>)
         (auto simp: soundness_is_http_1_1_def netty_st_bind_def split: if_splits)
    have lcT: \<open>lc\<close>
      using a te assms(1,2) h11 np ch lc by (auto simp: soundness_is_http_1_1_def netty_st_bind_def split: if_splits)
    have cl0: \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = []\<close>
      using a te assms(1,2) h11 np ch lc lcT
      by (auto simp: soundness_is_http_1_1_def netty_st_bind_def netty_handle_transfer_encoding_chunked_with_content_length_def
          netty_clear_content_length_def split: if_splits)
    have \<open>netty_ds_state st1 = Netty_read_chunk_size\<close>
      using a te assms(1,2) h11 np ch lc lcT cl0 by (auto simp add: soundness_is_http_1_1_def netty_st_bind_def netty_is_decoding_request_def split: if_splits)
    then show ?thesis using fs False h11 cl0 np ch lc lcT by (simp add: Let_def)
  qed
qed

section \<open>3. The whole finish step\<close>

definition soundness_framing_decision :: \<open>netty_assumed_fixes \<Rightarrow> netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>soundness_framing_decision fixes st1 =
    (let H = netty_ds_headers st1;
         TEs = netty_headers_get_all H netty_header_name_transfer_encoding;
         CLs = netty_headers_get_all H netty_header_name_content_length in
     ((CLs = [] \<and> netty_ds_content_length st1 = - 1) \<or>
      (\<exists>f. CLs = [f] \<and> list_all netty_character_is_digit f \<and> netty_long_parse_long f = Netty_returns (netty_ds_content_length st1) \<and>
           0 \<le> netty_ds_content_length st1) \<or> TEs \<noteq> []) \<and>
     ((TEs = [] \<and> (if 0 \<le> netty_ds_content_length st1 then netty_ds_state st1 = Netty_read_fixed_length_content
                      else netty_ds_state st1 = Netty_read_variable_length_content)) \<or>
      (TEs \<noteq> [] \<and> soundness_is_http_1_1 st1 \<and> CLs = [] \<and> netty_ds_state st1 = Netty_read_chunk_size \<and>
       netty_is_transfer_encoding_chunked_in fixes H \<and> netty_is_last_transfer_encoding_chunked_in fixes TEs = Netty_returns True \<and>
       \<not> netty_te_has_chunked_parameters fixes TEs)) \<and>
     (case netty_ds_message st1 of
        Some m \<Rightarrow> netty_rl_method (netty_req_line m) = ''CONNECT'' \<longrightarrow> TEs = [] \<and> netty_ds_content_length st1 \<le> 0
      | None \<Rightarrow> True))\<close>

theorem framing_sound:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>netty_fix_websocket_content_length fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close> \<open>netty_fix_connect_with_body fixes\<close>
    \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_read_headers_finish fixes config st = Netty_st_ok st1\<close>
  shows \<open>\<exists>fs. list_all2 parses_field_line acc fs \<and> netty_ds_headers st1 = soundness_header_stage_headers fs \<and> netty_ds_message st1 \<noteq> None \<and>
      netty_ds_buffer st1 = netty_ds_buffer st \<and>
    soundness_framing_decision fixes st1\<close>
proof -
  from finish_sound[OF assms(1,2,6,7)] obtain fs where fs: \<open>list_all2 parses_field_line acc fs\<close> \<open>netty_ds_headers st1 = soundness_header_stage_headers fs\<close>
    \<open>netty_ds_message st1 \<noteq> None\<close> \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close> by blast
  from assms(7) obtain s0 where p: \<open>netty_add_pending_header st = Netty_st_ok s0\<close>
    by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  define s0' where \<open>s0' = s0\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  from assms(7) p obtain s2 where c: \<open>netty_read_headers_content_length fixes config s0' = Netty_st_ok s2\<close>
    by (cases \<open>netty_read_headers_content_length fixes config s0'\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms(7) p c obtain s3 where t: \<open>netty_read_headers_transfer_encoding fixes config s2 = Netty_st_ok s3\<close>
    by (cases \<open>netty_read_headers_transfer_encoding fixes config s2\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms(7) p c t have k: \<open>netty_check_connect_without_body_assumed_fix_af_26 fixes s3 = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  have st1: \<open>st1 = s3\<close> by (rule connect_step_same[OF k])
  from content_length_step_value[OF assms(1,3) c] have cv: \<open>soundness_finish_same s0' s2\<close>
    \<open>(let CLs = netty_headers_get_all (netty_ds_headers s0') netty_header_name_content_length in
       (CLs = [] \<and> netty_ds_content_length s2 = - 1) \<or>
       (\<exists>f. CLs = [f] \<and> list_all netty_character_is_digit f \<and> netty_long_parse_long f = Netty_returns (netty_ds_content_length s2) \<and>
            0 \<le> netty_ds_content_length s2))\<close> by blast+
  from transfer_encoding_step_value[OF assms(2,4) t]
  have tv: \<open>soundness_finish_same s2 s3\<close> by blast+
  note tv2 = transfer_encoding_step_value[OF assms(2,4) t]
  have m3: \<open>netty_ds_message s3 = netty_ds_message s0'\<close> using cv(1) tv(1) by (simp add: soundness_finish_same_def)
  have h3: \<open>netty_ds_headers s3 = netty_ds_headers s0'\<close> using m3 by (simp add: netty_ds_headers_def)
  have h2: \<open>netty_ds_headers s2 = netty_ds_headers s0'\<close> using cv(1) by (simp add: soundness_finish_same_def netty_ds_headers_def)
  have hv: \<open>soundness_is_http_1_1 s2 = soundness_is_http_1_1 s3\<close> using tv(1) by (simp add: soundness_finish_same_def soundness_is_http_1_1_def)
  from k have kc: \<open>\<not> (netty_fix_connect_with_body fixes \<and> (case netty_ds_message s3 of Some m \<Rightarrow> netty_rl_method (netty_req_line m) = ''CONNECT'' | None \<Rightarrow> False)
      \<and> (netty_headers_contains (netty_ds_headers s3) netty_header_name_transfer_encoding \<or> netty_ds_content_length s3 > 0))\<close>
    by (auto simp: netty_check_connect_without_body_assumed_fix_af_26_def split: option.splits if_splits)
  have HS: \<open>netty_ds_headers st1 = netty_ds_headers s0'\<close> using st1 h3 by simp
  have tc: \<open>(netty_headers_get_all (netty_ds_headers s0') netty_header_name_transfer_encoding = [] \<and> netty_ds_content_length s3 = netty_ds_content_length s2 \<and>
       (if 0 \<le> netty_ds_content_length s2 then netty_ds_state s3 = Netty_read_fixed_length_content else netty_ds_state s3 = Netty_read_variable_length_content)) \<or>
     (netty_headers_get_all (netty_ds_headers s0') netty_header_name_transfer_encoding \<noteq> [] \<and> soundness_is_http_1_1 s2 \<and>
      netty_headers_get_all (netty_ds_headers s0') netty_header_name_content_length = [] \<and> netty_ds_state s3 = Netty_read_chunk_size \<and>
      netty_is_transfer_encoding_chunked_in fixes (netty_ds_headers s0') \<and>
      netty_is_last_transfer_encoding_chunked_in fixes (netty_headers_get_all (netty_ds_headers s0') netty_header_name_transfer_encoding) = Netty_returns True \<and>
      \<not> netty_te_has_chunked_parameters fixes (netty_headers_get_all (netty_ds_headers s0') netty_header_name_transfer_encoding))\<close>
    using tv2 h2 by (simp add: Let_def)
  have cs: \<open>(netty_headers_get_all (netty_ds_headers s0') netty_header_name_content_length = [] \<and> netty_ds_content_length s2 = - 1) \<or>
       (\<exists>f. netty_headers_get_all (netty_ds_headers s0') netty_header_name_content_length = [f] \<and> list_all netty_character_is_digit f \<and>
          netty_long_parse_long f = Netty_returns (netty_ds_content_length s2) \<and> 0 \<le> netty_ds_content_length s2)\<close>
    using cv(2) by (simp add: Let_def)
  have kc2: \<open>(case netty_ds_message st1 of Some m \<Rightarrow> netty_rl_method (netty_req_line m) = ''CONNECT'' \<longrightarrow>
        netty_headers_get_all (netty_ds_headers s0') netty_header_name_transfer_encoding = [] \<and> netty_ds_content_length s3 \<le> 0 | None \<Rightarrow> True)\<close>
    using kc assms(5) st1 HS by (cases \<open>netty_ds_message st1\<close>) (auto simp: netty_headers_contains_def)
  have \<open>netty_ds_state st1 = netty_ds_state s3\<close> \<open>netty_ds_content_length st1 = netty_ds_content_length s3\<close> \<open>soundness_is_http_1_1 st1 = soundness_is_http_1_1 s3\<close>
    using st1 by simp_all
  then show ?thesis
    using fs HS tc cs kc2 hv st1 by (auto simp: Let_def soundness_framing_decision_def)
qed

end
