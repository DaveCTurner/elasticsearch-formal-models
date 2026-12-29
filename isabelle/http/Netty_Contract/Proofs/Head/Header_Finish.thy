theory Header_Finish
  imports Header_Loop
begin

section \<open>The end of readHeaders: the headers handed on are the field lines of the profile\<close>

text \<open>
  Overview. At the empty line @{const netty_read_headers_finish} adds the pending header, reads Content-Length and Transfer-Encoding
  and checks CONNECT (AF-26). With ES's configuration none of these steps edits the message (Section 1: the Content-Length field is only
  rewritten when there are several, or when it is not textually the parsed number; Transfer-Encoding with Content-Length is rejected since
  @{const netty_config_use_rfc9112_transfer_encoding}). So the message that is emitted has the headers of the folded lines (Section 2, @{text finish_sound}).
  What the steps decide (content length, chunked, next state) is the subject of the framing theory.
\<close>

section \<open>1. The steps do not edit the message\<close>

definition soundness_finish_same :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>soundness_finish_same st st1 \<longleftrightarrow> netty_ds_message st1 = netty_ds_message st \<and> netty_ds_buffer st1 = netty_ds_buffer st\<close>

lemma digits_trim_id:
  assumes \<open>list_all netty_character_is_digit s\<close>
  shows \<open>netty_string_trim s = s\<close>
proof -
  have h: \<open>\<forall>c \<in> set s. \<not> octet_code c \<le> 32\<close> using assms by (auto simp: list_all_iff netty_character_is_digit_def)
  show ?thesis unfolding netty_string_trim_def Let_def
  proof -
    have a: \<open>dropWhile (\<lambda>c. octet_code c \<le> 32) s = s\<close> using h by (simp add: dropWhile_eq_self_iff)
    have b: \<open>dropWhile (\<lambda>c. octet_code c \<le> 32) (rev s) = rev s\<close> using h by (cases s rule: rev_cases) (simp_all add: dropWhile_eq_self_iff)
    show \<open>rev (dropWhile (\<lambda>c. octet_code c \<le> 32) (rev (dropWhile (\<lambda>c. octet_code c \<le> 32) s))) = s\<close> using a b by simp
  qed
qed

lemma content_length_parse_digits:
  assumes \<open>netty_content_length_value_parse s = Netty_returns v\<close>
  shows \<open>list_all netty_character_is_digit s \<and> netty_long_parse_long s = Netty_returns v\<close>
proof -
  from assms have ne: \<open>s \<noteq> []\<close> and dig: \<open>netty_character_is_digit (hd s)\<close>
    by (auto simp: netty_content_length_value_parse_def split: if_splits)
  then obtain c cs where s: \<open>s = c # cs\<close> by (cases s) auto
  from dig s have c: \<open>c \<noteq> CHR 0x2D\<close> \<open>c \<noteq> CHR 0x2B\<close> by (auto simp: netty_character_is_digit_def octet_code_def)
  from assms obtain r where pl: \<open>netty_long_parse_long s = Netty_returns r\<close> and rv: \<open>r = v\<close>
    by (auto simp: netty_content_length_value_parse_def split: if_splits netty_result.splits)
  from pl s c have \<open>netty_parse_long_digits s False = Netty_returns r\<close> by (simp add: netty_long_parse_long_def)
  then have \<open>list_all netty_character_is_digit s\<close> by (auto simp: netty_parse_long_digits_def split: if_splits)
  then show ?thesis using pl rv by simp
qed

lemma content_length_single_no_rewrite:
  assumes \<open>fs \<noteq> []\<close> \<open>netty_normalize_and_get_content_length fs False = Netty_returns cl\<close>
  shows \<open>length fs = 1 \<and> netty_is_length_equal (netty_string_trim (hd fs)) cl\<close>
proof -
  from assms obtain f where f: \<open>fs = f # []\<close> and nc: \<open>CHR 0x2C \<notin> set f\<close>
    by (cases fs; cases \<open>tl fs\<close>) (auto simp: netty_normalize_and_get_content_length_def Let_def split: if_splits)
  with assms have p: \<open>netty_content_length_value_parse f = Netty_returns cl\<close>
    by (simp add: netty_normalize_and_get_content_length_def Let_def)
  from content_length_parse_digits[OF p] have d: \<open>list_all netty_character_is_digit f\<close> and pl: \<open>netty_long_parse_long f = Netty_returns cl\<close> by blast+
  show ?thesis using f digits_trim_id[OF d] pl by (simp add: netty_is_length_equal_def)
qed

lemma content_length_step_same:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_read_headers_content_length fixes config st = Netty_st_ok st1\<close>
  shows \<open>soundness_finish_same st st1\<close>
proof (cases \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = []\<close>)
  case True
  with assms(2) show ?thesis
    apply (simp add: netty_read_headers_content_length_def Let_def)
    apply (drule sym)
    apply (simp add: soundness_finish_same_def)
    done
next
  case False
  define F where \<open>F = netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length\<close>
  have F: \<open>F \<noteq> []\<close> using False unfolding F_def by simp
  show ?thesis
  proof (cases \<open>netty_normalize_and_get_content_length F False\<close>)
    case (Netty_throws e)
    with assms F show ?thesis by (simp add: netty_read_headers_content_length_def Let_def F_def)
  next
    case (Netty_returns cl)
    from content_length_single_no_rewrite[OF F Netty_returns]
    have single: \<open>length F = 1\<close> \<open>netty_is_length_equal (netty_string_trim (hd F)) cl\<close> by blast+
    have r: \<open>netty_read_headers_content_length fixes config st = Netty_st_ok (st\<lparr> netty_ds_content_length := cl \<rparr>)\<close>
      using F Netty_returns single assms(1)
      by (simp add: netty_read_headers_content_length_def Let_def F_def[symmetric])
    with assms(2) have \<open>st1 = st\<lparr> netty_ds_content_length := cl \<rparr>\<close> by simp
    then show ?thesis by (simp add: soundness_finish_same_def)
  qed
qed

lemma transfer_encoding_step_same:
  assumes \<open>netty_config_use_rfc9112_transfer_encoding config\<close> \<open>netty_read_headers_transfer_encoding fixes config st = Netty_st_ok st1\<close>
  shows \<open>soundness_finish_same st st1\<close>
  using assms
  by (auto simp: netty_read_headers_transfer_encoding_def Let_def soundness_finish_same_def netty_handle_transfer_encoding_chunked_with_content_length_def
      netty_clear_content_length_def netty_st_bind_def split: if_splits netty_result.splits netty_st_result.splits)

lemma connect_step_same:
  assumes \<open>netty_check_connect_without_body_assumed_fix_af_26 fixes st = Netty_st_ok st1\<close>
  shows \<open>st1 = st\<close>
  using assms by (auto simp: netty_check_connect_without_body_assumed_fix_af_26_def split: option.splits if_splits)

section \<open>2. The finish step\<close>

lemma add_pending_header_same_buffer:
  assumes \<open>netty_add_pending_header st = Netty_st_ok st1\<close>
  shows \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close>
  using assms by (auto simp: netty_add_pending_header_def netty_ds_set_headers_def split: option.splits netty_result.splits)

theorem finish_sound:
  assumes \<open>\<not> netty_config_allow_duplicate_content_lengths config\<close> \<open>netty_config_use_rfc9112_transfer_encoding config\<close>
    \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_read_headers_finish fixes config st = Netty_st_ok st1\<close>
  shows \<open>\<exists>fs. list_all2 parses_field_line acc fs \<and> netty_ds_headers st1 = soundness_header_stage_headers fs \<and> netty_ds_message st1 \<noteq> None \<and>
      netty_ds_buffer st1 = netty_ds_buffer st\<close>
proof -
  from assms(4) obtain s0 where p: \<open>netty_add_pending_header st = Netty_st_ok s0\<close>
    by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  from soundness_header_stage_add_pending_header_ok[OF assms(3) p]
  obtain fs where fs: \<open>list_all2 parses_field_line acc fs\<close> \<open>netty_ds_headers s0 = soundness_header_stage_headers fs\<close>
    \<open>netty_ds_message s0 \<noteq> None\<close> by blast
  note b0 = add_pending_header_same_buffer[OF p]
  define s0' where \<open>s0' = s0\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  have s0'f: \<open>soundness_finish_same s0 s0'\<close> unfolding soundness_finish_same_def s0'_def by simp
  from assms(4) p obtain s2 where c: \<open>netty_read_headers_content_length fixes config s0' = Netty_st_ok s2\<close>
    by (cases \<open>netty_read_headers_content_length fixes config s0'\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms(4) p c obtain s3 where t: \<open>netty_read_headers_transfer_encoding fixes config s2 = Netty_st_ok s3\<close>
    by (cases \<open>netty_read_headers_transfer_encoding fixes config s2\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms(4) p c t have k: \<open>netty_check_connect_without_body_assumed_fix_af_26 fixes s3 = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  have \<open>soundness_finish_same s0' s2\<close> by (rule content_length_step_same[OF assms(1) c])
  moreover have \<open>soundness_finish_same s2 s3\<close> by (rule transfer_encoding_step_same[OF assms(2) t])
  moreover have \<open>st1 = s3\<close> by (rule connect_step_same[OF k])
  ultimately have \<open>netty_ds_message st1 = netty_ds_message s0\<close> \<open>netty_ds_buffer st1 = netty_ds_buffer s0\<close>
    using s0'f by (simp_all add: soundness_finish_same_def)
  then show ?thesis using fs b0 by (auto simp: netty_ds_headers_def)
qed

end
