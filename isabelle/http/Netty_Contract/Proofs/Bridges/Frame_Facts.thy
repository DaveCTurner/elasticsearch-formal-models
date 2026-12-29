theory Frame_Facts
  imports Head_Cases2 Trailer_Stage
begin

section \<open>Overview\<close>

text \<open>
  What the header phase leaves alone. The soundness invariant (Decoder_Sound) needs, once the head is complete, that the pending field name is gone and that the trailer
  section has not been started (both are set only in the trailer loop and in the header loop, and the finish of the head clears the name).
  Section 1: the single steps (the pending field, the three checks of the finish).
  Section 2: @{const netty_read_headers_finish} and the loop, hence @{const netty_decode_read_header}.
\<close>

definition soundness_headers_untouched :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>soundness_headers_untouched st st1 \<longleftrightarrow> netty_ds_trailer st1 = netty_ds_trailer st \<and> netty_ds_name st1 = netty_ds_name st\<close>

lemma soundness_headers_untouched_refl [simp]: \<open>soundness_headers_untouched st st\<close> and soundness_headers_untouched_trans: \<open>soundness_headers_untouched a b \<Longrightarrow> soundness_headers_untouched b c \<Longrightarrow> soundness_headers_untouched a c\<close>
  by (simp_all add: soundness_headers_untouched_def)

lemma set_headers_fields [simp]: \<open>netty_ds_trailer (netty_ds_set_headers s h) = netty_ds_trailer s\<close> \<open>netty_ds_name (netty_ds_set_headers s h) = netty_ds_name s\<close>
  by (simp_all add: netty_ds_set_headers_def)

lemma clear_content_length_fields [simp]: \<open>netty_ds_trailer (netty_clear_content_length s) = netty_ds_trailer s\<close> \<open>netty_ds_name (netty_clear_content_length s) = netty_ds_name s\<close> \<open>netty_ds_message (netty_clear_content_length s) = netty_ds_message s\<close>
  by (simp_all add: netty_clear_content_length_def)

lemma add_pending_trailer_same: \<open>netty_add_pending_header st = Netty_st_ok st1 \<Longrightarrow> netty_ds_trailer st1 = netty_ds_trailer st\<close>
  by (auto simp: netty_add_pending_header_def netty_ds_set_headers_def split: option.splits netty_result.splits)

lemma content_length_untouched:
  assumes \<open>netty_read_headers_content_length fixes config st = Netty_st_ok st1\<close>
  shows \<open>soundness_headers_untouched st st1\<close>
proof (cases \<open>netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length = []\<close>)
  case True
  with assms show ?thesis
    apply (simp add: netty_read_headers_content_length_def Let_def)
    apply (drule sym)
    apply (simp add: soundness_headers_untouched_def)
    done
next
  case False
  define F where \<open>F = netty_headers_get_all (netty_ds_headers st) netty_header_name_content_length\<close>
  have F: \<open>F \<noteq> []\<close> using False unfolding F_def by simp
  show ?thesis
  proof (cases \<open>netty_normalize_and_get_content_length F (netty_config_allow_duplicate_content_lengths config)\<close>)
    case (Netty_throws e)
    with assms F show ?thesis by (simp add: netty_read_headers_content_length_def Let_def F_def)
  next
    case (Netty_returns cl)
    with assms F show ?thesis
      apply (simp add: netty_read_headers_content_length_def Let_def F_def[symmetric] soundness_headers_untouched_def)
      apply (simp only: Let_def)
      apply (split if_split_asm)
      apply (split if_split_asm)
      subgoal by (simp only: netty_st_result.inject, hypsubst_thin, simp)
      subgoal by (simp only: netty_st_result.inject, hypsubst_thin, simp)
      subgoal by (simp only: netty_st_result.inject, hypsubst_thin, simp)
      done
  qed
qed

lemma handle_te_cl_untouched:
  \<open>netty_handle_transfer_encoding_chunked_with_content_length config st = Netty_st_ok st1 \<Longrightarrow> soundness_headers_untouched st st1\<close>
  unfolding netty_handle_transfer_encoding_chunked_with_content_length_def Let_def
  by (cases \<open>netty_config_use_rfc9112_transfer_encoding config\<close>;
      cases \<open>netty_ds_message st\<close>;
      simp add: soundness_headers_untouched_def netty_ds_set_headers_def split: option.splits if_splits;
      (drule sym)?; simp)

lemma transfer_encoding_untouched:
  assumes \<open>netty_read_headers_transfer_encoding fixes config st = Netty_st_ok st1\<close>
  shows \<open>soundness_headers_untouched st st1\<close>
proof -
  note a = assms[unfolded netty_read_headers_transfer_encoding_def Let_def]
  show ?thesis
  proof (cases \<open>netty_is_last_transfer_encoding_chunked_in fixes (netty_headers_get_all (netty_ds_headers st) netty_header_name_transfer_encoding)\<close>)
    case (Netty_throws e)
    with a show ?thesis by (auto simp: soundness_headers_untouched_def split: if_splits)
  next
    case (Netty_returns lc)
    show ?thesis
      using a Netty_returns handle_te_cl_untouched soundness_headers_untouched_trans
      by (auto simp: soundness_headers_untouched_def netty_st_bind_def split: if_splits netty_st_result.splits)
  qed
qed

lemma connect_untouched: \<open>netty_check_connect_without_body_assumed_fix_af_26 fixes st = Netty_st_ok st1 \<Longrightarrow> soundness_headers_untouched st st1\<close>
  by (auto simp: soundness_headers_untouched_def netty_check_connect_without_body_assumed_fix_af_26_def Let_def split: option.splits netty_result.splits if_splits)

lemma finish_name_none_trailer_same:
  assumes \<open>netty_read_headers_finish fixes config st = Netty_st_ok st1\<close>
  shows \<open>netty_ds_name st1 = None \<and> netty_ds_trailer st1 = netty_ds_trailer st\<close>
proof -
  from assms obtain s0 where p: \<open>netty_add_pending_header st = Netty_st_ok s0\<close>
    by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def)
  define s0' where \<open>s0' = s0\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>\<close>
  from assms p obtain s2 where c: \<open>netty_read_headers_content_length fixes config s0' = Netty_st_ok s2\<close>
    by (cases \<open>netty_read_headers_content_length fixes config s0'\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms p c obtain s3 where t: \<open>netty_read_headers_transfer_encoding fixes config s2 = Netty_st_ok s3\<close>
    by (cases \<open>netty_read_headers_transfer_encoding fixes config s2\<close>) (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  from assms p c t have k: \<open>netty_check_connect_without_body_assumed_fix_af_26 fixes s3 = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_finish_def netty_st_bind_def s0'_def)
  show ?thesis
    using add_pending_trailer_same[OF p] content_length_untouched[OF c] transfer_encoding_untouched[OF t] connect_untouched[OF k]
    by (simp add: soundness_headers_untouched_def s0'_def)
qed

section \<open>2. The header loop and @{const netty_decode_read_header}\<close>

lemma handle_line_trailer_same:
  assumes \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close>
  shows \<open>netty_ds_trailer st1 = netty_ds_trailer st\<close>
proof -
  from assms have h: \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_handle_line_checked_def split: if_splits)
  show ?thesis
  proof (cases \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
    case True with h show ?thesis by (auto simp: netty_read_headers_handle_line_def)
  next
    case False
    with h obtain s0 where p: \<open>netty_add_pending_header st = Netty_st_ok s0\<close>
      by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_handle_line_def netty_st_bind_def)
    from h False p have \<open>netty_ds_trailer st1 = netty_ds_trailer s0\<close>
      by (auto simp: netty_read_headers_handle_line_def netty_st_bind_def split: netty_result.splits prod.splits)
    then show ?thesis using add_pending_trailer_same[OF p] by simp
  qed
qed

lemma parser_step_trailer_same: \<open>netty_header_parser_step config st = (st2, po) \<Longrightarrow> netty_ds_trailer st2 = netty_ds_trailer st\<close>
  by (auto simp: netty_header_parser_step_def Let_def)

definition soundness_headers_frame :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<Rightarrow> netty_headers_outcome \<Rightarrow> bool\<close> where
  \<open>soundness_headers_frame st st' o1 \<longleftrightarrow>
    ((o1 = Netty_headers_incomplete \<or> (\<exists>ns. o1 = Netty_headers_next ns)) \<longrightarrow> netty_ds_trailer st' = netty_ds_trailer st) \<and>
    ((\<exists>ns. o1 = Netty_headers_next ns) \<longrightarrow> netty_ds_name st' = None) \<and>
    (o1 = Netty_headers_incomplete \<longrightarrow> soundness_only_headers_changed st st')\<close>

lemma read_headers_loop_frame:
  \<open>netty_read_headers_loop fixes config fuel st line = (st', o1) \<Longrightarrow> soundness_headers_frame st st' o1\<close>
proof (induction fuel arbitrary: st line)
  case 0 then show ?case by (simp add: soundness_headers_frame_def soundness_only_headers_changed_refl)
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>line = []\<close>)
    case True
    show ?thesis
    proof (cases \<open>netty_read_headers_finish fixes config st\<close>)
      case (Netty_st_ok st1)
      with True Suc.prems have \<open>st' = st1\<close> \<open>\<exists>ns. o1 = Netty_headers_next ns\<close> by auto
      then show ?thesis using finish_name_none_trailer_same[OF Netty_st_ok] by (auto simp: soundness_headers_frame_def)
    next
      case (Netty_st_fails x e)
      with True Suc.prems show ?thesis by (auto simp: soundness_headers_frame_def)
    qed
  next
    case False
    show ?thesis
    proof (cases \<open>netty_read_headers_handle_line_checked fixes st line\<close>)
      case (Netty_st_fails x e)
      with False Suc.prems show ?thesis by (auto simp: soundness_headers_frame_def)
    next
    case (Netty_st_ok st1)
    hence h: \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close> .
    obtain st2 po where ps: \<open>netty_header_parser_step config st1 = (st2, po)\<close> by fastforce
    have t12: \<open>netty_ds_trailer st2 = netty_ds_trailer st\<close>
      using handle_line_trailer_same[OF h] parser_step_trailer_same[OF ps] by simp
    show ?thesis
    proof (cases po)
      case Netty_parse_incomplete
      with Suc.prems False h ps have \<open>st' = st2\<close> \<open>o1 = Netty_headers_incomplete\<close> by simp_all
      then show ?thesis using t12 soundness_only_headers_changed_trans[OF handle_line_only_headers[OF h] parser_step_only_headers[OF ps]]
        by (simp add: soundness_headers_frame_def)
    next
      case (Netty_parse_throws e)
      with Suc.prems False h ps show ?thesis by (auto simp: soundness_headers_frame_def)
    next
      case (Netty_parse_line nl)
      with Suc.prems False h ps have loop: \<open>netty_read_headers_loop fixes config fuel st2 nl = (st', o1)\<close> by simp
      from Suc.IH[OF loop] t12 soundness_only_headers_changed_trans[OF handle_line_only_headers[OF h] parser_step_only_headers[OF ps]]
        soundness_only_headers_changed_trans
      show ?thesis by (simp add: soundness_headers_frame_def)
    qed
    qed
  qed
qed

lemma read_headers_frame:
  \<open>netty_read_headers fixes config st = (st', o1) \<Longrightarrow> soundness_headers_frame st st' o1\<close>
proof -
  assume r: \<open>netty_read_headers fixes config st = (st', o1)\<close>
  obtain st1 po where ps: \<open>netty_header_parser_step config st = (st1, po)\<close> by fastforce
  have t1: \<open>netty_ds_trailer st1 = netty_ds_trailer st\<close> by (rule parser_step_trailer_same[OF ps])
  show ?thesis
  proof (cases po)
    case Netty_parse_incomplete with r ps t1 parser_step_only_headers[OF ps] show ?thesis by (auto simp: netty_read_headers_def soundness_headers_frame_def)
  next
    case (Netty_parse_throws e) with r ps show ?thesis by (auto simp: netty_read_headers_def soundness_headers_frame_def)
  next
    case (Netty_parse_line l)
    with r ps have \<open>netty_read_headers_loop fixes config (length (netty_ds_buffer st1) + 1) st1 l = (st', o1)\<close>
      by (simp add: netty_read_headers_def)
    from read_headers_loop_frame[OF this] t1 parser_step_only_headers[OF ps] soundness_only_headers_changed_trans
    show ?thesis
      by (simp add: soundness_headers_frame_def)
  qed
qed

lemma decode_read_header_frame:
  assumes \<open>netty_decode_read_header fixes config st = (st', out)\<close> \<open>netty_ds_trailer st = None\<close> \<open>netty_ds_message st \<noteq> None\<close>
  shows \<open>netty_ds_trailer st' = None \<and> (netty_ds_message st' = None \<and> netty_ds_state st' \<noteq> Netty_bad_message \<longrightarrow> netty_ds_name st' = None)\<close>
proof (cases \<open>netty_read_headers fixes config st\<close>)
  case (Pair st1 r)
  from read_headers_frame[OF Pair] have hf: \<open>soundness_headers_frame st st1 r\<close> .
  show ?thesis
  proof (cases r)
    case Netty_headers_incomplete
    with assms Pair have s': \<open>st' = st1\<close> by (simp add: netty_decode_read_header_def)
    from hf Netty_headers_incomplete assms(2,3) obtain y where \<open>netty_ds_trailer st1 = None\<close> \<open>netty_ds_message st1 = Some y\<close>
      by (auto simp: soundness_headers_frame_def soundness_only_headers_changed_def split: option.splits)
    then show ?thesis by (simp add: s')
  next
    case (Netty_headers_throws e)
    with assms Pair have \<open>st' = st1\<lparr> netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>\<close>
      by (simp add: netty_decode_read_header_def netty_invalid_message_def Let_def)
    then show ?thesis by simp
  next
    case (Netty_headers_next ns)
    from hf Netty_headers_next assms(2) have t1: \<open>netty_ds_trailer st1 = None\<close> \<open>netty_ds_name st1 = None\<close>
      by (auto simp: soundness_headers_frame_def)
    with assms(1) Pair Netty_headers_next show ?thesis
      by (auto simp: netty_decode_read_header_def netty_invalid_message_def netty_add_current_message_def netty_reset_now_def
          netty_clear_content_length_def Let_def split: option.splits prod.splits if_splits)
  qed
qed

end
