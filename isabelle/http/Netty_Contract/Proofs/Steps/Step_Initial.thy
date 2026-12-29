theory Step_Initial
  imports Step_Header Initial_Cases
begin

section \<open>Overview\<close>

text \<open>
  The start of a message: states @{text SKIP_INITIAL_LINE_CHARS} and @{text READ_INITIAL} (HttpObjectDecoder.java L330-393). The Java @{verbatim \<open>switch\<close>} falls from @{text READ_INITIAL}
  into @{text READ_HEADER}; @{const netty_decode} does the same with @{const netty_decode_then}. @{text step_initial} says the whole step is described by @{const soundness_step_result}:
  \<^item> leading CR LF pairs are consumed and the decoder waits (invariant @{const soundness_pending_initial} with a longer run of empty lines), or reaches the first octet of the request line;
  \<^item> a request line that Netty rejects ends in @{text BAD_MESSAGE} with one failure object;
  \<^item> an accepted request line, whose octets are a profile request line (@{const soundness_request_line_ok}), starts the head, and then @{text step_read_header} (Step_Header) takes over.\<close>


lemma repeated_crlf_add: \<open>repeated_crlf a @ repeated_crlf b = repeated_crlf (a + b)\<close>
  by (induction a) simp_all

lemma initial_pre:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
  shows \<open>\<exists>k0. soundness_no_name_or_trailer st \<and> pending_objs = [] \<and> pending = repeated_crlf k0\<close>
proof -
  from assms have \<open>soundness_pending_initial st pending pending_objs\<close> by (auto simp: soundness_pending_invariant_def)
  then show ?thesis by (auto simp: soundness_pending_initial_def)
qed

lemma initial_step_skipping:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
    \<open>r = Netty_decode_done (st\<lparr> netty_ds_buffer := map netty_byte_of_octet inp', netty_ds_line_parser := lp, netty_ds_state := s \<rparr>) []\<close>
    \<open>unconsumed = repeated_crlf k @ inp'\<close>
    \<open>(s = Netty_skip_initial_line_chars \<and> netty_ds_state st = Netty_skip_initial_line_chars \<and> (inp' = [] \<or> inp' = [cr_octet])) \<or>
         (s = Netty_read_initial \<and> (\<exists>c R. map netty_byte_of_octet inp' = c # R \<and> soundness_read_initial_first_ok c))\<close>
    \<open>netty_decode_then r k_header = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from initial_pre[OF assms(1,2)] obtain k0 where m: \<open>soundness_no_name_or_trailer st\<close> \<open>pending_objs = []\<close> \<open>pending = repeated_crlf k0\<close> by blast
  from assms(6,3) have st': \<open>st' = st\<lparr> netty_ds_buffer := map netty_byte_of_octet inp', netty_ds_line_parser := lp, netty_ds_state := s \<rparr>\<close> \<open>out = []\<close>
    by (simp_all add: netty_decode_then_def)
  from assms(1,2) have pi: \<open>soundness_pending_initial st pending pending_objs\<close> by (auto simp: soundness_pending_invariant_def)
  have \<open>soundness_pending_invariant st' (pending @ repeated_crlf k) (pending_objs @ out)\<close>
    using assms(5) m st' pi
    by (auto simp: soundness_pending_invariant_def soundness_pending_initial_def soundness_no_name_or_trailer_def repeated_crlf_add intro: exI[of _ \<open>k0 + k\<close>])
  then show ?thesis using assms(4) st' unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ \<open>repeated_crlf k\<close>] exI[of _ inp']) simp
qed

lemma initial_step_rejected:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
    \<open>r = Netty_decode_done (st\<lparr> netty_ds_line_parser := lp, netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>)
          [Netty_http_request_object (netty_create_invalid_message\<lparr> netty_req_result := Netty_decoder_failure ex \<rparr>)]\<close>
    \<open>netty_decode_then r k_header = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from initial_pre[OF assms(1,2)] have m: \<open>pending_objs = []\<close> by blast
  from assms(4,3) have st': \<open>netty_ds_state st' = Netty_bad_message\<close> \<open>netty_ds_buffer st' = []\<close>
      \<open>out = [Netty_http_request_object (netty_create_invalid_message\<lparr> netty_req_result := Netty_decoder_failure ex \<rparr>)]\<close>
    by (auto simp: netty_decode_then_def)
  have \<open>soundness_pending_invariant st' (pending @ unconsumed) (pending_objs @ out)\<close>
    using st' m by (auto simp: soundness_pending_invariant_def soundness_failed_shape_def intro!: exI[of _ netty_create_invalid_message] exI[of _ ex])
  then show ?thesis using st'(2) unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ unconsumed] exI[of _ \<open>[]\<close>]) simp
qed

lemma initial_step_request_line:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
    \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>r = Netty_decode_falls_through
          (st\<lparr> netty_ds_buffer := map netty_byte_of_octet inp', netty_ds_line_parser := lp, netty_ds_state := Netty_read_header,
                 netty_ds_message := Some (netty_new_request rl) \<rparr>) []\<close>
    \<open>unconsumed = repeated_crlf k @ l @ crlf_s @ inp'\<close> \<open>soundness_request_line_ok l w0 w1 w2\<close> \<open>soundness_rl_ok rl w0 w1 w2\<close>
    \<open>netty_decode_then r (netty_decode_read_header fixes config) = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from initial_pre[OF assms(2,3)] obtain k0 where m: \<open>soundness_no_name_or_trailer st\<close> \<open>pending_objs = []\<close> \<open>pending = repeated_crlf k0\<close> by blast
  note rl = assms(7,8) and bf = assms(6)
  define st1 where \<open>st1 = st\<lparr> netty_ds_buffer := map netty_byte_of_octet inp', netty_ds_line_parser := lp, netty_ds_state := Netty_read_header,
                 netty_ds_message := Some (netty_new_request rl) \<rparr>\<close>
  have d: \<open>netty_decode_read_header fixes config st1 = (st', out)\<close>
    using assms(9,5) unfolding st1_def by (simp add: netty_decode_then_def split: prod.splits)
  have p1: \<open>soundness_pending_invariant st1 (pending @ (repeated_crlf k @ l @ crlf_s)) []\<close>
  proof -
    have st: \<open>netty_ds_state st1 = Netty_read_header\<close> by (simp add: st1_def)
    have ph: \<open>soundness_pending_header st1 (pending @ (repeated_crlf k @ l @ crlf_s)) []\<close> unfolding soundness_pending_header_def
      apply (rule conjI, use m(1) in \<open>simp add: st1_def soundness_no_name_or_trailer_def\<close>, rule conjI, rule refl)
      apply (rule exI[of _ \<open>netty_new_request rl\<close>], rule exI[of _ \<open>k0 + k\<close>], rule exI[of _ l], rule exI[of _ w0], rule exI[of _ w1], rule exI[of _ w2], rule exI[of _ \<open>[]\<close>])
      apply (use m rl in \<open>simp add: st1_def soundness_no_name_or_trailer_def netty_new_request_def soundness_trailer_lines_ok_def soundness_header_stage_invariant_def netty_ds_headers_def repeated_crlf_add\<close>)
      done
    show ?thesis unfolding soundness_pending_invariant_def using st ph by simp
  qed
  have fl: \<open>soundness_step_continues st pending pending_objs unconsumed st1 []\<close> unfolding soundness_step_continues_def
    by (rule exI[of _ \<open>repeated_crlf k @ l @ crlf_s\<close>], rule exI[of _ inp'], use bf p1 m(2) in \<open>simp add: st1_def\<close>)
  have \<open>soundness_step_result st pending pending_objs unconsumed st' ([] @ out)\<close>
  proof (rule soundness_step_result_after_fall[OF fl])
    fix P1 op1 Bf1
    assume a: \<open>soundness_pending_invariant st1 P1 op1\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet Bf1\<close>
    show \<open>soundness_step_result st1 P1 op1 Bf1 st' out\<close> by (rule step_read_header[OF assms(1) a(1) _ a(2) d]) (simp add: st1_def)
  qed
  then show ?thesis by simp
qed

lemma step_initial:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_pending_invariant st pending pending_objs\<close>
    \<open>netty_ds_state st = Netty_skip_initial_line_chars \<or> netty_ds_state st = Netty_read_initial\<close>
    \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_decode_then (netty_decode_read_initial fixes config st) (netty_decode_read_header fixes config) = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from assms(1) have fx: \<open>netty_fix_leading_empty_lines fixes\<close> \<open>netty_fix_request_target fixes\<close> \<open>netty_fix_http_version fixes\<close> \<open>netty_config_strict_line_parsing config\<close>
    by (simp_all add: soundness_step_ok_def)
  from assms(2,3) have pi: \<open>soundness_pending_initial st pending pending_objs\<close> by (auto simp: soundness_pending_invariant_def)
  then obtain k0 where m: \<open>netty_ds_message st = None\<close> \<open>soundness_no_name_or_trailer st\<close> \<open>pending_objs = []\<close> \<open>pending = repeated_crlf k0\<close>
    \<open>netty_ds_state st = Netty_read_initial \<Longrightarrow> \<exists>c R. netty_ds_buffer st = c # R \<and> soundness_read_initial_first_ok c\<close> by (auto simp: soundness_pending_initial_def)
  obtain r where r: \<open>netty_decode_read_initial fixes config st = r\<close> by blast
  note cs0 = decode_read_initial_cases[OF fx(1,2,3,4) m(1) assms(3) m(5) assms(4) r]
  have dt: \<open>netty_decode_then r (netty_decode_read_header fixes config) = (st', out)\<close> using assms(5) r by simp
  note cs = cs0[simplified]
  from cs show ?thesis
    apply (elim disjE exE conjE)
    apply (rule initial_step_skipping[OF assms(2,3) _ _ _ dt])
    apply assumption
    apply assumption
    apply (rule disjI1, rule conjI, assumption, rule conjI, assumption, rule disjI1, assumption)
    apply (rule initial_step_skipping[OF assms(2,3) _ _ _ dt])
    apply assumption
    apply assumption
    apply (rule disjI1, rule conjI, assumption, rule conjI, assumption, rule disjI2, assumption)
    apply (rule initial_step_skipping[OF assms(2,3) _ _ _ dt])
    apply assumption
    apply assumption
    apply (rule disjI2, rule conjI, assumption, rule exI, rule exI, rule conjI, assumption, assumption)
    apply (rule initial_step_rejected[OF assms(2,3) _ dt])
    apply assumption
    apply (rule initial_step_request_line[OF assms(1,2,3,4) _ _ _ _ dt])
    apply assumption
    apply (simp only: append_Cons append_Nil)
    apply assumption+
    done
qed

end
