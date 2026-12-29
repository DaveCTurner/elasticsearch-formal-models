theory Header_Loop
  imports Header_Stage Initial_Stage
begin

section \<open>The header loop (HttpObjectDecoder.readHeaders): the lines read are the lines of the head\<close>

text \<open>
  Overview, top-down.
  \<^enum> Section 1, @{text parser_step_line}: one parser step that returns a line cuts the buffer at the first CRLF, in octets.
  \<^enum> Section 2, @{text header_loop_sound}: when @{const netty_read_headers_loop} ends at the empty line, the buffer was
    @{text \<open>join_lines_crlf Ls @ CRLF @ rest\<close>} for non-empty lines without LF, the folded lines of the profile (@{const obs_fold_step}, RFC 9112 section 5.2) are the pending lines of
    the decoder (@{const soundness_header_stage_invariant}), and what the loop hands to the end of @{verbatim \<open>readHeaders\<close>} (@{const netty_read_headers_finish}) is that state.
\<close>

section \<open>1. One parser step\<close>

lemma map_byte_split_crlf:
  assumes \<open>map netty_byte_of_octet inp = L @ [13, 10] @ R\<close>
  shows \<open>\<exists>l inp'. inp = l @ crlf_s @ inp' \<and> L = map netty_byte_of_octet l \<and> R = map netty_byte_of_octet inp'\<close>
proof -
  from assms obtain us vs where us: \<open>inp = us @ vs\<close> \<open>L = map netty_byte_of_octet us\<close> \<open>[13, 10] @ R = map netty_byte_of_octet vs\<close>
    by (auto simp: map_eq_append_conv)
  from us(3) obtain a vs1 where vs: \<open>vs = a # vs1\<close> \<open>13 = netty_byte_of_octet a\<close> \<open>10 # R = map netty_byte_of_octet vs1\<close>
    by (cases vs) auto
  from vs(3) obtain b vs2 where vs1: \<open>vs1 = b # vs2\<close> \<open>10 = netty_byte_of_octet b\<close> \<open>R = map netty_byte_of_octet vs2\<close>
    by (cases vs1) auto
  from vs(2) have a: \<open>a = cr_octet\<close> using byte_eq_cr_iff by simp
  from vs1(2) have b: \<open>b = lf_octet\<close> using byte_eq_lf_iff by simp
  show ?thesis
    by (rule exI[of _ us], rule exI[of _ vs2]) (use us vs vs1 a b in simp)
qed

lemma parser_step_line:
  assumes \<open>netty_default_strict_crlf_check config = Some e\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close>
    \<open>netty_header_parser_step config st = (st1, Netty_parse_line line)\<close>
  shows \<open>\<exists>l inp'. inp = l @ crlf_s @ inp' \<and> line = map netty_byte_of_octet l \<and> lf_octet \<notin> set l \<and> netty_ds_buffer st1 = map netty_byte_of_octet inp'\<close>
proof -
  define r where \<open>r = netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (netty_ds_buffer st) (Some e)\<close>
  have o: \<open>netty_pr_outcome r = Netty_parse_line line\<close> and b1: \<open>netty_ds_buffer st1 = netty_pr_remaining r\<close>
    using assms(3) unfolding netty_header_parser_step_def Let_def r_def assms(1) by auto
  from header_parser_parse_line_sound[of netty_header_parser_new_exception \<open>netty_ds_header_parser st\<close> \<open>netty_ds_buffer st\<close> e line] o
  have s: \<open>netty_ds_buffer st = line @ [13, 10] @ netty_pr_remaining r\<close> \<open>10 \<notin> set line\<close> unfolding r_def by simp_all
  from map_byte_split_crlf[OF s(1)[unfolded assms(2)]]
  obtain l inp' where
    l: \<open>inp = l @ crlf_s @ inp'\<close> \<open>line = map netty_byte_of_octet l\<close> \<open>netty_pr_remaining r = map netty_byte_of_octet inp'\<close> by blast
  have nolf: \<open>lf_octet \<notin> set l\<close>
  proof
    assume \<open>lf_octet \<in> set l\<close>
    then have \<open>netty_byte_of_octet lf_octet \<in> set line\<close> using l(2) by force
    moreover have \<open>netty_byte_of_octet lf_octet = 10\<close> using byte_eq_lf_iff by blast
    ultimately show False using s(2) by simp
  qed
  show ?thesis
    by (rule exI[of _ l], rule exI[of _ inp'], intro conjI) (use l b1 nolf in simp_all)
qed

section \<open>2. The loop\<close>

text \<open>
  Reading the loop's result. The loop is entered with the state after the previous line was folded in (@{text \<open>soundness_header_stage_invariant st acc\<close>}), the next line @{text l} already parsed and the
  buffer the octets after it. Either @{text l} is empty: the headers end and the finish step runs on the very state. Or @{text l} is a field line or continuation: the
  remaining lines up to the empty line are @{text Ls}, and the finish step runs on the state with all lines folded in.
\<close>

lemma soundness_header_stage_invariant_parser_step:
  assumes \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_header_parser_step config st = (st2, po)\<close>
  shows \<open>soundness_header_stage_invariant st2 acc\<close>
proof -
  from assms(2) obtain b p where st2: \<open>st2 = st\<lparr> netty_ds_buffer := b, netty_ds_header_parser := p \<rparr>\<close>
    by (auto simp: netty_header_parser_step_def Let_def)
  have f: \<open>netty_ds_message st2 = netty_ds_message st\<close> \<open>netty_ds_name st2 = netty_ds_name st\<close> \<open>netty_ds_value st2 = netty_ds_value st\<close>
    \<open>netty_ds_headers st2 = netty_ds_headers st\<close> unfolding st2 netty_ds_headers_def by simp_all
  from assms(1) show ?thesis unfolding soundness_header_stage_invariant_def f .
qed

lemma header_loop_sound:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>netty_default_strict_crlf_check config = Some e\<close>
    \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet inp\<close> \<open>line = map netty_byte_of_octet l\<close>
    \<open>netty_read_headers_loop fixes config fuel st line = (st', Netty_headers_next ns)\<close>
  shows \<open>\<exists>Ls stE inp'' accE.
      netty_read_headers_finish fixes config stE = Netty_st_ok st' \<and> ns = netty_ds_state st' \<and>
      soundness_header_stage_invariant stE accE \<and> netty_ds_buffer stE = map netty_byte_of_octet inp'' \<and>
      (l = [] \<and> Ls = [] \<and> inp'' = inp \<and> accE = acc \<or>
       l \<noteq> [] \<and> inp = join_lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl obs_fold_step acc (l # Ls))\<close>
  using assms
proof (induction fuel arbitrary: st acc inp l line)
  case 0 then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>l = []\<close>)
    case True
    with Suc.prems(5) have line: \<open>line = []\<close> by simp
    with Suc.prems(6) obtain st1 where fin: \<open>netty_read_headers_finish fixes config st = Netty_st_ok st1\<close> \<open>st' = st1\<close> \<open>ns = netty_ds_state st1\<close>
      by (auto split: netty_st_result.splits)
    show ?thesis using fin True Suc.prems(3,4) by (intro exI[of _ \<open>[]\<close>] exI[of _ st] exI[of _ inp] exI[of _ acc]) simp
  next
    case False
    with Suc.prems(5) have ne: \<open>line \<noteq> []\<close> by simp
    from Suc.prems(6) ne obtain st1 where h: \<open>netty_read_headers_handle_line_checked fixes st line = Netty_st_ok st1\<close>
      by (cases \<open>netty_read_headers_handle_line_checked fixes st line\<close>) auto
    from soundness_header_stage_handle_line_sound[OF Suc.prems(1,3) False h[unfolded Suc.prems(5)]]
    have inv1: \<open>soundness_header_stage_invariant st1 (obs_fold_step acc l)\<close> .
    have buf1: \<open>netty_ds_buffer st1 = netty_ds_buffer st\<close>
      using h by (auto simp: netty_read_headers_handle_line_checked_def netty_read_headers_handle_line_def netty_st_bind_def
          netty_add_pending_header_def netty_ds_set_headers_def split: if_splits option.splits netty_result.splits prod.splits)
    obtain st2 po where ps: \<open>netty_header_parser_step config st1 = (st2, po)\<close> by fastforce
    from Suc.prems(6) ne h ps have loop: \<open>case po of Netty_parse_incomplete \<Rightarrow> (st2, Netty_headers_incomplete) = (st', Netty_headers_next ns)
        | Netty_parse_throws e \<Rightarrow> (st2, Netty_headers_throws e) = (st', Netty_headers_next ns)
        | Netty_parse_line nl \<Rightarrow> netty_read_headers_loop fixes config fuel st2 nl = (st', Netty_headers_next ns)\<close>
      by (simp split: netty_parse_outcome.splits)
    then obtain nl where po: \<open>po = Netty_parse_line nl\<close> and loop2: \<open>netty_read_headers_loop fixes config fuel st2 nl = (st', Netty_headers_next ns)\<close>
      by (cases po) auto
    from parser_step_line[OF Suc.prems(2) _ ps[unfolded po]] Suc.prems(4) buf1
    obtain l2 inp2 where p2: \<open>inp = l2 @ crlf_s @ inp2\<close> \<open>nl = map netty_byte_of_octet l2\<close> \<open>lf_octet \<notin> set l2\<close>
      \<open>netty_ds_buffer st2 = map netty_byte_of_octet inp2\<close> by metis
    from Suc.IH[OF Suc.prems(1,2) soundness_header_stage_invariant_parser_step[OF inv1 ps] p2(4) p2(2) loop2]
    obtain Ls stE inp'' accE where r: \<open>netty_read_headers_finish fixes config stE = Netty_st_ok st'\<close> \<open>ns = netty_ds_state st'\<close>
      \<open>soundness_header_stage_invariant stE accE\<close> \<open>netty_ds_buffer stE = map netty_byte_of_octet inp''\<close>
      \<open>l2 = [] \<and> Ls = [] \<and> inp'' = inp2 \<and> accE = obs_fold_step acc l \<or>
       l2 \<noteq> [] \<and> inp2 = join_lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl obs_fold_step (obs_fold_step acc l) (l2 # Ls)\<close>
      by blast
    from r(5) show ?thesis
    proof
      assume c: \<open>l2 = [] \<and> Ls = [] \<and> inp'' = inp2 \<and> accE = obs_fold_step acc l\<close>
      show ?thesis
        by (rule exI[of _ \<open>[]\<close>], rule exI[of _ stE], rule exI[of _ inp''], rule exI[of _ accE])
           (use r(1-4) c False p2(1) in \<open>simp add: join_lines_crlf_def\<close>)
    next
      assume c: \<open>l2 \<noteq> [] \<and> inp2 = join_lines_crlf Ls @ crlf_s @ inp'' \<and> (\<forall>x \<in> set Ls. x \<noteq> [] \<and> lf_octet \<notin> set x) \<and> accE = foldl obs_fold_step (obs_fold_step acc l) (l2 # Ls)\<close>
      show ?thesis
        by (rule exI[of _ \<open>l2 # Ls\<close>], rule exI[of _ stE], rule exI[of _ inp''], rule exI[of _ accE])
           (use r(1-4) c False p2 in \<open>simp add: join_lines_crlf_def\<close>)
    qed
  qed
qed

end
