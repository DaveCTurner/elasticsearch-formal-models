theory Leading_Lines
  imports Contract_Statement
begin

section \<open>Leading lines, the decoder side: leading empty lines (AF-25)\<close>

text \<open>
  Overview. Netty with AF-25 skips CR LF pairs before the request line (@{const netty_skip_crlf_pairs_assumed_fix_af_25}, called by @{const netty_decode_read_initial}
  while the state is SKIP_INITIAL_LINE_CHARS). This theory characterises that skip exactly, for any number of pairs:
  \<^enum> Section 1: the skip consumes every leading CR LF pair and stops, successfully, at the first other octet (@{text skip_crlf_rep_done}).
  \<^enum> Section 2: a bare LF, or a CR followed by another octet, after the pairs is rejected, and the buffer is left unconsumed from that octet on (@{text skip_crlf_rep_bare_lf}, @{text skip_crlf_rep_bare_cr}).
  \<^enum> Section 3: a lone CR at the end of the buffer waits (@{text skip_crlf_rep_lone_cr}); so the skip is the same whatever the number of pairs and (with Section 1) it is what makes the
    leading pairs invisible to the rest of the decoder. This is the decoder half of the leading-lines part (@{const contract_part_leading_lines}); the profile half is the stability of strip_leading
    (@{text strip_leading_append} in Expected_Outcome).

  The input of the skip is a list of integers (the bytes); @{text soundness_crlf_ints} is the pair as bytes.
\<close>

definition soundness_crlf_ints :: \<open>nat \<Rightarrow> int list\<close> where
  \<open>soundness_crlf_ints n = concat (replicate n [13, 10])\<close>

lemma soundness_crlf_ints_Suc [simp]: \<open>soundness_crlf_ints (Suc n) = 13 # 10 # soundness_crlf_ints n\<close>
  by (simp add: soundness_crlf_ints_def)

lemma soundness_crlf_ints_0 [simp]: \<open>soundness_crlf_ints 0 = []\<close>
  by (simp add: soundness_crlf_ints_def)

section \<open>1. The skip consumes the pairs\<close>

lemma skip_crlf_rep_done:
  assumes \<open>c \<noteq> 13\<close> \<open>c \<noteq> 10\<close>
  shows \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (soundness_crlf_ints n @ c # rest) = (c # rest, Netty_leading_lines_done)\<close>
  by (induction n) (use assms in simp_all)

lemma skip_crlf_rep_empty:
  \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (soundness_crlf_ints n) = ([], Netty_leading_lines_done)\<close>
  by (induction n) simp_all

section \<open>2. Bare LF and bare CR are rejected\<close>

lemma skip_crlf_rep_bare_lf:
  \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (soundness_crlf_ints n @ 10 # rest) = (10 # rest, Netty_leading_lines_rejected)\<close>
  by (induction n) simp_all

lemma skip_crlf_rep_bare_cr:
  assumes \<open>d \<noteq> 10\<close>
  shows \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (soundness_crlf_ints n @ 13 # d # rest) = (13 # d # rest, Netty_leading_lines_rejected)\<close>
  by (induction n) (use assms in simp_all)

section \<open>3. A lone CR at the end waits for the next read\<close>

lemma skip_crlf_rep_lone_cr:
  \<open>netty_skip_crlf_pairs_assumed_fix_af_25 (soundness_crlf_ints n @ [13]) = ([13], Netty_leading_lines_waiting)\<close>
  by (induction n) simp_all

section \<open>4. Consequence for the decoder\<close>

text \<open>
  In the initial state, a buffer of @{text n} CR LF pairs followed by a rejected octet makes the decoder step emit the invalid message of the AF-25 failure, with the same
  failure whatever @{text n} is (the bytes are only skipped as far as the first bare octet).
\<close>

lemma decode_read_initial_bare_lf_fails:
  assumes \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st = soundness_crlf_ints n @ 10 # rest\<close> \<open>netty_fix_leading_empty_lines fx\<close>
  shows \<open>netty_decode_read_initial fx config st =
    netty_decode_failed (netty_invalid_message (st\<lparr> netty_ds_buffer := 10 # rest \<rparr>) (Illegal_argument_exception ''AF-25: bare CR or LF before the request line''))\<close>
  using assms by (simp add: netty_decode_read_initial_def skip_crlf_rep_bare_lf)

lemma decode_read_initial_bare_lf_independent_of_pairs:
  assumes \<open>netty_ds_state st = Netty_skip_initial_line_chars\<close> \<open>netty_fix_leading_empty_lines fx\<close>
    \<open>netty_ds_buffer st = soundness_crlf_ints n @ 10 # rest\<close>
  shows \<open>netty_decode_read_initial fx config st = netty_decode_read_initial fx config (st\<lparr> netty_ds_buffer := soundness_crlf_ints m @ 10 # rest \<rparr>)\<close>
proof -
  have \<open>netty_decode_read_initial fx config (st\<lparr> netty_ds_buffer := soundness_crlf_ints m @ 10 # rest \<rparr>) =
      netty_decode_failed (netty_invalid_message (st\<lparr> netty_ds_buffer := 10 # rest \<rparr>) (Illegal_argument_exception ''AF-25: bare CR or LF before the request line''))\<close>
    using assms(1,2) by (simp add: netty_decode_read_initial_def skip_crlf_rep_bare_lf)
  then show ?thesis using decode_read_initial_bare_lf_fails[OF assms(1) assms(3) assms(2)] by simp
qed

end
