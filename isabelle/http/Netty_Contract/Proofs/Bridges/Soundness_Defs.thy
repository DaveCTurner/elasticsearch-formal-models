theory Soundness_Defs
  imports Head_Cases Profile_Bridge Framing_Bridge Initial_Stage Chunk_Size_Line Chunk_Extension_Line
begin

section \<open>Overview\<close>

text \<open>
  Vocabulary of the soundness proof (@{text decoder_sound}). The proof is an invariant over the whole run of the decoder, for any segmentation
  (Decoder_Sound): at every moment
  \<^item> the octets read so far are @{text \<open>concat Ms @ Pend @ B\<close>}: @{text Ms} requests that the decoder has handed over whole, each of which is a complete request of the profile
    (@{text soundness_closed_message}: the profile reads exactly this request, whatever follows); @{text Pend} the octets of the request being read, which the decoder has consumed;
    @{text B} the unconsumed buffer;
  \<^item> the objects emitted so far are the objects of the @{text closed_messages}, then those of the pending request.
  This theory has: (1) small list lemmas for @{const repeated_crlf} and @{const join_lines_crlf}; (2) the predicates of the request line, @{text soundness_request_line_ok} and @{text soundness_rl_ok};
  (3) @{text soundness_closed_message} and what it gives for the profile's stream (@{text profile_messages_closed}); (4) what grouping the objects does to a closed prefix (@{text group_objects_from_append_closed}).
\<close>

section \<open>1. Lists of CR LF and of lines\<close>

lemma repeated_crlf_0 [simp]: \<open>repeated_crlf 0 = []\<close>
  by (simp add: repeated_crlf_def)

lemma repeated_crlf_Suc [simp]: \<open>repeated_crlf (Suc n) = crlf_s @ repeated_crlf n\<close>
  by (simp add: repeated_crlf_def)

lemma join_lines_crlf_Nil [simp]: \<open>join_lines_crlf [] = []\<close> and join_lines_crlf_Cons [simp]: \<open>join_lines_crlf (l # Ls) = l @ crlf_s @ join_lines_crlf Ls\<close>
  and join_lines_crlf_append: \<open>join_lines_crlf (Ls @ closed_messages) = join_lines_crlf Ls @ join_lines_crlf closed_messages\<close>
  by (simp_all add: join_lines_crlf_def)

lemma bytes_split_crlf:
  assumes \<open>map netty_byte_of_octet inp = soundness_crlf_ints k @ B'\<close>
  shows \<open>\<exists>inp'. inp = repeated_crlf k @ inp' \<and> map netty_byte_of_octet inp' = B'\<close>
  using assms
proof (induction k arbitrary: inp)
  case 0 then show ?case by auto
next
  case (Suc k)
  from Suc.prems obtain a b r where inp: \<open>inp = a # b # r\<close> \<open>netty_byte_of_octet a = 13\<close> \<open>netty_byte_of_octet b = 10\<close>
    \<open>map netty_byte_of_octet r = soundness_crlf_ints k @ B'\<close>
    by (cases inp; cases \<open>tl inp\<close>) auto
  from Suc.IH[OF inp(4)] obtain inp' where \<open>r = repeated_crlf k @ inp'\<close> \<open>map netty_byte_of_octet inp' = B'\<close> by blast
  with inp show ?case using byte_eq_cr_iff byte_eq_lf_iff by (intro exI[of _ inp']) simp
qed

section \<open>2. The request line as the decoder read it\<close>

text \<open>
  @{text \<open>soundness_request_line_ok l w0 w1 w2\<close>}: the premises of @{thm profile_complete_of_head} on the request line @{text l} and its three words (RFC 9112 section 3.1.1: method SP request-target SP HTTP-version;
  AF-27, AF-28: no control or whitespace octet at the end, no ISO control octet at the start; the version is 1.0 or 1.1, AF-06).
\<close>

definition soundness_request_line_ok :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>soundness_request_line_ok l w0 w1 w2 \<longleftrightarrow>
    l \<noteq> [] \<and> \<not> netty_iso_control (hd l) \<and> \<not> netty_control_or_whitespace (last l) \<and> lf_octet \<notin> set l \<and> split_words_acc [] l = [w0, w1, w2] \<and>
    w0 \<in> lang method \<and> w1 \<in> lang request_target \<and> w2 \<in> lang HTTP_version \<and> (w2 = ''HTTP/1.0'' \<or> w2 = ''HTTP/1.1'')\<close>

text \<open>
  @{text \<open>soundness_rl_ok rl w0 w1 w2\<close>}: the request line object that the decoder created (@{const netty_request_decoder_create_message}) carries the three words.
\<close>

definition soundness_rl_ok :: \<open>netty_request_line \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>soundness_rl_ok rl w0 w1 w2 \<longleftrightarrow>
    netty_rl_method rl = w0 \<and> netty_rl_uri rl = w1 \<and> netty_hv_text (netty_rl_version rl) = w2 \<and>
    (netty_hv_identity (netty_rl_version rl) = Netty_http_1_1_constant \<longrightarrow> w2 = ''HTTP/1.1'')\<close>

lemma create_message_text:
  assumes \<open>netty_fix_http_version fixes\<close> \<open>netty_request_decoder_create_message fixes (w0, w1, w2) = Netty_returns rl\<close>
  shows \<open>soundness_rl_ok rl w0 w1 w2\<close>
proof -
  note cm = create_message_words[OF assms(1,2)]
  from assms(2) obtain rl0 where c: \<open>netty_create_message fixes (w0, w1, w2) = Netty_returns rl0\<close> \<open>rl = rl0\<close>
    by (cases \<open>netty_create_message fixes (w0, w1, w2)\<close>)
       (auto simp: netty_request_decoder_create_message_def netty_bind_def split: if_splits netty_result.splits)
  from c(1) obtain v where v: \<open>netty_http_version_value_of fixes w2 = Netty_returns v\<close>
    by (cases \<open>netty_http_version_value_of fixes w2\<close>) (auto simp: netty_create_message_def netty_bind_def)
  from c(1) v obtain mt where mt: \<open>netty_http_method_value_of w0 = Netty_returns mt\<close>
    by (cases \<open>netty_http_method_value_of w0\<close>) (auto simp: netty_create_message_def netty_bind_def)
  from c(1) v mt have \<open>rl0 = \<lparr> netty_rl_method = mt, netty_rl_uri = w1, netty_rl_version = v \<rparr>\<close>
    by (auto simp: netty_create_message_def netty_bind_def split: option.splits)
  moreover from v assms(1) have \<open>netty_hv_text v = w2\<close>
    by (auto simp: netty_http_version_value_of_def netty_http_version_value_of_assumed_fix_af_06_def netty_http_version_version0_def
        netty_http_1_1_def netty_http_1_0_def split: if_splits)
  ultimately show ?thesis using cm c(2) unfolding soundness_rl_ok_def by simp
qed

section \<open>3. Closed messages\<close>

text \<open>
  @{text \<open>soundness_closed_message M r\<close>}: the octets @{text M} are a complete request of the profile whatever follows, and the profile reads @{text r} from them
  (@{const expected_outcome} on @{text \<open>M @ X\<close>} is @{text \<open>Outcome_complete (length M) r\<close>}, the form of @{thm expected_outcome_of_complete}).
\<close>

definition soundness_closed_message :: \<open>octet list \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>soundness_closed_message M r \<longleftrightarrow> M \<noteq> [] \<and> (\<forall>X. expected_outcome (M @ X) = Outcome_complete (length M) r)\<close>

lemma profile_messages_closed:
  assumes \<open>list_all2 soundness_closed_message closed_messages reqs\<close> \<open>length closed_messages < n\<close>
  shows \<open>\<exists>rs t. profile_messages n (concat closed_messages @ X) = (reqs @ rs, t)\<close>
  using assms
proof (induction closed_messages arbitrary: reqs n)
  case Nil
  then show ?case by (cases n) auto
next
  case (Cons M closed_messages)
  from Cons.prems(1) obtain r reqs' where reqs: \<open>reqs = r # reqs'\<close> \<open>soundness_closed_message M r\<close> \<open>list_all2 soundness_closed_message closed_messages reqs'\<close>
    by (auto simp: list_all2_Cons1)
  from Cons.prems(2) obtain n' where n: \<open>n = Suc n'\<close> \<open>length closed_messages < n'\<close> by (cases n) auto
  from reqs(2) have eo: \<open>expected_outcome (M @ concat closed_messages @ X) = Outcome_complete (length M) r\<close> by (simp add: soundness_closed_message_def)
  from Cons.IH[OF reqs(3) n(2)] obtain rs t where \<open>profile_messages n' (concat closed_messages @ X) = (reqs' @ rs, t)\<close> by blast
  with eo n(1) reqs(1) show ?case by (intro exI[of _ rs] exI[of _ t]) simp
qed

lemma closed_msgs_length: \<open>list_all2 soundness_closed_message closed_messages reqs \<Longrightarrow> length closed_messages \<le> length (concat closed_messages)\<close>
proof (induction closed_messages arbitrary: reqs)
  case Nil then show ?case by simp
next
  case (Cons M closed_messages)
  from Cons.prems obtain r reqs' where \<open>soundness_closed_message M r\<close> \<open>list_all2 soundness_closed_message closed_messages reqs'\<close> by (auto simp: list_all2_Cons1)
  from Cons.IH[OF this(2)] this(1) show ?case by (cases M) (auto simp: soundness_closed_message_def)
qed

lemma profile_stream_closed:
  assumes \<open>list_all2 soundness_closed_message closed_messages reqs\<close>
  shows \<open>\<exists>rs t. profile_stream (concat closed_messages @ X) = (reqs @ rs, t)\<close>
proof -
  have \<open>length closed_messages < length (concat closed_messages @ X) + 1\<close> using closed_msgs_length[OF assms] by simp
  then show ?thesis unfolding profile_stream_def using profile_messages_closed[OF assms] by blast
qed

section \<open>4. Grouping the objects of a closed prefix\<close>

text \<open>
  Objects that end with a last-content object close their message, so what follows is grouped on its own.
\<close>

lemma group_objects_from_append_closed:
  assumes \<open>closed_objs \<noteq> []\<close> \<open>\<exists>d t res. last closed_objs = Netty_last_http_content_object d t res\<close>
  shows \<open>group_objects_from cur (closed_objs @ X) = group_objects_from cur closed_objs @ group_objects_from None X\<close>
  using assms
proof (induction closed_objs arbitrary: cur)
  case Nil then show ?case by simp
next
  case (Cons obj r)
  show ?case
  proof (cases \<open>r = []\<close>)
    case True
    with Cons.prems(2) obtain d t res where obj: \<open>obj = Netty_last_http_content_object d t res\<close> by auto
    then show ?thesis using True by (cases cur) simp_all
  next
    case False
    from Cons.IH[OF False] Cons.prems(2) False show ?thesis
      by (cases obj; cases cur) simp_all
  qed
qed

lemma group_objects_append_closed:
  assumes \<open>closed_objs = [] \<or> (\<exists>d t res. last closed_objs = Netty_last_http_content_object d t res)\<close>
  shows \<open>group_objects (closed_objs @ X) = group_objects closed_objs @ group_objects X\<close>
  using assms group_objects_from_append_closed[of closed_objs None X] by (cases \<open>closed_objs = []\<close>) (auto simp: group_objects_def)

end
