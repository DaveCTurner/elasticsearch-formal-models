theory Decoder_Outputs
  imports Soundness_Defs Body_Glue
begin

section \<open>Overview\<close>

text \<open>
  The output side of the soundness invariant. While the decoder runs, the objects it has emitted split into
  \<^enum> @{text oc}: the objects of messages that are complete and closed (each ends with a last-content object): the grouped messages match, in order, the requests
    @{text reqs} that the profile reads from the first octets of the input, and
  \<^enum> @{text op}: the objects of the one message in progress (or none): none of its grouped messages is complete.
  Section 1 names the shapes of object lists, section 2 proves how they group, section 3 the final lemma @{text soundness_output_invariant_sound}: that split gives @{const decoder_sound}'s conclusion.
\<close>

section \<open>1. Shapes of object lists\<close>

definition soundness_is_last_object :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>soundness_is_last_object x \<longleftrightarrow> (\<exists>d t r. x = Netty_last_http_content_object d t r)\<close>

definition soundness_closed_outputs :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_closed_outputs closed_objs \<longleftrightarrow> closed_objs = [] \<or> soundness_is_last_object (last closed_objs)\<close>

definition soundness_head_ok :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_head_ok os \<longleftrightarrow> os = [] \<or> (\<exists>h. hd os = Netty_http_request_object h)\<close>

definition soundness_no_complete_message :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_no_complete_message pending_objs \<longleftrightarrow> (\<forall>dm \<in> set (group_objects pending_objs). \<not> dm_complete dm)\<close>

text \<open>A message that has begun: the request object followed by content objects.\<close>

definition soundness_body_outputs :: \<open>netty_http_request \<Rightarrow> octet list list \<Rightarrow> netty_http_object list\<close> where
  \<open>soundness_body_outputs mf ds = Netty_http_request_object mf # map Netty_http_content_object ds\<close>

lemma soundness_closed_outputs_Nil [simp]: \<open>soundness_closed_outputs []\<close> and soundness_head_ok_Nil [simp]: \<open>soundness_head_ok []\<close> and soundness_no_complete_message_Nil [simp]: \<open>soundness_no_complete_message []\<close>
  by (simp_all add: soundness_closed_outputs_def soundness_head_ok_def soundness_no_complete_message_def group_objects_def)

lemma soundness_closed_outputs_last: \<open>soundness_closed_outputs (closed_objs @ [Netty_last_http_content_object d t r])\<close>
  by (simp add: soundness_closed_outputs_def soundness_is_last_object_def)

lemma soundness_head_ok_Req: \<open>soundness_head_ok (Netty_http_request_object h # r)\<close> by (simp add: soundness_head_ok_def)

lemma soundness_head_ok_body_outs [simp]: \<open>soundness_head_ok (soundness_body_outputs mf ds)\<close> by (simp add: soundness_head_ok_def soundness_body_outputs_def)

lemma soundness_head_ok_body_outs_app: \<open>soundness_head_ok (soundness_body_outputs mf ds @ X)\<close> by (simp add: soundness_head_ok_def soundness_body_outputs_def)

section \<open>2. How they group\<close>

lemma group_objects_from_contents:
  \<open>group_objects_from (Some m) (map Netty_http_content_object ds @ X) = group_objects_from (Some (m\<lparr> dm_data := dm_data m @ concat ds \<rparr>)) X\<close>
  by (induction ds arbitrary: m) simp_all

lemma group_body_outs_app:
  \<open>group_objects (soundness_body_outputs mf ds @ X) = group_objects_from (Some \<lparr> dm_head = mf, dm_data = concat ds, dm_trailers = [], dm_last = None \<rparr>) X\<close>
  by (simp add: group_objects_def soundness_body_outputs_def group_objects_from_contents)

lemma group_body_outs: \<open>group_objects (soundness_body_outputs mf ds) = [\<lparr> dm_head = mf, dm_data = concat ds, dm_trailers = [], dm_last = None \<rparr>]\<close>
  using group_body_outs_app[of mf ds \<open>[]\<close>] by simp

lemma group_body_outs_last:
  \<open>group_objects (soundness_body_outputs mf ds @ [Netty_last_http_content_object d t r]) = [\<lparr> dm_head = mf, dm_data = concat ds @ d, dm_trailers = t, dm_last = Some r \<rparr>]\<close>
  by (simp add: group_body_outs_app)

lemma soundness_no_complete_message_body_outs: \<open>soundness_no_complete_message (soundness_body_outputs mf ds)\<close>
  by (simp add: soundness_no_complete_message_def group_body_outs dm_complete_def)

lemma soundness_no_complete_message_body_outs_failed:
  \<open>soundness_no_complete_message (soundness_body_outputs mf ds @ [Netty_last_http_content_object d t (Netty_decoder_failure e)])\<close>
  by (simp add: soundness_no_complete_message_def group_body_outs_last dm_complete_def)

lemma soundness_no_complete_message_failed_head:
  \<open>soundness_no_complete_message [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)]\<close>
  by (simp add: soundness_no_complete_message_def group_objects_def dm_complete_def)

section \<open>3. The split of the outputs gives soundness\<close>

definition soundness_output_invariant :: \<open>octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>soundness_output_invariant raw outs \<longleftrightarrow>
    (\<exists>closed_messages reqs Rest closed_objs pending_objs. raw = concat closed_messages @ Rest \<and> list_all2 soundness_closed_message closed_messages reqs \<and> outs = closed_objs @ pending_objs \<and> soundness_closed_outputs closed_objs \<and> soundness_head_ok closed_objs \<and> soundness_head_ok pending_objs \<and>
      list_all2 message_matches (group_objects closed_objs) reqs \<and> soundness_no_complete_message pending_objs)\<close>

lemma soundness_output_invariant_sound:
  assumes \<open>soundness_output_invariant raw outs\<close> \<open>profile_stream raw = (reqs, term)\<close>
  shows \<open>objects_well_shaped outs \<and>
    (\<forall>i < length (group_objects outs). dm_complete (group_objects outs ! i) \<longrightarrow> i < length reqs \<and> message_matches (group_objects outs ! i) (reqs ! i))\<close>
proof -
  from assms(1) obtain closed_messages reqs0 Rest closed_objs pending_objs where h: \<open>raw = concat closed_messages @ Rest\<close> \<open>list_all2 soundness_closed_message closed_messages reqs0\<close> \<open>outs = closed_objs @ pending_objs\<close> \<open>soundness_closed_outputs closed_objs\<close>
    \<open>soundness_head_ok closed_objs\<close> \<open>soundness_head_ok pending_objs\<close> \<open>list_all2 message_matches (group_objects closed_objs) reqs0\<close> \<open>soundness_no_complete_message pending_objs\<close> unfolding soundness_output_invariant_def by blast
  from profile_stream_closed[OF h(2), of Rest] h(1) assms(2)
  obtain rs where reqs: \<open>reqs = reqs0 @ rs\<close> by auto
  have wf: \<open>objects_well_shaped outs\<close>
    using h(3,5,6) by (cases closed_objs; cases pending_objs) (auto simp: objects_well_shaped_def soundness_head_ok_def split: list.splits netty_http_object.splits)
  have g: \<open>group_objects outs = group_objects closed_objs @ group_objects pending_objs\<close>
    using group_objects_append_closed[of closed_objs pending_objs] h(3,4) by (auto simp: soundness_closed_outputs_def soundness_is_last_object_def)
  have len: \<open>length (group_objects closed_objs) = length reqs0\<close> by (rule list_all2_lengthD[OF h(7)])
  show ?thesis
  proof (intro conjI[OF wf] allI impI)
    fix i assume i: \<open>i < length (group_objects outs)\<close> and c: \<open>dm_complete (group_objects outs ! i)\<close>
    show \<open>i < length reqs \<and> message_matches (group_objects outs ! i) (reqs ! i)\<close>
    proof (cases \<open>i < length (group_objects closed_objs)\<close>)
      case True
      from list_all2_nthD[OF h(7) True] have \<open>message_matches (group_objects closed_objs ! i) (reqs0 ! i)\<close> .
      with True len reqs g show ?thesis by (simp add: nth_append)
    next
      case False
      with i g have \<open>group_objects outs ! i \<in> set (group_objects pending_objs)\<close>
        by (simp add: nth_append)
      with h(8) c show ?thesis by (simp add: soundness_no_complete_message_def)
    qed
  qed
qed

end
