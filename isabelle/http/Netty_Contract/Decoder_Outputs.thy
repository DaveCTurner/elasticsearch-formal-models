theory Decoder_Outputs
  imports Soundness_Defs Body_Glue
begin

section \<open>Overview\<close>

text \<open>
  The output side of the soundness invariant. While the decoder runs, the objects it has emitted split into
  \<^enum> @{text oc}: the objects of messages that are complete and closed (each ends with a last-content object): the grouped messages match, in order, the requests
    @{text reqs} that the profile reads from the first octets of the input, and
  \<^enum> @{text op}: the objects of the one message in progress (or none): none of its grouped messages is complete.
  Section 1 names the shapes of object lists, section 2 proves how they group, section 3 the final lemma @{text invc_sound}: that split gives @{const decoder_sound}'s conclusion.
\<close>

section \<open>1. Shapes of object lists\<close>

definition is_last_obj :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>is_last_obj x \<longleftrightarrow> (\<exists>d t r. x = Netty_last_http_content_object d t r)\<close>

definition closed_outs :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>closed_outs oc \<longleftrightarrow> oc = [] \<or> is_last_obj (last oc)\<close>

definition head_ok :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>head_ok os \<longleftrightarrow> os = [] \<or> (\<exists>h. hd os = Netty_http_request_object h)\<close>

definition no_complete :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>no_complete op \<longleftrightarrow> (\<forall>dm \<in> set (group_objects op). \<not> dm_complete dm)\<close>

text \<open>A message that has begun: the request object followed by content objects.\<close>

definition body_outs :: \<open>netty_http_request \<Rightarrow> octet list list \<Rightarrow> netty_http_object list\<close> where
  \<open>body_outs mf ds = Netty_http_request_object mf # map Netty_http_content_object ds\<close>

lemma closed_outs_Nil [simp]: \<open>closed_outs []\<close> and head_ok_Nil [simp]: \<open>head_ok []\<close> and no_complete_Nil [simp]: \<open>no_complete []\<close>
  by (simp_all add: closed_outs_def head_ok_def no_complete_def group_objects_def)

lemma closed_outs_last: \<open>closed_outs (oc @ [Netty_last_http_content_object d t r])\<close>
  by (simp add: closed_outs_def is_last_obj_def)

lemma head_ok_Req: \<open>head_ok (Netty_http_request_object h # r)\<close> by (simp add: head_ok_def)

lemma head_ok_body_outs [simp]: \<open>head_ok (body_outs mf ds)\<close> by (simp add: head_ok_def body_outs_def)

lemma head_ok_body_outs_app: \<open>head_ok (body_outs mf ds @ X)\<close> by (simp add: head_ok_def body_outs_def)

section \<open>2. How they group\<close>

lemma group_aux_contents:
  \<open>group_aux (Some m) (map Netty_http_content_object ds @ X) = group_aux (Some (m\<lparr> dm_data := dm_data m @ concat ds \<rparr>)) X\<close>
  by (induction ds arbitrary: m) simp_all

lemma group_body_outs_app:
  \<open>group_objects (body_outs mf ds @ X) = group_aux (Some \<lparr> dm_head = mf, dm_data = concat ds, dm_trailers = [], dm_last = None \<rparr>) X\<close>
  by (simp add: group_objects_def body_outs_def group_aux_contents)

lemma group_body_outs: \<open>group_objects (body_outs mf ds) = [\<lparr> dm_head = mf, dm_data = concat ds, dm_trailers = [], dm_last = None \<rparr>]\<close>
  using group_body_outs_app[of mf ds \<open>[]\<close>] by simp

lemma group_body_outs_last:
  \<open>group_objects (body_outs mf ds @ [Netty_last_http_content_object d t r]) = [\<lparr> dm_head = mf, dm_data = concat ds @ d, dm_trailers = t, dm_last = Some r \<rparr>]\<close>
  by (simp add: group_body_outs_app)

lemma no_complete_body_outs: \<open>no_complete (body_outs mf ds)\<close>
  by (simp add: no_complete_def group_body_outs dm_complete_def)

lemma no_complete_body_outs_failed:
  \<open>no_complete (body_outs mf ds @ [Netty_last_http_content_object d t (Netty_decoder_failure e)])\<close>
  by (simp add: no_complete_def group_body_outs_last dm_complete_def)

lemma no_complete_failed_head:
  \<open>no_complete [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)]\<close>
  by (simp add: no_complete_def group_objects_def dm_complete_def)

section \<open>3. The split of the outputs gives soundness\<close>

definition invc :: \<open>octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>invc raw outs \<longleftrightarrow>
    (\<exists>Ms reqs Rest oc op. raw = concat Ms @ Rest \<and> list_all2 closed_msg Ms reqs \<and> outs = oc @ op \<and> closed_outs oc \<and> head_ok oc \<and> head_ok op \<and>
      list_all2 message_matches (group_objects oc) reqs \<and> no_complete op)\<close>

lemma invc_sound:
  assumes \<open>invc raw outs\<close> \<open>profile_stream raw = (reqs, term)\<close>
  shows \<open>objects_well_shaped outs \<and>
    (\<forall>i < length (group_objects outs). dm_complete (group_objects outs ! i) \<longrightarrow> i < length reqs \<and> message_matches (group_objects outs ! i) (reqs ! i))\<close>
proof -
  from assms(1) obtain Ms reqs0 Rest oc op where h: \<open>raw = concat Ms @ Rest\<close> \<open>list_all2 closed_msg Ms reqs0\<close> \<open>outs = oc @ op\<close> \<open>closed_outs oc\<close>
    \<open>head_ok oc\<close> \<open>head_ok op\<close> \<open>list_all2 message_matches (group_objects oc) reqs0\<close> \<open>no_complete op\<close> unfolding invc_def by blast
  from profile_stream_closed[OF h(2), of Rest] h(1) assms(2)
  obtain rs where reqs: \<open>reqs = reqs0 @ rs\<close> by auto
  have wf: \<open>objects_well_shaped outs\<close>
    using h(3,5,6) by (cases oc; cases op) (auto simp: objects_well_shaped_def head_ok_def split: list.splits netty_http_object.splits)
  have g: \<open>group_objects outs = group_objects oc @ group_objects op\<close>
    using group_objects_append_closed[of oc op] h(3,4) by (auto simp: closed_outs_def is_last_obj_def)
  have len: \<open>length (group_objects oc) = length reqs0\<close> by (rule list_all2_lengthD[OF h(7)])
  show ?thesis
  proof (intro conjI[OF wf] allI impI)
    fix i assume i: \<open>i < length (group_objects outs)\<close> and c: \<open>dm_complete (group_objects outs ! i)\<close>
    show \<open>i < length reqs \<and> message_matches (group_objects outs ! i) (reqs ! i)\<close>
    proof (cases \<open>i < length (group_objects oc)\<close>)
      case True
      from list_all2_nthD[OF h(7) True] have \<open>message_matches (group_objects oc ! i) (reqs0 ! i)\<close> .
      with True len reqs g show ?thesis by (simp add: nth_append)
    next
      case False
      with i g have \<open>group_objects outs ! i \<in> set (group_objects op)\<close>
        by (simp add: nth_append)
      with h(8) c show ?thesis by (simp add: no_complete_def)
    qed
  qed
qed

end
