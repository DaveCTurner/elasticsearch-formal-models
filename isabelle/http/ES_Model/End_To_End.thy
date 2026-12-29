theory End_To_End
  imports Dispatch_Safety HTTP_Profile.Peer_Boundary
begin

text \<open>
  Front door of ES_Model: the composition of dispatch safety with the anti-smuggling theorems. Previous: Dispatch_Safety. The overall claim in plain English is HEADLINE.md.
\<close>

section \<open>Composition of dispatch safety with the anti-smuggling theorems\<close>

text \<open>
  The anti-smuggling theorems (HTTP_Profile.Peer_Boundary) says that every permitted peer that reads a complete request from a stream the profile accepts reads the profile's request (T1, @{text boundary_unambiguous},
  @{text head_agrees}), and that peers can only disagree about the framing of a stream the profile rejects (@{text framing_disagreement_implies_es_rejects} and its chain versions).
  Dispatch safety (@{text dispatch_safe}) says that whatever ES dispatches is the profile's strict parse. Together:

  \<^item> @{text first_dispatch_agrees_with_peer}: if ES dispatches message 0 and the decoder has seen the message complete (so it is, by soundness, the profile's request 0), then every permitted peer that reads a
    complete request has the same boundary @{text n}, the same body, and a head that agrees with the dispatched head up to the edits of @{const es_head_edit} and runs of SP.
  \<^item> @{text first_delivered_body_agrees_with_peer}: under ES-AF1, if ES delivers message 0's body with the last marker, the delivered body is the peer's body (unchunked: equal; chunked: its decoding).
  \<^item> @{text soundness_no_complete_message_when_profile_rejects}: when the profile's first outcome is not a complete request, ES dispatches no complete request, and (with ES-AF1) delivers no complete body, for any message.
    Past the profile's requests there is at most one message at all (the pending or failed one), which can only be a head, never a complete request.
  \<^item> @{text framing_disagreement_dispatches_nothing}: if two permitted peers disagree about the framing of the first request, ES dispatches no complete request at all.
  \<^item> @{text chain_disagreement_dispatches_only_agreed}: for a sequence, if two peers' chains differ at some position, then ES dispatches complete requests only among those that the profile reads
    before the first malformed point (which all permitted peers agree on), and nothing complete after it.

  Completeness of the decoder is not proved, so ES may dispatch fewer requests than the profile reads (and the handlers may drop some, see DESIGN.md Q5): these statements are about what is
  dispatched, never that something is.
\<close>

lemma profile_complete_nonempty: \<open>profile_complete m \<Longrightarrow> m \<noteq> []\<close>
proof
  assume \<open>profile_complete m\<close> \<open>m = []\<close>
  from complete_request_head[OF profile_complete_complete[OF this(1)]] this(2)
  show False
    by (auto simp: head_lines_def Let_def split: if_splits)
qed

lemma expected_outcome_pos:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close>
  shows \<open>0 < n \<and> n \<le> length raw\<close>
proof -
  from assms have \<open>n \<le> length raw\<close> \<open>profile_complete (take n raw)\<close> unfolding expected_outcome_complete_iff by simp_all
  moreover from this(2) have \<open>take n raw \<noteq> []\<close> by (rule profile_complete_nonempty)
  ultimately show ?thesis by auto
qed

lemma profile_stream_first:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close>
  shows \<open>\<exists>reqs t. profile_stream raw = (req # reqs, t)\<close>
proof -
  from expected_outcome_pos[OF assms] obtain m where \<open>length raw = Suc m\<close> by (cases raw) auto
  then show ?thesis using assms by (simp add: profile_stream_def split: prod.splits)
qed

lemma profile_stream_not_complete:
  assumes \<open>\<And>n req. expected_outcome raw \<noteq> Outcome_complete n req\<close>
  shows \<open>fst (profile_stream raw) = []\<close>
proof -
  have \<open>length raw + 1 = Suc (length raw)\<close> by simp
  then show ?thesis using assms by (simp add: profile_stream_def split: outcome.splits)
qed

theorem first_dispatch_agrees_with_peer:
  assumes lim: \<open>within_limits raw\<close> and seg: \<open>is_segmentation segs raw\<close>
    and eo: \<open>expected_outcome raw = Outcome_complete n req\<close>
    and peer: \<open>peer_reads s raw (Peer_complete n' req')\<close>
    and disp: \<open>Es_dispatch 0 h \<in> set (es_events cfg segs input_closed)\<close> and cmp: \<open>dm_complete (msgs_of segs input_closed ! 0)\<close>
  shows \<open>n' = n \<and> req_body req' = req_body req \<and> request_heads_agree req' req \<and> message_matches (msgs_of segs input_closed ! 0) req \<and>
         es_head_edit (dm_head (msgs_of segs input_closed ! 0)) h\<close>
proof -
  from profile_stream_first[OF eo] obtain reqs t where ps: \<open>profile_stream raw = (req # reqs, t)\<close> by blast
  from dispatch_safe(2)[OF lim seg ps disp] cmp have d: \<open>message_matches (msgs_of segs input_closed ! 0) req\<close> \<open>es_head_edit (dm_head (msgs_of segs input_closed ! 0)) h\<close> by simp_all
  from boundary_unambiguous[OF eo peer] head_agrees[OF eo peer] d
  show ?thesis by simp
qed

theorem first_delivered_body_agrees_with_peer:
  assumes lim: \<open>within_limits raw\<close> and seg: \<open>is_segmentation segs raw\<close> and fx: \<open>es_fix_failed_last cfg\<close>
    and eo: \<open>expected_outcome raw = Outcome_complete n req\<close>
    and peer: \<open>peer_reads s raw (Peer_complete n' req')\<close>
    and lst: \<open>Es_body 0 d True \<in> set (es_events cfg segs input_closed)\<close>
  shows \<open>n' = n \<and> req_body req' = req_body req \<and>
         (case body_framing es_profile_config req of
            Chunked_framing \<Rightarrow> (\<exists>trailer. chunked_body_decodes (req_body req') (es_data (es_events cfg segs input_closed) 0) trailer)
          | _ \<Rightarrow> es_data (es_events cfg segs input_closed) 0 = req_body req')\<close>
proof -
  from profile_stream_first[OF eo] obtain reqs t where ps: \<open>profile_stream raw = (req # reqs, t)\<close> by blast
  from dispatch_safe(6)[OF lim seg ps, of cfg 0 d] fx lst
  have m: \<open>message_matches (msgs_of segs input_closed ! 0) req\<close>
    and dd: \<open>es_data (es_events cfg segs input_closed) 0 = dm_data (msgs_of segs input_closed ! 0)\<close> by simp_all
  from boundary_unambiguous[OF eo peer] have bb: \<open>n' = n \<and> req_body req' = req_body req\<close> by simp
  show ?thesis
  proof (cases \<open>body_framing es_profile_config req\<close>)
    case Chunked_framing
    with m obtain trailer where \<open>chunked_body_decodes (req_body req) (dm_data (msgs_of segs input_closed ! 0)) trailer\<close>
      by (auto simp: message_matches_def)
    with bb dd Chunked_framing show ?thesis by auto
  next
    case (Content_length k)
    with m bb dd show ?thesis by (simp add: message_matches_def)
  next
    case No_body
    with m bb dd show ?thesis by (simp add: message_matches_def)
  next
    case Unframed
    with m bb dd show ?thesis by (simp add: message_matches_def)
  qed
qed

theorem soundness_no_complete_message_when_profile_rejects:
  assumes lim: \<open>within_limits raw\<close> and seg: \<open>is_segmentation segs raw\<close> and no: \<open>\<And>n req. expected_outcome raw \<noteq> Outcome_complete n req\<close>
  shows \<open>Es_dispatch i h \<in> set (es_events cfg segs input_closed) \<Longrightarrow> \<not> dm_complete (msgs_of segs input_closed ! i)\<close>
    and \<open>es_fix_failed_last cfg \<Longrightarrow> Es_body i d True \<notin> set (es_events cfg segs input_closed)\<close>
    and \<open>e \<in> set (es_events cfg segs input_closed) \<Longrightarrow> es_event_index e = 0\<close>
proof -
  obtain reqs t where ps: \<open>profile_stream raw = (reqs, t)\<close> by (cases \<open>profile_stream raw\<close>)
  with profile_stream_not_complete[OF no] have r: \<open>reqs = []\<close> by simp
  show \<open>Es_dispatch i h \<in> set (es_events cfg segs input_closed) \<Longrightarrow> \<not> dm_complete (msgs_of segs input_closed ! i)\<close>
    using dispatch_safe(2)[OF lim seg ps] r by auto
  show \<open>es_fix_failed_last cfg \<Longrightarrow> Es_body i d True \<notin> set (es_events cfg segs input_closed)\<close>
    using dispatch_safe(6)[OF lim seg ps] r by auto
  show \<open>e \<in> set (es_events cfg segs input_closed) \<Longrightarrow> es_event_index e = 0\<close> using dispatch_safe(8)[OF lim seg ps] r by auto
qed

corollary framing_disagreement_dispatches_nothing:
  assumes \<open>within_limits raw\<close> \<open>is_segmentation segs raw\<close> \<open>peer_reads s1 raw o1\<close> \<open>peer_reads s2 raw o2\<close> \<open>framing_disagree o1 o2\<close>
  shows \<open>Es_dispatch i h \<in> set (es_events cfg segs input_closed) \<Longrightarrow> \<not> dm_complete (msgs_of segs input_closed ! i)\<close>
    and \<open>es_fix_failed_last cfg \<Longrightarrow> Es_body i d True \<notin> set (es_events cfg segs input_closed)\<close>
proof -
  from framing_disagreement_implies_es_rejects[OF assms(3,4,5)]
  have no: \<open>\<And>n req. expected_outcome raw \<noteq> Outcome_complete n req\<close> by simp
  show \<open>Es_dispatch i h \<in> set (es_events cfg segs input_closed) \<Longrightarrow> \<not> dm_complete (msgs_of segs input_closed ! i)\<close> by (rule soundness_no_complete_message_when_profile_rejects(1)[OF assms(1,2) no])
  show \<open>es_fix_failed_last cfg \<Longrightarrow> Es_body i d True \<notin> set (es_events cfg segs input_closed)\<close> by (rule soundness_no_complete_message_when_profile_rejects(2)[OF assms(1,2) no])
qed

subsection \<open>Sequences\<close>

lemma es_chain_profile_messages:
  assumes \<open>es_chain rs raw\<close> \<open>expected_outcome (drop (sum_list (map fst rs)) raw) = Outcome_malformed\<close> \<open>length raw < f\<close>
  shows \<open>profile_messages f raw = (map snd rs, Outcome_malformed)\<close>
  using assms
proof (induction rs arbitrary: raw f)
  case Nil
  then obtain f' where \<open>f = Suc f'\<close> by (cases f) auto
  with Nil show ?case by simp
next
  case (Cons r rs)
  obtain n q where r: \<open>r = (n, q)\<close> by (cases r)
  from Cons.prems(1) r have eo: \<open>expected_outcome raw = Outcome_complete n q\<close> and ec: \<open>es_chain rs (drop n raw)\<close> by (auto elim: es_chain.cases)
  from expected_outcome_pos[OF eo] have pos: \<open>0 < n\<close> \<open>n \<le> length raw\<close> by simp_all
  from Cons.prems(3) obtain f' where f: \<open>f = Suc f'\<close> by (cases f) auto
  have \<open>length (drop n raw) < f'\<close> using Cons.prems(3) f pos by simp
  from Cons.IH[OF ec _ this] Cons.prems(2) r have \<open>profile_messages f' (drop n raw) = (map snd rs, Outcome_malformed)\<close>
    by (simp add: drop_drop add.commute)
  with eo f r show ?case by simp
qed

lemma es_chain_profile_stream:
  assumes \<open>es_chain rs raw\<close> \<open>expected_outcome (drop (sum_list (map fst rs)) raw) = Outcome_malformed\<close>
  shows \<open>profile_stream raw = (map snd rs, Outcome_malformed)\<close>
  using es_chain_profile_messages[OF assms, of \<open>length raw + 1\<close>] by (simp add: profile_stream_def)

text \<open>
  If two permitted peers' chains differ, or one has a request where the other waits, ES dispatches complete requests only among those the profile reads before the first malformed point
  (@{text rs0}, on which every permitted peer agrees by @{text sequence_boundaries_agree}), and with ES-AF1 delivers complete bodies only for them.
\<close>

theorem chain_disagreement_dispatches_only_agreed:
  assumes lim: \<open>within_limits raw\<close> and seg: \<open>is_segmentation segs raw\<close>
    and dis: \<open>(peer_chain ps1 rs1 raw \<and> peer_chain ps2 rs2 raw \<and> i < length rs1 \<and> i < length rs2 \<and> \<not> request_agree (rs1 ! i) (rs2 ! i)) \<or>
      (peer_chain ps1 rs1 raw \<and> peer_chain ps2 rs2 raw \<and> length rs2 < length rs1 \<and>
        peer_reads (ps2 (length rs2)) (drop (sum_list (map fst rs2)) raw) Peer_wait)\<close>
  shows \<open>\<exists>rs0. es_chain rs0 raw \<and> expected_outcome (drop (sum_list (map fst rs0)) raw) = Outcome_malformed \<and>
      (\<forall>j h. Es_dispatch j h \<in> set (es_events cfg segs input_closed) \<longrightarrow>
        j \<le> length rs0 \<and> (dm_complete (msgs_of segs input_closed ! j) \<longrightarrow> j < length rs0 \<and> message_matches (msgs_of segs input_closed ! j) (snd (rs0 ! j)))) \<and>
      (es_fix_failed_last cfg \<longrightarrow> (\<forall>j d. Es_body j d True \<in> set (es_events cfg segs input_closed) \<longrightarrow> j < length rs0 \<and> message_matches (msgs_of segs input_closed ! j) (snd (rs0 ! j))))\<close>
proof -
  have ex: \<open>\<exists>rs0. es_chain rs0 raw \<and> expected_outcome (drop (sum_list (map fst rs0)) raw) = Outcome_malformed\<close>
  proof (rule disjE[OF dis])
    assume \<open>peer_chain ps1 rs1 raw \<and> peer_chain ps2 rs2 raw \<and> i < length rs1 \<and> i < length rs2 \<and> \<not> request_agree (rs1 ! i) (rs2 ! i)\<close>
    then show ?thesis by (blast intro: chain_disagreement_implies_es_rejects)
  next
    assume \<open>peer_chain ps1 rs1 raw \<and> peer_chain ps2 rs2 raw \<and> length rs2 < length rs1 \<and> peer_reads (ps2 (length rs2)) (drop (sum_list (map fst rs2)) raw) Peer_wait\<close>
    then show ?thesis by (blast intro: chain_wait_disagreement_implies_es_rejects)
  qed
  obtain rs0 where ec: \<open>es_chain rs0 raw\<close> and mal: \<open>expected_outcome (drop (sum_list (map fst rs0)) raw) = Outcome_malformed\<close> by (rule exE[OF ex]) blast
  have ps: \<open>profile_stream raw = (map snd rs0, Outcome_malformed)\<close> by (rule es_chain_profile_stream[OF ec mal])
  have d: \<open>\<forall>j h. Es_dispatch j h \<in> set (es_events cfg segs input_closed) \<longrightarrow>
        j \<le> length rs0 \<and> (dm_complete (msgs_of segs input_closed ! j) \<longrightarrow> j < length rs0 \<and> message_matches (msgs_of segs input_closed ! j) (snd (rs0 ! j)))\<close>
  proof (intro allI impI)
    fix j h assume \<open>Es_dispatch j h \<in> set (es_events cfg segs input_closed)\<close>
    from dispatch_safe(2)[OF lim seg ps this] show \<open>j \<le> length rs0 \<and> (dm_complete (msgs_of segs input_closed ! j) \<longrightarrow> j < length rs0 \<and> message_matches (msgs_of segs input_closed ! j) (snd (rs0 ! j)))\<close>
      by (auto simp: nth_map)
  qed
  have b: \<open>es_fix_failed_last cfg \<longrightarrow> (\<forall>j d. Es_body j d True \<in> set (es_events cfg segs input_closed) \<longrightarrow> j < length rs0 \<and> message_matches (msgs_of segs input_closed ! j) (snd (rs0 ! j)))\<close>
  proof (intro impI allI)
    fix j d assume f: \<open>es_fix_failed_last cfg\<close> and b0: \<open>Es_body j d True \<in> set (es_events cfg segs input_closed)\<close>
    from dispatch_safe(6)[OF lim seg ps f b0] show \<open>j < length rs0 \<and> message_matches (msgs_of segs input_closed ! j) (snd (rs0 ! j))\<close> by (auto simp: nth_map)
  qed
  from ec mal d b show ?thesis by blast
qed

end
