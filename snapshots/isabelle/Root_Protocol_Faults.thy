theory Root_Protocol_Faults
  imports Root_Protocol_Fault_Guarantees
begin

section \<open>The footprint under the rules that touch the root protocol alone\<close>

text \<open>
  The footprint under the rules that touch the root protocol alone, the requester of a root write in flight, and the writes in flight that a step adds.
\<close>

text \<open>
  A write of one root blob changes the data of the safe generation and of the unresolved roots only
  by what the written data reaches.
\<close>

lemma footprint_after_root_write:
  assumes frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob new
                    \<longrightarrow> repository_store' blob_name = repository_store blob_name"
    and landed: "repository_store' (Index_generation_blob new)
                   = repository_store (Index_generation_blob new)
                 \<or> repository_store' (Index_generation_blob new)
                   = Some (Repository_data_blob repository_data)"
    and not_empty: "new \<noteq> empty_repo_gen" and not_safe: "new \<noteq> generation metadata"
  shows "safe_generation_blobs repository_store' (generation metadata)
           \<union> unresolved_blobs repository_store' metadata
         \<subseteq> safe_generation_blobs repository_store (generation metadata)
           \<union> unresolved_blobs repository_store metadata
           \<union> reachable_blobs repository_store repository_data"
proof -
  have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                  \<longrightarrow> repository_store' blob_name = repository_store blob_name"
  proof (intro allI impI)
    fix blob_name
    assume "blob_shard blob_name \<noteq> None"
    then have "blob_name \<noteq> Index_generation_blob new" by auto
    with frame show "repository_store' blob_name = repository_store blob_name" by blast
  qed
  from not_safe frame have "repository_data_at repository_store' (generation metadata)
                              = repository_data_at repository_store (generation metadata)"
    by (intro repository_data_at_same_root) simp
  then have safe: "safe_generation_blobs repository_store' (generation metadata)
                    = safe_generation_blobs repository_store (generation metadata)"
    using reachable_blobs_same_outside_shards[OF outside]
    by (simp add: safe_generation_blobs_def split: option.splits)
  from unresolved_blobs_write_root[OF frame landed not_empty, of metadata] safe
  show ?thesis by blast
qed

text \<open>
  A write of one root blob, or a late landing, adds to the blobs of the writes in flight only what the
  data of the write that was added reaches.
\<close>

lemma inflight_blobs_after_root_write:
  assumes outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                      \<longrightarrow> repository_store' blob_name = repository_store blob_name"
    and inflight: "root_inflight local' \<subseteq> insert (new_generation, new_data) (root_inflight local)"
  shows "inflight_blobs local' repository_store' metadata
         \<subseteq> inflight_blobs local repository_store metadata
           \<union> reachable_blobs repository_store new_data"
proof
  fix blob_name
  assume "blob_name \<in> inflight_blobs local' repository_store' metadata"
  then obtain root_generation repository_data where
    member: "(root_generation, repository_data) \<in> root_inflight local'"
    and range: "generation metadata < root_generation
                \<and> root_generation \<le> pending_generation metadata"
    and reach: "blob_name \<in> reachable_blobs repository_store' repository_data"
    by (auto simp: inflight_blobs_def)
  from reach reachable_blobs_same_outside_shards[OF outside]
  have reach_old: "blob_name \<in> reachable_blobs repository_store repository_data" by simp
  from member inflight have "(root_generation, repository_data) = (new_generation, new_data)
                             \<or> (root_generation, repository_data) \<in> root_inflight local" by auto
  then show "blob_name \<in> inflight_blobs local repository_store metadata
             \<union> reachable_blobs repository_store new_data"
  proof
    assume "(root_generation, repository_data) = (new_generation, new_data)"
    with reach_old show ?thesis by simp
  next
    assume "(root_generation, repository_data) \<in> root_inflight local"
    with range reach_old show ?thesis by (auto simp: inflight_blobs_def)
  qed
qed

lemma root_protects_answer_failed:
  assumes "root_fault_step local shared (Some (Root_answered Publish_failed)) local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
  using root_fault_step_answer_failed[OF assms] by (auto simp: root_protects_def root_write_references_def)

lemma root_protects_late_landing:
  assumes "root_fault_guarantee local shared" and "root_late_landing local shared local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof -
  from assms(2) obtain landed repository_data where
    member: "(landed, repository_data) \<in> root_inflight local"
    and local': "local' = local\<lparr>
         root_written_data := (if root_store shared (Index_generation_blob landed) = None
                               then (root_written_data local)(landed \<mapsto> repository_data)
                               else root_written_data local)\<rparr>"
    and shared': "shared' = shared\<lparr>root_store := land_blob
                                                     True
                                                     (Index_generation_blob landed)
                                                     (Repository_data_blob repository_data)
                                                     (root_store shared)\<rparr>"
    by (auto simp: root_late_landing_def)
  from assms(1) have base: "root_guarantee local shared" and infl_ok: "root_inflight_ok local shared"
    by (simp_all add: root_fault_guarantee_def)
  from infl_ok member have below: "landed \<le> pending_generation (root_metadata shared)"
    and nonempty: "empty_repo_gen < landed"
    by (auto simp: root_inflight_ok_def inflight_roots_below_def)
  show ?thesis
  proof (cases "root_store shared (Index_generation_blob landed) = None")
    case False
    then have "root_store shared' = root_store shared"
      using shared' by (auto simp: land_blob_def write_blob_effect_def)
    then show ?thesis
      using local' shared' by (auto simp: root_protects_def root_write_references_def)
  next
    case absent: True
    have store': "root_store shared' = (root_store shared)(Index_generation_blob landed
                                            \<mapsto> Repository_data_blob repository_data)"
      using shared' absent by (auto simp: land_blob_def write_blob_effect_def)
    from base have intact: "root_safe_generation_intact shared" by (simp add: root_guarantee_def)
    have not_safe: "landed \<noteq> generation (root_metadata shared)"
    proof
      assume eq: "landed = generation (root_metadata shared)"
      from intact have "intact (root_store shared) (generation (root_metadata shared))"
        by (simp add: root_safe_generation_intact_def)
      from intact_root_present[OF this] eq nonempty absent
      show False by simp
    qed
    have frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob landed
                  \<longrightarrow> root_store shared' blob_name = root_store shared blob_name"
      using store' by simp
    have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                    \<longrightarrow> root_store shared' blob_name = root_store shared blob_name"
      using store' by auto
    have same_reach: "\<And>data. reachable_blobs (root_store shared') data = reachable_blobs (root_store shared) data"
      using reachable_blobs_same_outside_shards[OF outside] .
    have landed': "root_store shared' (Index_generation_blob landed)
                     = root_store shared (Index_generation_blob landed)
                   \<or> root_store shared' (Index_generation_blob landed)
                     = Some (Repository_data_blob repository_data)"
      using store' by simp
    from nonempty have not_empty: "landed \<noteq> empty_repo_gen" by simp
    have safe: "safe_generation_blobs (root_store shared') (generation (root_metadata shared))
                = safe_generation_blobs (root_store shared) (generation (root_metadata shared))"
    proof -
      from not_safe frame have "repository_data_at (root_store shared') (generation (root_metadata shared))
                                  = repository_data_at (root_store shared) (generation (root_metadata shared))"
        by (intro repository_data_at_same_root) simp
      then show ?thesis using same_reach by (simp add: safe_generation_blobs_def split: option.splits)
    qed
    have inflight: "inflight_blobs local' (root_store shared') (root_metadata shared')
                    = inflight_blobs local (root_store shared) (root_metadata shared)"
      using local' shared' same_reach by (simp add: inflight_blobs_def)
    have refs: "root_write_references (root_store shared') (root_operation local')
                = root_write_references (root_store shared) (root_operation local)"
      using local' same_reach by (simp add: root_write_references_def split: option.splits)
    have unresolved: "unresolved_blobs (root_store shared') (root_metadata shared)
        \<subseteq> unresolved_blobs (root_store shared) (root_metadata shared)
          \<union> inflight_blobs local (root_store shared) (root_metadata shared)"
    proof (cases "generation (root_metadata shared) < landed")
      case True
      from unresolved_blobs_write_root[OF frame landed' not_empty, of "root_metadata shared"]
      have "unresolved_blobs (root_store shared') (root_metadata shared)
            \<subseteq> unresolved_blobs (root_store shared) (root_metadata shared)
              \<union> reachable_blobs (root_store shared) repository_data" .
      moreover from True member below
      have "reachable_blobs (root_store shared) repository_data
            \<subseteq> inflight_blobs local (root_store shared) (root_metadata shared)"
        by (auto simp: inflight_blobs_def)
      ultimately show ?thesis by blast
    next
      case False
      show ?thesis
      proof
        fix blob_name
        assume "blob_name \<in> unresolved_blobs (root_store shared') (root_metadata shared)"
        then obtain root_generation where
          range: "generation (root_metadata shared) < root_generation
                  \<and> root_generation \<le> pending_generation (root_metadata shared)"
          and member: "blob_name \<in> safe_generation_blobs (root_store shared') root_generation"
          by (auto simp: unresolved_blobs_def)
        from range False have "root_generation \<noteq> landed" by simp
        with frame have "repository_data_at (root_store shared') root_generation
                           = repository_data_at (root_store shared) root_generation"
          by (intro repository_data_at_same_root) simp
        with member same_reach range show "blob_name \<in> unresolved_blobs (root_store shared) (root_metadata shared)
            \<union> inflight_blobs local (root_store shared) (root_metadata shared)"
          by (auto simp: unresolved_blobs_def safe_generation_blobs_def split: option.splits)
      qed
    qed
    show ?thesis
      using local' shared' safe inflight refs unresolved
      by (auto simp: root_protects_def)
  qed
qed

lemma root_protects_fault_alone:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof (cases "root_late_landing local shared local' shared'")
  case True
  from root_protects_late_landing[OF assms(1) this]
  show ?thesis .
next
  case False
  note not_landing = False
  from assms(1) have base: "root_guarantee local shared"
    and ok: "\<And>operation. root_operation local = Some operation
               \<Longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation"
    by (auto simp: root_fault_guarantee_def)
  from base have ordered: "empty_repo_gen \<le> generation (root_metadata shared)"
    by (simp add: root_guarantee_def generations_ordered_def)
  have refs': "root_write_references (root_store shared') (root_operation local') = {}"
  proof (cases "root_operation local'")
    case None
    then show ?thesis by (simp add: root_write_references_def)
  next
    case (Some operation)
    from root_fault_alone_step_no_data[OF assms(2) Some] not_landing
    show ?thesis using Some by (simp add: root_write_references_def)
  qed
  from assms(2) show ?thesis unfolding root_fault_alone_step_def
  proof (elim disjE)
    assume "root_write_index_blob_failed local shared local' shared'"
    then obtain new repository_data expected repository_store' where
      operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
      and written: "(Write_failed, repository_store') \<in>
          write_blob_atomic
              True
              (Index_generation_blob new)
              (Repository_data_blob repository_data)
              (root_store shared)"
      and local': "root_operation local' = Some Fail_publish"
      and infl: "root_inflight local' = insert (new, repository_data) (root_inflight local)"
      and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
      by (auto simp: root_write_index_blob_failed_def)
    from root_guarantee_operation[OF base operation]
    have "expected = generation (root_metadata shared)" "expected < new" by simp_all
    with ordered have not_empty: "new \<noteq> empty_repo_gen" and not_safe: "new \<noteq> generation (root_metadata shared)"
      by simp_all
    from write_blob_atomic_create_shape[OF written]
    have frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob new
                  \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
      and landed: "repository_store' (Index_generation_blob new) = root_store shared (Index_generation_blob new)
                   \<or> repository_store' (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
      by auto
    note fp = footprint_after_root_write[OF frame landed not_empty not_safe]
    have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                    \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
    proof (intro allI impI)
      fix blob_name
      assume "blob_shard blob_name \<noteq> None"
      then have "blob_name \<noteq> Index_generation_blob new" by auto
      with frame show "repository_store' blob_name = root_store shared blob_name" by blast
    qed
    have infl_sub: "root_inflight local' \<subseteq> insert (new, repository_data) (root_inflight local)"
      using infl by simp
    from inflight_blobs_after_root_write[OF outside infl_sub, of "root_metadata shared"]
    have inflight_sub: "inflight_blobs local' repository_store' (root_metadata shared)
        \<subseteq> inflight_blobs local (root_store shared) (root_metadata shared)
          \<union> reachable_blobs (root_store shared) repository_data"
      by simp
    show ?thesis
      using operation shared' refs' inflight_sub fp
      by (auto simp: root_protects_def root_write_references_def)
  next
    assume step: "root_start_resolution local shared local' shared'"
    then have "root_inflight local' = root_inflight local" "shared' = shared"
      by (auto simp: root_start_resolution_def)
    then show ?thesis
      using refs' inflight_blobs_cong[of local' local] by (auto simp: root_protects_def)
  next
    assume step: "root_resolve_list local shared local' shared'"
    then have "root_inflight local' = root_inflight local" "root_store shared' = root_store shared"
      "root_metadata shared' = root_metadata shared"
      by (auto simp: root_resolve_list_def list_blobs_by_prefix_consistent_def)
    then show ?thesis
      using refs' inflight_blobs_cong[of local' local] by (auto simp: root_protects_def)
  next
    assume step: "root_resolve_read local shared local' shared'"
    then have "root_inflight local' = root_inflight local" "root_store shared' = root_store shared"
      "root_metadata shared' = root_metadata shared"
      by (auto simp: root_resolve_read_def read_blob_def split: if_splits)
    then show ?thesis
      using refs' inflight_blobs_cong[of local' local] by (auto simp: root_protects_def)
  next
    assume "root_resolve_copy local shared local' shared'"
    then obtain latest repository_data response repository_store' where
      operation: "root_operation local = Some (Resolve_copy latest repository_data)"
      and written: "(response, repository_store') \<in>
          write_blob_atomic
              True
              (Index_generation_blob (generation (root_metadata shared) + 1))
              (Repository_data_blob repository_data)
              (root_store shared)"
      and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
      by (auto simp: root_resolve_copy_def)
    from \<open>root_resolve_copy local shared local' shared'\<close> operation
    have infl: "root_inflight local' \<subseteq> insert (generation (root_metadata shared) + 1, repository_data)
                                              (root_inflight local)"
      by (auto simp: root_resolve_copy_def split: if_splits)
    from ok[OF operation] have at: "repository_data_at (root_store shared) (generation (root_metadata shared))
                                      = Some repository_data"
      by (auto simp: root_resolution_ok.simps)
    from ordered have not_empty: "generation (root_metadata shared) + 1 \<noteq> empty_repo_gen" by simp
    have not_safe: "generation (root_metadata shared) + 1 \<noteq> generation (root_metadata shared)" by simp
    from write_blob_atomic_create_shape[OF written]
    have frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob (generation (root_metadata shared) + 1)
                  \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
      and landed: "repository_store' (Index_generation_blob (generation (root_metadata shared) + 1))
                     = root_store shared (Index_generation_blob (generation (root_metadata shared) + 1))
                   \<or> repository_store' (Index_generation_blob (generation (root_metadata shared) + 1))
                     = Some (Repository_data_blob repository_data)"
      by auto
    from footprint_after_root_write[OF frame landed not_empty not_safe]
    have "safe_generation_blobs repository_store' (generation (root_metadata shared))
            \<union> unresolved_blobs repository_store' (root_metadata shared)
          \<subseteq> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
            \<union> unresolved_blobs (root_store shared) (root_metadata shared)
            \<union> reachable_blobs (root_store shared) repository_data"
      by simp
    moreover from at have "reachable_blobs (root_store shared) repository_data
                             \<subseteq> safe_generation_blobs (root_store shared) (generation (root_metadata shared))"
      by (simp add: safe_generation_blobs_def)
    moreover have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                    \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
    proof (intro allI impI)
      fix blob_name
      assume "blob_shard blob_name \<noteq> None"
      then have "blob_name \<noteq> Index_generation_blob (generation (root_metadata shared) + 1)" by auto
      with frame show "repository_store' blob_name = root_store shared blob_name" by blast
    qed
    ultimately show ?thesis
      using shared' refs' inflight_blobs_after_root_write[OF outside infl, of "root_metadata shared"]
      by (auto simp: root_protects_def)
  next
    assume "root_late_landing local shared local' shared'"
    with not_landing show ?thesis by simp
  qed
qed

subsection \<open>A root write in flight has a requester\<close>

text \<open>
  A step of the root protocol starts an operation only by the request of a caller, and an answer
  (the publication or its failure) ends it. The adoption of a resolved generation and the other
  steps of the fault rules need an operation to be in flight.
\<close>

lemma root_resolve_adopt_busy:
  assumes "root_resolve_adopt candidate repository_data local shared local' shared'"
  shows "root_operation local \<noteq> None"
proof -
  from assms obtain latest where "root_operation local = Some (Resolve_adopt
                                                                   latest
                                                                   candidate
                                                                   repository_data)"
    unfolding root_resolve_adopt_def by blast
  then show ?thesis by simp
qed

lemma root_fault_step_busy:
  assumes "root_fault_step local shared event local' shared'" and "root_operation local = None"
  shows "(\<exists>request. event = Some (Root_requested request)) \<or> root_operation local' = None"
proof -
  from assms(2) have no_adopt: "\<And>candidate repository_data.
      \<not> root_resolve_adopt candidate repository_data local shared local' shared'"
    using root_resolve_adopt_busy by blast
  show ?thesis
  using assms no_adopt
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def root_late_landing_def
    root_answer_publish_failed_def
  by simp (elim disjE exE conjE; simp)
qed

lemma root_fault_step_answered:
  assumes "root_fault_step local shared (Some (Root_answered result)) local' shared'"
  shows "root_operation local' = None"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_safe_generation_def
    root_answer_publish_failed_def
  by auto

lemma root_fault_alone_step_busy:
  assumes "root_fault_alone_step local shared local' shared'" and "root_operation local' \<noteq> None"
  shows "root_operation local \<noteq> None"
  using assms
  unfolding root_fault_alone_step_def root_write_index_blob_failed_def root_start_resolution_def
    root_resolve_list_def root_resolve_read_def root_resolve_copy_def root_late_landing_def
  by auto

lemma root_adopt_step_busy:
  assumes "root_adopt_step local shared local' shared'"
  shows "root_operation local \<noteq> None"
proof -
  from assms obtain candidate repository_data where
    "root_resolve_adopt candidate repository_data local shared local' shared'"
    unfolding root_adopt_step_def by blast
  then obtain latest where "root_operation local = Some (Resolve_adopt
                                                             latest
                                                             candidate
                                                             repository_data)"
    unfolding root_resolve_adopt_def by blast
  then show ?thesis by simp
qed

lemma root_protocol_step_not_failing:
  assumes "root_protocol_step local shared event local' shared'"
  shows "\<not> root_failing_operation (root_operation local)"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def
  by (auto simp: root_failing_operation_def)

lemma root_fault_step_failing_ends:
  assumes "root_fault_step local shared event local' shared'"
    and "root_failing_operation (root_operation local)"
    and "\<not> root_failing_operation (root_operation local')"
  shows "event = Some (Root_answered Publish_failed) \<and> root_operation local' = None"
proof (cases "root_late_landing local shared local' shared'")
  case True
  then have "root_operation local' = root_operation local" by (auto simp: root_late_landing_def)
  with assms(2,3) show ?thesis by simp
next
  case False
  from assms(1) False have old: "root_protocol_step local shared event local' shared'
                                 \<or> (event = None
                                    \<and> (root_write_index_blob_failed local shared local' shared'
                                       \<or> root_start_resolution local shared local' shared'
                                       \<or> root_resolve_list local shared local' shared'
                                       \<or> root_resolve_read local shared local' shared'
                                       \<or> root_resolve_copy local shared local' shared'))
                                 \<or> (event = Some (Root_answered Publish_failed)
                                    \<and> root_answer_publish_failed local shared local' shared')
                                 \<or> (\<exists>candidate repository_data.
                                      event = Some (Root_resolved candidate repository_data)
                                      \<and> root_resolve_adopt
                                            candidate
                                            repository_data
                                            local
                                            shared
                                            local'
                                            shared')"
    unfolding root_fault_step_def by blast
  from old show ?thesis
  proof (elim disjE conjE exE)
    assume "root_protocol_step local shared event local' shared'"
    from root_protocol_step_not_failing[OF this] assms(2)
    show ?thesis by simp
  next
    assume "event = None" "root_write_index_blob_failed local shared local' shared'"
    then obtain repository_data expected new where
      "root_operation local = Some (Write_root_blob repository_data expected new)"
      by (auto simp: root_write_index_blob_failed_def)
    with assms(2) show ?thesis by (simp add: root_failing_operation_def)
  next
    assume "event = None" "root_start_resolution local shared local' shared'"
    then have "root_operation local' = Some Resolve_list" by (auto simp: root_start_resolution_def)
    with assms(3) show ?thesis by (simp add: root_failing_operation_def)
  next
    assume "event = None" "root_resolve_list local shared local' shared'"
    then have "\<exists>latest. root_operation local' = Some (Resolve_read latest)"
      by (auto simp: root_resolve_list_def)
    with assms(3) show ?thesis by (auto simp: root_failing_operation_def)
  next
    assume "event = None" "root_resolve_read local shared local' shared'"
    then have "\<exists>latest repository_data. root_operation local' = Some (Resolve_adopt
                                                                          latest
                                                                          latest
                                                                          repository_data)"
      by (auto simp: root_resolve_read_def)
    with assms(3) show ?thesis by (auto simp: root_failing_operation_def)
  next
    assume "event = None" "root_resolve_copy local shared local' shared'"
    then have "root_failing_operation (root_operation local')"
      by (auto simp: root_resolve_copy_def root_failing_operation_def split: write_response.splits)
        (metis write_response.exhaust)
    with assms(3) show ?thesis by simp
  next
    assume "event = Some (Root_answered Publish_failed)" "root_answer_publish_failed
                                                              local
                                                              shared
                                                              local'
                                                              shared'"
    then show ?thesis by (auto simp: root_answer_publish_failed_def)
  next
    fix candidate repository_data
    assume "event = Some (Root_resolved candidate repository_data)"
      "root_resolve_adopt candidate repository_data local shared local' shared'"
    then have "root_failing_operation (root_operation local')"
      by (auto simp: root_resolve_adopt_def root_failing_operation_def split: if_splits)
    with assms(3) show ?thesis by simp
  qed
qed

subsection \<open>The writes in flight that a step adds\<close>

text \<open>
  A step of the root protocol or of the adoption leaves the set of writes in flight as it is. A
  step of the root alone adds at most one: the write that failed (its data is the data of the
  operation) or the copy that failed (its data is the data at the safe generation).
\<close>

lemma root_protocol_step_inflight:
  assumes "root_protocol_step local shared event local' shared'"
  shows "root_inflight local' = root_inflight local"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def root_ensure_safe_generation_exists_def
    root_mark_repo_corrupted_def root_write_index_blob_def root_start_write_index_gen_def
    root_set_safe_generation_def
  by (elim disjE exE conjE) (auto split: if_splits write_response.splits)

lemma root_adopt_step_inflight:
  assumes "root_adopt_step local shared local' shared'"
  shows "root_inflight local' = root_inflight local"
  using assms by (auto simp: root_adopt_step_def root_resolve_adopt_def)

lemma root_fault_alone_step_inflight:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
  shows "root_inflight local' = root_inflight local
         \<or> (\<exists>root_generation repository_data.
              root_inflight local' = insert (root_generation, repository_data) (root_inflight local)
              \<and> ((\<exists>operation. root_operation local = Some operation
                              \<and> root_write_data operation = Some repository_data)
                 \<or> repository_data_at (root_store shared) (generation (root_metadata shared))
                    = Some repository_data))"
  using assms(2) unfolding root_fault_alone_step_def
proof (elim disjE)
  assume "root_write_index_blob_failed local shared local' shared'"
  then obtain repository_data expected new where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and "root_inflight local' = insert (new, repository_data) (root_inflight local)"
    unfolding root_write_index_blob_failed_def by auto
  with operation have "root_write_data (Write_root_blob repository_data expected new) = Some repository_data"
    by simp
  then show ?thesis using operation \<open>root_inflight local' = insert (new, repository_data) (root_inflight local)\<close>
    by blast
next
  assume "root_start_resolution local shared local' shared'"
  then show ?thesis by (auto simp: root_start_resolution_def)
next
  assume "root_resolve_list local shared local' shared'"
  then show ?thesis by (auto simp: root_resolve_list_def)
next
  assume "root_resolve_read local shared local' shared'"
  then show ?thesis by (auto simp: root_resolve_read_def)
next
  assume "root_late_landing local shared local' shared'"
  then show ?thesis by (auto simp: root_late_landing_def)
next
  assume copy: "root_resolve_copy local shared local' shared'"
  then obtain latest repository_data response where
    operation: "root_operation local = Some (Resolve_copy latest repository_data)"
    and local': "root_inflight local' = (if response = Write_failed
                               then insert (generation (root_metadata shared) + 1, repository_data)
                                      (root_inflight local)
                               else root_inflight local)"
    unfolding root_resolve_copy_def by auto
  from assms(1) operation have "root_resolution_ok
                                    (root_store shared)
                                    (root_metadata shared)
                                    (Resolve_copy latest repository_data)"
    by (simp add: root_fault_guarantee_def)
  then have "repository_data_at (root_store shared) (generation (root_metadata shared)) = Some repository_data"
    by simp
  with local' show ?thesis by auto
qed

end
