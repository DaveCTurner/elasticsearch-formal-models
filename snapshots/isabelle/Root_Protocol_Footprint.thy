theory Root_Protocol_Footprint
  imports Root_Protocol_Contract Repository_Data_Footprints
begin

section \<open>The footprint of the root protocol\<close>

text \<open>
  The blobs the root protocol currently relies on (D14). The root protocol owns the safe
  generation, so its footprint has a permanent part and a part that lasts for one write. Each
  part is the blobs one conjunct of the rely keeps present:

  \<^item> @{const rely_root_roots_stay}: the root blobs of every generation from the safe generation up,
    which covers the expected root of a write in flight and the pending root it writes;
  \<^item> @{const rely_root_safe_data_stays}: the blobs the data of the safe generation reaches
    (@{const safe_generation_blobs}), which is the permanent footprint: it is the data every
    snapshot, restore and delete reads;
  \<^item> @{const rely_root_references_stay}: the blobs the data of the write in flight reaches, from the
    request to the commit, when the data becomes the safe data.

  The footprint reads the register (the safe generation, which fixes the first two parts), the
  blob store (the content of the root blob of the safe generation, to find its data, and the
  content of the shard blobs the data names, to find the data blobs below them) and the local
  write in flight. It does not read the ghosts. The first part is a set of names, present or not.
\<close>

definition root_kept_roots :: "generation \<Rightarrow> blob_name set"
  where "root_kept_roots safe_generation = {Index_generation_blob root_generation
                                            | root_generation. safe_generation \<le> root_generation}"

definition root_write_references :: "repository_blob_store \<Rightarrow> root_write option \<Rightarrow> blob_name set"
  where "root_write_references repository_store operation =
    (case operation of
       None \<Rightarrow> {}
     | Some operation \<Rightarrow>
         (case root_write_data operation of
            None \<Rightarrow> {}
          | Some repository_data \<Rightarrow> reachable_blobs repository_store repository_data))"

definition root_protects :: "root_local \<Rightarrow> root_shared \<Rightarrow> blob_name set"
  where "root_protects local shared =
    root_kept_roots (generation (root_metadata shared))
    \<union> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
    \<union> root_write_references (root_store shared) (root_operation local)"

lemma root_write_ok_references:
  assumes "root_write_ok repository_store metadata operation"
    and "root_write_data operation = Some repository_data"
  shows "references_present repository_store repository_data"
  using assms by (cases operation) auto

subsection \<open>Where the footprint changes\<close>

text \<open>A request adds exactly the blobs the data of the new write reaches.\<close>

lemma root_protects_start:
  assumes "root_start_write_index_gen repository_data expected local shared local' shared'"
  shows "root_protects local' shared'
          = root_protects local shared \<union> reachable_blobs (root_store shared) repository_data"
  using assms
  by (auto simp: root_start_write_index_gen_def root_protects_def root_write_references_def)

text \<open>
  The claim of the next generation changes the pending generation only. The footprint does not
  change.
\<close>

lemma root_protects_claim:
  assumes "root_set_pending_generation local shared local' shared'"
  shows "root_protects local' shared' = root_protects local shared"
  using assms
  by (auto simp: root_set_pending_generation_def set_pending_generation_task_def root_protects_def
      root_write_references_def)

text \<open>
  The check that the expected root exists reads the store and moves the write on, with its data.
  If the root is missing the write is on its way to the corruption detector and holds no data.
\<close>

lemma root_protects_ensure_exists:
  assumes "root_ensure_safe_generation_exists local shared local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof -
  from assms obtain repository_data expected new where
    op: "root_operation local = Some (Ensure_root_exists repository_data expected new)"
    and moved: "root_operation local' = Some (Write_root_blob repository_data expected new)
                \<or> root_operation local' = Some (Mark_root_corrupted expected)"
    and store: "root_store shared' = root_store shared"
    and register: "root_metadata shared' = root_metadata shared"
    by (auto simp: root_ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  from moved show ?thesis
    by (auto simp: root_protects_def root_write_references_def store register op)
qed

text \<open>The corruption detector is unreachable: the guarantee has no state at that position.\<close>

lemma root_mark_repo_corrupted_unreachable:
  assumes "root_mark_repo_corrupted local shared local' shared'"
    and "root_guarantee local shared"
  shows False
proof -
  from assms(1) obtain expected where "root_operation local = Some (Mark_root_corrupted expected)"
    by (auto simp: root_mark_repo_corrupted_def)
  from root_guarantee_operation[OF assms(2) this] show False by simp
qed

text \<open>
  The write of the new root blob changes the store at the root blob of the generation it claimed,
  which is above the safe generation. The data of the safe generation and what it reaches do not
  change, and nor do the blobs the write's own data reaches (a root blob is no shard blob, and
  names nothing). The write moves to its commit, or ends if the blob was there.
\<close>

lemma root_protects_write_root_blob:
  assumes "root_write_index_blob local shared local' shared'"
    and "root_guarantee local shared"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof -
  from assms(1) obtain repository_data expected new response where
    op: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and wrote: "(response, root_store shared') \<in>
                  write_blob
                      True
                      (Index_generation_blob new)
                      (Repository_data_blob repository_data)
                      (root_store shared)"
    and local': "root_operation local' = (case response of
                                           Write_succeeded \<Rightarrow> Some (Commit_root
                                                                       repository_data
                                                                       expected
                                                                       new)
                                         | Already_exists \<Rightarrow> None)"
    and register: "root_metadata shared' = root_metadata shared"
    by (auto simp: root_write_index_blob_def)
  from root_guarantee_operation[OF assms(2) op]
  have expected: "expected = generation (root_metadata shared)" and below: "expected < new"
    by simp_all
  have frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob new
                \<longrightarrow> root_store shared' blob_name = root_store shared blob_name"
    using wrote by (auto simp: write_blob_def write_blob_effect_def)
  have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                  \<longrightarrow> root_store shared' blob_name = root_store shared blob_name"
  proof (intro allI impI)
    fix blob_name
    assume "blob_shard blob_name \<noteq> None"
    then have "blob_name \<noteq> Index_generation_blob new" by auto
    with frame show "root_store shared' blob_name = root_store shared blob_name" by blast
  qed
  have safe: "safe_generation_blobs (root_store shared') (generation (root_metadata shared))
                = safe_generation_blobs (root_store shared) (generation (root_metadata shared))"
  proof -
    from expected below have "generation (root_metadata shared) \<noteq> new" by simp
    with frame have "repository_data_at (root_store shared') (generation (root_metadata shared))
                      = repository_data_at (root_store shared) (generation (root_metadata shared))"
      by (intro repository_data_at_same_root) simp
    then show ?thesis
      using reachable_blobs_same_outside_shards[OF outside]
      by (simp add: safe_generation_blobs_def split: option.splits)
  qed
  have "root_write_references (root_store shared') (root_operation local')
          \<subseteq> root_write_references (root_store shared) (root_operation local)"
    using op local' reachable_blobs_same_outside_shards[OF outside]
    by (cases response) (auto simp: root_write_references_def)
  then show ?thesis
    using safe register by (auto simp: root_protects_def)
qed

text \<open>
  The commit makes the data of the write the data of the safe generation. What the data reaches was
  in the footprint as the write's references, and is now the safe data. The roots from the new safe
  generation up are among those from the old one. The footprint does not grow.
\<close>

lemma root_protects_commit:
  assumes "root_set_safe_generation new local shared local' shared'"
    and "root_guarantee local shared"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof -
  from assms(1) obtain repository_data expected metadata' where
    op: "root_operation local = Some (Commit_root repository_data expected new)"
    and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
    and local': "root_operation local' = None"
    and store: "root_store shared' = root_store shared"
    and register: "root_metadata shared' = metadata'"
    by (auto simp: root_set_safe_generation_def)
  note ok = root_guarantee_operation[OF assms(2) op, unfolded root_write_ok.simps]
  from ok have expected: "expected = generation (root_metadata shared)"
    and pending: "new = pending_generation (root_metadata shared)"
    and below: "expected < new"
    and root: "root_store shared (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    by blast+
  from assms(2) have "empty_repo_gen \<le> generation (root_metadata shared)"
    by (simp add: root_guarantee_def generations_ordered_def)
  with expected below have not_empty: "new \<noteq> empty_repo_gen" by simp
  from task expected pending have metadata': "generation metadata' = new"
    by (simp add: set_safe_generation_task_def split: if_splits)
  have data: "repository_data_at (root_store shared) new = Some repository_data"
    using root not_empty by (simp add: repository_data_at_def)
  show ?thesis
  proof
    fix blob_name
    assume "blob_name \<in> root_protects local' shared'"
    then consider
        (roots) "blob_name \<in> root_kept_roots new"
      | (safe) "blob_name \<in> safe_generation_blobs (root_store shared) new"
      using local' store register metadata'
      by (auto simp: root_protects_def root_write_references_def)
    then show "blob_name \<in> root_protects local shared"
    proof cases
      case roots
      with expected below show ?thesis by (auto simp: root_protects_def root_kept_roots_def)
    next
      case safe
      with data have "blob_name \<in> reachable_blobs (root_store shared) repository_data"
        by (simp add: safe_generation_blobs_def)
      with op show ?thesis by (auto simp: root_protects_def root_write_references_def)
    qed
  qed
qed

subsection \<open>The footprint under the environment\<close>

text \<open>
  The footprint is stable under any step that satisfies the rely (D14): the same set after the
  step as before it. It needs the guarantee for the facts that make the sets well defined: the
  data of the safe generation and the data of the write in flight have their references present,
  so that the rely, which keeps present blobs present, keeps what they reach the same.
\<close>

lemma root_protects_stable_after_rely:
  assumes "root_rely local shared shared'" and "root_guarantee local shared"
  shows "root_protects local shared' = root_protects local shared"
proof -
  from assms(1) have register: "rely_root_register_unchanged shared shared'"
    and write_once: "rely_root_blobs_write_once shared shared'"
    and roots_stay: "rely_root_roots_stay shared shared'"
    and safe_stays: "rely_root_safe_data_stays shared shared'"
    and references_stay: "rely_root_references_stay local shared shared'"
    by (simp_all add: root_rely_def)
  from write_once have once: "blobs_write_once (root_store shared) (root_store shared')"
    by (simp add: rely_root_blobs_write_once_def blobs_write_once_def)
  from register have same_generation: "generation (root_metadata shared') = generation (root_metadata shared)"
    by (simp add: rely_root_register_unchanged_def)
  from assms(2) have "intact (root_store shared) (generation (root_metadata shared))"
    by (simp add: root_guarantee_def root_safe_generation_intact_def)
  then obtain safe_data where
    safe_at: "repository_data_at (root_store shared) (generation (root_metadata shared)) = Some safe_data"
    and safe_present: "references_present (root_store shared) safe_data"
    by (auto simp: intact_def references_present_def)
  have safe_same: "safe_generation_blobs (root_store shared') (generation (root_metadata shared))
                    = safe_generation_blobs (root_store shared) (generation (root_metadata shared))"
  proof -
    have "repository_data_at (root_store shared') (generation (root_metadata shared)) = Some safe_data"
    proof (rule repository_data_at_stable[OF once safe_at])
      show "generation (root_metadata shared) \<noteq> empty_repo_gen
              \<longrightarrow> root_store shared' (Index_generation_blob (generation (root_metadata shared))) \<noteq> None"
      proof
        assume not_empty: "generation (root_metadata shared) \<noteq> empty_repo_gen"
        from root_blob_data[OF safe_at not_empty]
        have "root_store shared (Index_generation_blob (generation (root_metadata shared))) \<noteq> None" by simp
        with roots_stay show "root_store shared' (Index_generation_blob (generation (root_metadata shared))) \<noteq> None"
          by (auto simp: rely_root_roots_stay_def)
      qed
    qed
    moreover have "reachable_blobs (root_store shared') safe_data = reachable_blobs (root_store shared) safe_data"
    proof (rule reachable_blobs_stable[OF once safe_present])
      show "\<forall>blob_name \<in> reachable_blobs (root_store shared) safe_data.
              root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
        using safe_stays safe_at by (simp add: rely_root_safe_data_stays_def safe_generation_blobs_def)
    qed
    ultimately show ?thesis using safe_at by (simp add: safe_generation_blobs_def)
  qed
  have write_same: "root_write_references (root_store shared') (root_operation local)
                      = root_write_references (root_store shared) (root_operation local)"
  proof (cases "root_operation local")
    case None
    then show ?thesis by (simp add: root_write_references_def)
  next
    case (Some operation)
    note in_flight = Some
    show ?thesis
    proof (cases "root_write_data operation")
      case None
      with in_flight show ?thesis by (simp add: root_write_references_def)
    next
      case (Some repository_data)
      from root_guarantee_operation[OF assms(2) in_flight]
      have "root_write_ok (root_store shared) (root_metadata shared) operation" .
      from root_write_ok_references[OF this Some]
      have present: "references_present (root_store shared) repository_data" .
      have "reachable_blobs (root_store shared') repository_data
              = reachable_blobs (root_store shared) repository_data"
      proof (rule reachable_blobs_stable[OF once present])
        show "\<forall>blob_name \<in> reachable_blobs (root_store shared) repository_data.
                root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
          using references_stay in_flight Some by (auto simp: rely_root_references_stay_def)
      qed
      with in_flight Some show ?thesis by (simp add: root_write_references_def)
    qed
  qed
  show ?thesis
    unfolding root_protects_def same_generation safe_same write_same ..
qed

subsection \<open>Removing blobs never grows the footprint\<close>

lemma root_protects_removed:
  assumes "blobs_removed (root_store shared) repository_store'"
  shows "root_protects local (shared\<lparr>root_store := repository_store'\<rparr>) \<subseteq> root_protects local shared"
proof
  fix blob_name
  assume "blob_name \<in> root_protects local (shared\<lparr>root_store := repository_store'\<rparr>)"
  then consider
      (roots) "blob_name \<in> root_kept_roots (generation (root_metadata shared))"
    | (safe) "blob_name \<in> safe_generation_blobs repository_store' (generation (root_metadata shared))"
    | (in_flight) "blob_name \<in> root_write_references repository_store' (root_operation local)"
    by (auto simp: root_protects_def)
  then show "blob_name \<in> root_protects local shared"
  proof cases
    case roots
    then show ?thesis by (simp add: root_protects_def)
  next
    case safe
    then obtain repository_data where
      at': "repository_data_at repository_store' (generation (root_metadata shared)) = Some repository_data"
      and member: "blob_name \<in> reachable_blobs repository_store' repository_data"
      by (auto simp: safe_generation_blobs_def split: option.splits)
    from repository_data_at_removed[OF assms at'] reachable_blobs_removed[OF assms] member
    show ?thesis by (auto simp: root_protects_def safe_generation_blobs_def)
  next
    case in_flight
    then obtain operation repository_data where
      op: "root_operation local = Some operation"
      and data: "root_write_data operation = Some repository_data"
      and member: "blob_name \<in> reachable_blobs repository_store' repository_data"
      by (auto simp: root_write_references_def split: option.splits)
    from member reachable_blobs_removed[OF assms]
    have "blob_name \<in> reachable_blobs (root_store shared) repository_data" by blast
    with op data show ?thesis by (auto simp: root_protects_def root_write_references_def)
  qed
qed

text \<open>The form the removal component's assumption takes.\<close>

lemma root_protects_shrink_on_removal:
  "root_protects local (shared\<lparr>root_store := delete_blobs_effect blob_names (root_store shared)\<rparr>)
     \<subseteq> root_protects local shared"
  by (rule root_protects_removed[OF delete_blobs_effect_removed])

subsection \<open>The footprint and the rely\<close>

text \<open>
  The three conjuncts of the rely that say that blobs stay are the footprint staying present: a
  step of the environment satisfies them exactly when it removes no blob of the footprint. With
  @{text root_protects_shrink_on_removal} this is what discharges the removal component's
  guarantee for the root protocol's blobs.
\<close>

lemma root_rely_stays_iff_protects:
  "(rely_root_roots_stay shared shared'
    \<and> rely_root_safe_data_stays shared shared'
    \<and> rely_root_references_stay local shared shared')
   = (\<forall>blob_name \<in> root_protects local shared.
        root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None)"
proof
  assume "rely_root_roots_stay shared shared'
          \<and> rely_root_safe_data_stays shared shared'
          \<and> rely_root_references_stay local shared shared'"
  then show "\<forall>blob_name \<in> root_protects local shared.
               root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
    by (auto simp: root_protects_def root_kept_roots_def rely_root_roots_stay_def
        rely_root_safe_data_stays_def rely_root_references_stay_def root_write_references_def
        split: option.splits)
next
  assume stays: "\<forall>blob_name \<in> root_protects local shared.
                   root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
  have "rely_root_roots_stay shared shared'"
    using stays by (auto simp: root_protects_def root_kept_roots_def rely_root_roots_stay_def)
  moreover have "rely_root_safe_data_stays shared shared'"
    using stays by (auto simp: root_protects_def rely_root_safe_data_stays_def)
  moreover have "rely_root_references_stay local shared shared'"
    using stays by (auto simp: root_protects_def rely_root_references_stay_def root_write_references_def)
  ultimately show "rely_root_roots_stay shared shared'
                   \<and> rely_root_safe_data_stays shared shared'
                   \<and> rely_root_references_stay local shared shared'" by blast
qed

end
