theory Protection_Invariants
  imports Integrity_Write_Index_Gen
begin

section \<open>Protection of the blobs that readers and operations in flight still need\<close>

text \<open>
  A finalize hands a cleanup the list of blobs to delete: the root blobs of the generations it
  replaced and the shard generation blobs its new data no longer names. The cleanup runs later, in
  a separate task, and by then the next snapshot may have started. This family says that no blob
  of a pending cleanup's list is one that anything still needs, and that the list stays that way
  while the repository moves on.

  Everything that reads or references a root blob or a shard generation blob is in this
  definition of the protected blobs: the master reads the root blob of the safe generation and
  the blobs that data references, a shard snapshot reads the shard generation blob that the
  cluster state assigned to it and has written the one it will report, and a finalize in flight
  is about to write data that names its shards' new generations.
\<close>

subsection \<open>The protected blobs\<close>

text \<open>
  The shard generation blob that a shard snapshot record reads or has written: the previous one
  while it is still to be read, the new one from the moment it is written.
\<close>

primrec shard_record_generation_blobs :: "snapshot_shard \<Rightarrow> blob_name set"
  where "shard_record_generation_blobs (Read_shard_generation snapshot index shard previous) =
    {Shard_generation_blob index shard previous}"
  | "shard_record_generation_blobs (Write_shard_generation_blob snapshot index shard history) = {}"
  | "shard_record_generation_blobs (Write_data_blobs snapshot index shard new files outstanding) =
    {Shard_generation_blob index shard new}"
  | "shard_record_generation_blobs (Report_shard_generation snapshot index shard new) =
    {Shard_generation_blob index shard new}"

text \<open>
  The shard generation blobs named by the statuses of a snapshot in progress: the generation a
  shard is assigned to build on, and the one it has reported.
\<close>

definition status_generation_blobs :: "shard_statuses \<Rightarrow> blob_name set"
  where "status_generation_blobs statuses =
    {Shard_generation_blob index shard uuid |index shard uuid. statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
                                             \<or> statuses (index, shard) = Some (Shard_success (Shard_generation uuid))}"

text \<open>The blobs that the data a finalize is writing references.\<close>

definition finalize_protected_blobs :: "finalize_snapshot \<Rightarrow> blob_name set"
  where "finalize_protected_blobs operation =
    (\<Union>position \<in> set_option (protocol_position operation).
       \<Union>repository_data \<in> set_option (operation_repository_data position).
         referenced_blobs repository_data)"

text \<open>
  The blobs no cleanup may remove: the root blob of the safe generation, the blobs the data of the
  safe generation references, the shard generation blobs of the shard snapshots and of the
  snapshots in progress, and the blobs the data of a finalize in flight references.
\<close>

definition protected_blobs :: "system_state \<Rightarrow> blob_name set"
  where "protected_blobs state =
    insert (Index_generation_blob (generation (repository_metadata state)))
      (referenced_blobs
         (existing_repository_data (blob_store state) (generation (repository_metadata state)))
       \<union> (\<Union>record \<in> ran (shard_in_flight state). shard_record_generation_blobs record)
       \<union> (\<Union>statuses \<in> ran (snapshots_in_progress state). status_generation_blobs statuses)
       \<union> (\<Union>operation \<in> set_option (in_flight state). finalize_protected_blobs operation))"

subsection \<open>Clauses\<close>

text \<open>
  Every blob that a pending cleanup has still to delete is of a kind a cleanup removes, and is not
  a protected blob. The next snapshot may start while the cleanup is pending: it reads the
  generation the data of the safe generation records, which is protected, and writes new names.
\<close>

definition cleanup_blobs_removable :: "system_state \<Rightarrow> bool"
  where "cleanup_blobs_removable state =
    (\<forall>cleanup \<in> cleanup_in_flight state. \<forall>blob_name \<in> cleanup_outstanding cleanup.
       cleanup_blob blob_name \<and> blob_name \<notin> protected_blobs state)"

text \<open>
  What keeps the list unprotected as the repository moves on. A shard generation in the list has a
  UUID that was chosen before, so no later operation chooses it again, and a root blob in the list
  is of a generation below the safe one, which only grows.
\<close>

definition cleanup_blobs_superseded :: "system_state \<Rightarrow> bool"
  where "cleanup_blobs_superseded state =
    (\<forall>cleanup \<in> cleanup_in_flight state. \<forall>blob_name \<in> cleanup_outstanding cleanup.
       (\<forall>index shard uuid. blob_name = Shard_generation_blob index shard uuid
          \<longrightarrow> uuid \<in> used_uuids state)
       \<and> (\<forall>old. blob_name = Index_generation_blob old
            \<longrightarrow> old < generation (repository_metadata state)))"

definition protection_invariant :: "system_state \<Rightarrow> bool"
  where "protection_invariant state =
    (cleanup_blobs_removable state \<and> cleanup_blobs_superseded state)"

lemma protection_invariant_initial: "initial_state state \<Longrightarrow> protection_invariant state"
  by (simp add: initial_state_def protection_invariant_def cleanup_blobs_removable_def
      cleanup_blobs_superseded_def)

subsection \<open>Preservation by the rules\<close>

text \<open>What the protected blobs contain.\<close>

lemma protected_blobs_root:
  "Index_generation_blob (generation (repository_metadata state)) \<in> protected_blobs state"
  by (simp add: protected_blobs_def)

lemma protected_blobs_referenced:
  "referenced_blobs
     (existing_repository_data (blob_store state) (generation (repository_metadata state)))
   \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

lemma protected_blobs_shard_record:
  "shard_record \<in> ran (shard_in_flight state)
    \<Longrightarrow> shard_record_generation_blobs shard_record \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

lemma protected_blobs_status:
  "statuses \<in> ran (snapshots_in_progress state)
    \<Longrightarrow> status_generation_blobs statuses \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

lemma protected_blobs_finalize:
  "in_flight state = Some operation
    \<Longrightarrow> finalize_protected_blobs operation \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

text \<open>
  A step that leaves the cleanups alone, does not lower the safe generation, and protects further
  only blobs that no cleanup lists (blobs of other kinds, and fresh shard generation UUIDs, which
  differ from every UUID the cleanups name because those were chosen before), preserves both
  clauses.
\<close>

lemma protection_invariant_step:
  assumes "protection_invariant state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "used_uuids state \<subseteq> used_uuids state'"
    and "generation (repository_metadata state) \<le> generation (repository_metadata state')"
    and "\<And>blob_name. blob_name \<in> protected_blobs state' \<Longrightarrow> blob_name \<notin> protected_blobs state
           \<Longrightarrow> \<not> cleanup_blob blob_name
             \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                   \<and> uuid \<notin> used_uuids state)"
  shows "protection_invariant state'"
proof -
  from assms(1) have removable: "cleanup_blobs_removable state"
    and superseded: "cleanup_blobs_superseded state"
    by (simp_all add: protection_invariant_def)
  have "cleanup_blobs_removable state'"
    unfolding cleanup_blobs_removable_def
  proof (intro ballI)
    fix cleanup blob_name
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
    from cleanup assms(2) have old: "cleanup \<in> cleanup_in_flight state" by simp
    from removable old member have kind: "cleanup_blob blob_name"
      and unprotected: "blob_name \<notin> protected_blobs state"
      by (auto simp: cleanup_blobs_removable_def)
    have "blob_name \<notin> protected_blobs state'"
    proof
      assume "blob_name \<in> protected_blobs state'"
      from assms(5)[OF this unprotected] kind obtain index shard uuid where
        name: "blob_name = Shard_generation_blob index shard uuid"
        and fresh: "uuid \<notin> used_uuids state"
        by blast
      from superseded old member name have "uuid \<in> used_uuids state"
        by (auto simp: cleanup_blobs_superseded_def)
      with fresh show False by simp
    qed
    with kind show "cleanup_blob blob_name \<and> blob_name \<notin> protected_blobs state'" by simp
  qed
  moreover have "cleanup_blobs_superseded state'"
    unfolding cleanup_blobs_superseded_def
  proof (intro ballI conjI allI impI)
    fix cleanup blob_name index shard uuid
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Shard_generation_blob index shard uuid"
    from cleanup assms(2) have old: "cleanup \<in> cleanup_in_flight state" by simp
    from superseded old member name assms(3) show "uuid \<in> used_uuids state'"
      by (auto simp: cleanup_blobs_superseded_def)
  next
    fix cleanup blob_name old_generation
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Index_generation_blob old_generation"
    from cleanup assms(2) have old: "cleanup \<in> cleanup_in_flight state" by simp
    from superseded old member name assms(4) show
      "old_generation < generation (repository_metadata state')"
      by (fastforce simp: cleanup_blobs_superseded_def)
  qed
  ultimately show ?thesis by (simp add: protection_invariant_def)
qed

text \<open>The data of the safe generation depends on the root blob of the safe generation only.\<close>

lemma existing_repository_data_cong:
  "blob_store state' (Index_generation_blob root_generation)
    = blob_store state (Index_generation_blob root_generation)
    \<Longrightarrow> existing_repository_data (blob_store state') root_generation
        = existing_repository_data (blob_store state) root_generation"
  by (simp add: existing_repository_data_def repository_data_at_def)

text \<open>
  A step that changes no root blob and not the safe generation, and moves the records only to
  records that protect nothing beyond a set @{text extra}, protects nothing beyond the old
  protected blobs and @{text extra}.
\<close>

lemma protected_blobs_subset:
  assumes "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
             = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "\<And>shard_record. shard_record \<in> ran (shard_in_flight state')
           \<Longrightarrow> shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> extra"
    and "\<And>statuses. statuses \<in> ran (snapshots_in_progress state')
           \<Longrightarrow> status_generation_blobs statuses \<subseteq> protected_blobs state \<union> extra"
    and "\<And>operation. in_flight state' = Some operation
           \<Longrightarrow> finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> extra"
  shows "protected_blobs state' \<subseteq> protected_blobs state \<union> extra"
proof
  fix blob_name
  assume "blob_name \<in> protected_blobs state'"
  then consider
    "blob_name = Index_generation_blob (generation (repository_metadata state'))"
  | "blob_name \<in> referenced_blobs
         (existing_repository_data (blob_store state') (generation (repository_metadata state')))"
  | shard_record where "shard_record \<in> ran (shard_in_flight state')"
      and "blob_name \<in> shard_record_generation_blobs shard_record"
  | statuses where "statuses \<in> ran (snapshots_in_progress state')"
      and "blob_name \<in> status_generation_blobs statuses"
  | operation where "in_flight state' = Some operation"
      and "blob_name \<in> finalize_protected_blobs operation"
    by (auto simp: protected_blobs_def)
  then show "blob_name \<in> protected_blobs state \<union> extra"
  proof cases
    case 1
    with assms(2) show ?thesis by (simp add: protected_blobs_def)
  next
    case 2
    from assms(1,2) have "existing_repository_data (blob_store state') (generation (repository_metadata state'))
                          = existing_repository_data (blob_store state) (generation (repository_metadata state))"
      by (simp add: existing_repository_data_def repository_data_at_def)
    with 2 show ?thesis by (auto simp: protected_blobs_def)
  next
    case 3
    with assms(3) show ?thesis by blast
  next
    case 4
    with assms(4) show ?thesis by blast
  next
    case 5
    with assms(5) show ?thesis by blast
  qed
qed

lemma protection_invariant_subset:
  assumes "protection_invariant state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "used_uuids state \<subseteq> used_uuids state'"
    and "generation (repository_metadata state) \<le> generation (repository_metadata state')"
    and "protected_blobs state' \<subseteq> protected_blobs state"
  shows "protection_invariant state'"
  using assms protection_invariant_step by blast

lemma ran_update_cases:
  "shard_record \<in> ran (mapping(key \<mapsto> value)) \<Longrightarrow> shard_record = value \<or> shard_record \<in> ran mapping"
  by (auto simp: ran_def split: if_splits)

lemma ran_remove: "ran (mapping(key := None)) \<subseteq> ran mapping"
  by (auto simp: ran_def split: if_splits)

text \<open>
  When a step leaves a kind of record alone, that kind protects what it protected.
\<close>

lemma protected_blobs_shard_record_same:
  "shard_in_flight state' = shard_in_flight state
    \<Longrightarrow> shard_record \<in> ran (shard_in_flight state')
    \<Longrightarrow> shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> extra"
  using protected_blobs_shard_record by auto

lemma protected_blobs_status_same:
  "snapshots_in_progress state' = snapshots_in_progress state
    \<Longrightarrow> statuses \<in> ran (snapshots_in_progress state')
    \<Longrightarrow> status_generation_blobs statuses \<subseteq> protected_blobs state \<union> extra"
  using protected_blobs_status by auto

lemma protected_blobs_finalize_same:
  "in_flight state' = in_flight state
    \<Longrightarrow> in_flight state' = Some operation
    \<Longrightarrow> finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> extra"
proof -
  assume "in_flight state' = in_flight state" "in_flight state' = Some operation"
  then have "in_flight state = Some operation" by simp
  from protected_blobs_finalize[OF this] show ?thesis by blast
qed

text \<open>
  The start of a snapshot: its shards are assigned the generations the data of the safe generation
  records, which that data's references already protect.
\<close>

lemma start_snapshot_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_snapshot state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot shards repository_data in_progress' where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    and task: "(True, in_progress') = create_snapshot_task
                                          snapshot
                                          (initial_shard_statuses repository_data shards)
                                          (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  from task have in_progress': "in_progress'
      = (snapshots_in_progress state)(snapshot \<mapsto> initial_shard_statuses repository_data shards)"
    by (auto simp: create_snapshot_task_def split: if_splits)
  have initial: "status_generation_blobs (initial_shard_statuses repository_data shards)
                 \<subseteq> protected_blobs state"
  proof -
    have "status_generation_blobs (initial_shard_statuses repository_data shards)
          \<subseteq> referenced_blobs repository_data"
      by (auto simp: status_generation_blobs_def initial_shard_statuses_def referenced_blobs_def
          shard_generation_blobs_def split: if_splits option.splits)
    with read protected_blobs_referenced[of state]
    show ?thesis
      by (auto simp: existing_repository_data_def)
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
    proof -
      from that state' in_progress' have
        "statuses = initial_shard_statuses repository_data shards
         \<or> statuses \<in> ran (snapshots_in_progress state)"
        by (auto dest: ran_update_cases)
      with initial protected_blobs_status show ?thesis by auto
    qed
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma start_snapshot_shard_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_snapshot_shard state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard statuses previous where
    status: "snapshots_in_progress state snapshot = Some statuses"
    "statuses (index, shard) = Some (Shard_init previous)"
    and state': "state' = state\<lparr>
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> initial_shard_position snapshot index shard previous)
    \<rparr>"
    by (auto simp: start_snapshot_shard_def)
  have initial: "shard_record_generation_blobs (initial_shard_position snapshot index shard previous)
                 \<subseteq> protected_blobs state"
  proof (cases previous)
    case New_shard_generation
    then show ?thesis by simp
  next
    case (Shard_generation uuid)
    have "Shard_generation_blob index shard uuid \<in> status_generation_blobs statuses"
      using status Shard_generation by (auto simp: status_generation_blobs_def)
    moreover from status(1) have "statuses \<in> ran (snapshots_in_progress state)"
      by (auto simp: ran_def)
    ultimately show ?thesis
      using Shard_generation protected_blobs_status by auto
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = initial_shard_position snapshot index shard previous
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with initial protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma read_shard_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "read_shard_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard previous history repository_store' where
    read: "(Blob_content (Shard_generation_content history), repository_store')
           \<in> read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := repository_store',
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> Write_shard_generation_blob
                                                 snapshot
                                                 index
                                                 shard
                                                 history)
    \<rparr>"
    unfolding read_shard_generation_def by blast
  from read_blob_store[OF read] have store: "repository_store' = blob_store state" .
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_shard_generation_blob snapshot index shard history
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

text \<open>
  The write of the new shard generation blob. The record protects the new blob from here on. Its
  UUID is fresh, so it differs from every UUID a cleanup lists.
\<close>

lemma write_shard_generation_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_shard_generation_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard history new_generation reused new_files response
    repository_store' where
    fresh: "new_generation \<notin> used_uuids state"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
            (Shard_generation_content (history \<union> reused \<union> new_files))
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  (reused \<union> new_files)
                                                  {uuid. Stored_file uuid \<in> new_files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new_generation)
                             \<noteq> None),
      used_uuids       := used_uuids state
                          \<union> insert new_generation (data_file_uuid ` new_files)
    \<rparr>"
    unfolding write_shard_generation_blob_def by blast
  have store: "repository_store' = (blob_store state)
                  (Shard_generation_blob index shard new_generation
                   \<mapsto> Shard_generation_content (history \<union> reused \<union> new_files))"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state'
                \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_data_blobs
                                                snapshot
                                                index
                                                shard
                                                new_generation
                                                (reused \<union> new_files)
                                                {uuid. Stored_file uuid \<in> new_files}
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_step)
    show "cleanup_in_flight state' = cleanup_in_flight state" by (simp add: state')
    show "used_uuids state \<subseteq> used_uuids state'" by (auto simp: state')
    show "generation (repository_metadata state) \<le> generation (repository_metadata state')"
      by (simp add: state')
    show "\<not> cleanup_blob blob_name
          \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                \<and> uuid \<notin> used_uuids state)"
      if "blob_name \<in> protected_blobs state'" "blob_name \<notin> protected_blobs state" for blob_name
    proof -
      from that subset have "blob_name = Shard_generation_blob index shard new_generation" by blast
      with fresh show ?thesis by blast
    qed
  qed
qed

text \<open>
  The writes of data blobs and of the shard-level @{text "snap-"} blob keep the shard's generation
  blob and change no root blob.
\<close>

lemma write_data_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_data_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files outstanding uuid response
    repository_store' where
    written: "(response, repository_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  files
                                                  (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    and in_flight_record: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                            snapshot
                                                                            index
                                                                            shard
                                                                            new_generation
                                                                            files
                                                                            outstanding)"
    unfolding write_data_blob_def by blast
  have store: "repository_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_data_blobs
                                                snapshot
                                                index
                                                shard
                                                new_generation
                                                files
                                                (outstanding - {uuid})
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      moreover from in_flight_record have "Write_data_blobs
                                               snapshot
                                               index
                                               shard
                                               new_generation
                                               files
                                               outstanding
                                 \<in> ran (shard_in_flight state)"
        by (auto simp: ran_def)
      ultimately show ?thesis using protected_blobs_shard_record by fastforce
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma write_shard_snapshot_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files response repository_store' where
    in_flight_record: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                        snapshot
                                                                        index
                                                                        shard
                                                                        new_generation
                                                                        files
                                                                        {})"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Report_shard_generation
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot)
                             \<noteq> None)
    \<rparr>"
    unfolding write_shard_snapshot_blob_def by blast
  have store: "repository_store' = (blob_store state)
                  (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    using write_blob_overwrite[OF written] by simp
  have old: "Write_data_blobs snapshot index shard new_generation files {}
             \<in> ran (shard_in_flight state)"
    using in_flight_record by (auto simp: ran_def)
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record
                             = Report_shard_generation snapshot index shard new_generation
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record[OF old] protected_blobs_shard_record
      show ?thesis by fastforce
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

text \<open>
  The report: the shard's status records the generation its record protected, and the record
  goes.
\<close>

lemma report_shard_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "report_shard_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new succeeded in_progress' where
    in_flight_record: "shard_in_flight state (index, shard) = Some (Report_shard_generation
                                                                        snapshot
                                                                        index
                                                                        shard
                                                                        new)"
    and task: "(succeeded, in_progress') = report_shard_success_task
                                               snapshot
                                               index
                                               shard
                                               (Shard_generation new)
                                               (snapshots_in_progress state)"
    and state': "state' = state\<lparr>
      snapshots_in_progress := in_progress',
      shard_in_flight       := (shard_in_flight state)((index, shard) := None)
    \<rparr>"
    unfolding report_shard_generation_def by blast
  have old: "Report_shard_generation snapshot index shard new \<in> ran (shard_in_flight state)"
    using in_flight_record by (auto simp: ran_def)
  have status_subset: "status_generation_blobs statuses \<subseteq> protected_blobs state"
    if statuses: "statuses \<in> ran (snapshots_in_progress state')" for statuses
  proof -
    from statuses obtain other where other: "snapshots_in_progress state' other = Some statuses"
      by (auto simp: ran_def)
    show ?thesis
    proof (cases "snapshots_in_progress state other = snapshots_in_progress state' other")
      case True
      with other have "statuses \<in> ran (snapshots_in_progress state)" by (auto simp: ran_def)
      then show ?thesis by (rule protected_blobs_status)
    next
      case False
      with other task state' obtain current previous where
        current: "snapshots_in_progress state snapshot = Some current"
        "current (index, shard) = Some (Shard_init previous)"
        and in_progress': "in_progress' = (snapshots_in_progress state)
                    (snapshot \<mapsto> current((index, shard) \<mapsto> Shard_success (Shard_generation new)))"
        by (auto simp: report_shard_success_task_def split: option.splits shard_snapshot_status.splits
            if_splits)
      from False other state' in_progress' have other_is: "other = snapshot"
        and statuses_is: "statuses = current((index, shard) \<mapsto> Shard_success (Shard_generation new))"
        by (auto split: if_splits)
      show ?thesis
      proof
        fix blob_name
        assume "blob_name \<in> status_generation_blobs statuses"
        then obtain index' shard' uuid where name: "blob_name
                                                    = Shard_generation_blob index' shard' uuid"
          and status: "statuses (index', shard') = Some (Shard_init (Shard_generation uuid))
                       \<or> statuses (index', shard') = Some (Shard_success (Shard_generation uuid))"
          by (auto simp: status_generation_blobs_def)
        show "blob_name \<in> protected_blobs state"
        proof (cases "(index', shard') = (index, shard)")
          case True
          with status statuses_is have "uuid = new" by auto
          with name True protected_blobs_shard_record[OF old]
          show ?thesis by auto
        next
          case False
          with status statuses_is have "current (index', shard') = Some (Shard_init (Shard_generation uuid))
                                        \<or> current (index', shard') = Some (Shard_success (Shard_generation uuid))"
            by auto
          moreover from current(1) have "current \<in> ran (snapshots_in_progress state)"
            by (auto simp: ran_def)
          ultimately have "blob_name \<in> status_generation_blobs current"
            using name by (auto simp: status_generation_blobs_def)
          with protected_blobs_status[of current state] \<open>current \<in> ran _\<close>
          show ?thesis by blast
        qed
      qed
    qed
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record \<in> ran (shard_in_flight state)"
        using ran_remove by fastforce
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      using status_subset[OF that] by auto
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

subsection \<open>The master's rules\<close>

text \<open>
  The master's operation protects the blobs of the data it is writing, and only from the position
  that carries the data. A move of the root-blob protocol that keeps the data keeps what it
  protects.
\<close>

lemma finalize_protected_blobs_protocol:
  "finalize_protected_blobs (Write_index_gen snapshot position)
    = (\<Union>repository_data \<in> set_option (operation_repository_data position).
         referenced_blobs repository_data)"
  by (simp add: finalize_protected_blobs_def)

lemma finalize_protected_blobs_early:
  "protocol_position operation = None \<Longrightarrow> finalize_protected_blobs operation = {}"
  by (simp add: finalize_protected_blobs_def)

lemma start_finalize_snapshot_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_finalize_snapshot state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected where
    state': "state' = state\<lparr>in_flight := Some (Get_repository_data snapshot generations expected)\<rparr>"
    by (auto simp: start_finalize_snapshot_def)
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (simp add: state')
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have "operation = Get_repository_data snapshot generations expected"
        by simp
      then show ?thesis by (simp add: finalize_protected_blobs_def)
    qed
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (simp_all add: state')
qed

lemma get_repository_data_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "get_repository_data state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas repository_store' where
    read: "if expected = empty_repo_gen
           then existing = empty_repository_data \<and> repository_store' = blob_store state
           else (Blob_content (Repository_data_blob existing), repository_store')
                \<in> read_blob (Index_generation_blob expected) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := repository_store',
      in_flight  := Some (Write_metadata_blobs
                              snapshot
                              generations
                              expected
                              existing
                              metas
                              (snapshot_metadata_blobs snapshot metas)),
      used_uuids := used_uuids state \<union> {uuid. \<exists>index. metas index = Some uuid}
    \<rparr>"
    unfolding get_repository_data_def by blast
  from read have store: "repository_store' = blob_store state"
    by (auto simp: read_blob_store split: if_splits)
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (simp add: state' store)
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have "operation = Write_metadata_blobs
                                             snapshot
                                             generations
                                             expected
                                             existing
                                             metas
                                             (snapshot_metadata_blobs snapshot metas)"
        by simp
      then show ?thesis by (simp add: finalize_protected_blobs_def)
    qed
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (auto simp: state')
qed

text \<open>
  The master's metadata writes are of its own snapshot's blobs, never a root blob, so the root of
  the safe generation stays.
\<close>

lemma write_metadata_blob_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "protection_invariant state"
    and "write_metadata_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas outstanding blob_name response
    repository_store' where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      in_flight        := Some (Write_metadata_blobs
                                    snapshot
                                    generations
                                    expected
                                    existing
                                    metas
                                    (outstanding - {blob_name})),
      blob_overwritten := (blob_overwritten state \<or> blob_store state blob_name \<noteq> None)
    \<rparr>"
    unfolding write_metadata_blob_def by blast
  from generation_invariant_confined[OF assms(1) in_flight] member
  have
    "blob_name \<in> snapshot_metadata_blobs snapshot metas" by auto
  then have not_root: "blob_name \<noteq> Index_generation_blob (generation (repository_metadata state))"
    by (auto simp: snapshot_metadata_blobs_def)
  have store: "repository_store' = (blob_store state)(blob_name \<mapsto> metadata_blob_content blob_name)"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using not_root by (simp add: state' store)
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have "operation = Write_metadata_blobs
                                             snapshot
                                             generations
                                             expected
                                             existing
                                             metas
                                             (outstanding - {blob_name})"
        by simp
      then show ?thesis by (simp add: finalize_protected_blobs_def)
    qed
  qed
  from assms(2) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (simp_all add: state')
qed

text \<open>
  The start of @{text writeIndexGen}: the data to write becomes the operation's. It is the existing
  data with the snapshot added, so its references are the existing data's, which are protected,
  the snapshot's own blobs, which are of kinds no cleanup lists, and the generations the shards
  reported, which the statuses protect.
\<close>

lemma start_write_index_gen_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "start_write_index_gen state state'"
  shows "protection_invariant state'"
proof -
  from assms(4) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
      in_flight := Some (Write_index_gen snapshot
                           (Set_pending_generation
                              (add_snapshot snapshot generations metas existing)
                              expected))
    \<rparr>"
    unfolding start_write_index_gen_def by blast
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(2) in_flight have operation:
    "in_progress_matches state snapshot generations"
    "repository_data_at (blob_store state) expected = Some existing"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  then obtain statuses where
    statuses: "snapshots_in_progress state snapshot = Some statuses"
    and generations: "generations = success_generations statuses"
    by (auto simp: in_progress_matches_def)
  from operation(2) generation have existing_is:
    "existing_repository_data (blob_store state) (generation (repository_metadata state)) = existing"
    by (simp add: existing_repository_data_def)
  have shard_blobs: "snapshot_shard_blobs snapshot generations \<subseteq> protected_blobs state
                                                              \<union> {blob_name. \<not> cleanup_blob blob_name}"
  proof
    fix blob_name
    assume "blob_name \<in> snapshot_shard_blobs snapshot generations"
    then consider index shard where "blob_name = Shard_snapshot_blob index shard snapshot"
      | index shard uuid where "blob_name = Shard_generation_blob index shard uuid"
          "generations (index, shard) = Some (Shard_generation uuid)"
      by (auto simp: snapshot_shard_blobs_def)
    then show "blob_name \<in> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
    proof cases
      case 1
      then show ?thesis by simp
    next
      case 2
      with generations statuses have "blob_name \<in> status_generation_blobs statuses"
        by (auto simp: status_generation_blobs_def success_generations_def
            split: option.splits shard_snapshot_status.splits)
      moreover from statuses have "statuses \<in> ran (snapshots_in_progress state)"
        by (auto simp: ran_def)
      ultimately show ?thesis using protected_blobs_status by blast
    qed
  qed
  have subset: "protected_blobs state'
                \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (simp add: state')
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record
          \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses
          \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation
          \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have operation_is: "operation = Write_index_gen snapshot
          (Set_pending_generation (add_snapshot snapshot generations metas existing) expected)"
        by simp
      have "finalize_protected_blobs operation
            \<subseteq> referenced_blobs (add_snapshot snapshot generations metas existing)"
        using operation_is by (simp add: finalize_protected_blobs_protocol)
      also have "\<dots> \<subseteq> referenced_blobs existing \<union> snapshot_metadata_blobs snapshot metas
                        \<union> snapshot_shard_blobs snapshot generations"
        by (rule referenced_blobs_add_snapshot)
      also have "\<dots> \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      proof -
        have "referenced_blobs existing \<subseteq> protected_blobs state"
          using protected_blobs_referenced[of state] existing_is by simp
        moreover have "snapshot_metadata_blobs snapshot metas \<subseteq> {blob_name. \<not> cleanup_blob blob_name}"
          by (auto simp: snapshot_metadata_blobs_def)
        ultimately show ?thesis using shard_blobs by blast
      qed
      finally show ?thesis .
    qed
  qed
  from assms(3) show ?thesis
  proof (rule protection_invariant_step)
    show "cleanup_in_flight state' = cleanup_in_flight state" by (simp add: state')
    show "used_uuids state \<subseteq> used_uuids state'" by (simp add: state')
    show "generation (repository_metadata state) \<le> generation (repository_metadata state')"
      by (simp add: state')
    show "\<not> cleanup_blob blob_name
          \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                \<and> uuid \<notin> used_uuids state)"
      if "blob_name \<in> protected_blobs state'" "blob_name \<notin> protected_blobs state" for blob_name
      using that subset by blast
  qed
qed

text \<open>
  A step of the root-blob protocol that changes the pending generation or writes a blob other than
  the safe generation's root blob, and moves the operation to a position whose data is the old
  one or none, keeps the cleanups protected.
\<close>

lemma protocol_move_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "in_flight state = Some (Write_index_gen snapshot position)"
    and "in_flight state' = None
         \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                        \<and> set_option (operation_repository_data position')
                          \<subseteq> set_option (operation_repository_data position))"
    and "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "shard_in_flight state' = shard_in_flight state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "used_uuids state' = used_uuids state"
  shows "protection_invariant state'"
proof -
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (rule assms(4))
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (rule assms(5))
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF assms(6) that])
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF assms(7) that])
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from assms(3) that obtain position' where
        operation_is: "operation = Write_index_gen snapshot position'"
        and data: "set_option (operation_repository_data position')
                   \<subseteq> set_option (operation_repository_data position)"
        by auto
      have "finalize_protected_blobs operation
            \<subseteq> finalize_protected_blobs (Write_index_gen snapshot position)"
        using data by (auto simp: operation_is finalize_protected_blobs_protocol)
      also have "\<dots> \<subseteq> protected_blobs state"
        by (rule protected_blobs_finalize[OF assms(2)])
      finally show ?thesis by simp
    qed
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (simp_all add: assms(5,8,9))
qed

lemma set_pending_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "set_pending_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and task: "(new, metadata') = set_pending_generation_task (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    unfolding set_pending_generation_def by blast
  from task have generation: "generation metadata' = generation (repository_metadata state)"
    by (simp add: set_pending_generation_task_def)
  show ?thesis
    by (rule protocol_move_preserves_protection_invariant[OF assms(1) in_flight])
      (use state' generation in simp_all)
qed

lemma ensure_safe_generation_exists_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    and step: "if expected = empty_repo_gen
          then state' = state\<lparr>
                 in_flight := Some (Write_index_gen snapshot
                                      (Write_index_blob repository_data expected new))
               \<rparr>
          else \<exists>exists repository_store'.
                 (exists, repository_store') \<in> blob_exists (Index_generation_blob expected) (blob_store state)
                 \<and> state' = state\<lparr>
                   blob_store := repository_store',
                   in_flight  := Some (Write_index_gen snapshot
                                         (if exists
                                          then Write_index_blob repository_data expected new
                                          else Mark_repo_corrupted expected))
                 \<rparr>"
    unfolding ensure_safe_generation_exists_def by blast
  show ?thesis
  proof (rule protocol_move_preserves_protection_invariant[OF assms(1) in_flight])
    from step show "in_flight state' = None
                    \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                                   \<and> set_option (operation_repository_data position')
                                     \<subseteq> set_option (operation_repository_data
                                           (Ensure_safe_generation_exists
                                                repository_data
                                                expected
                                                new)))"
      by (auto split: if_splits)
    from step show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (auto dest: blob_exists_store split: if_splits)
    from step show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (cases "expected = empty_repo_gen") auto
    from step show "shard_in_flight state' = shard_in_flight state"
      by (cases "expected = empty_repo_gen") auto
    from step show "snapshots_in_progress state' = snapshots_in_progress state"
      by (cases "expected = empty_repo_gen") auto
    from step show "cleanup_in_flight state' = cleanup_in_flight state"
      by (cases "expected = empty_repo_gen") auto
    from step show "used_uuids state' = used_uuids state"
      by (cases "expected = empty_repo_gen") auto
  qed
qed

lemma mark_repo_corrupted_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows "protection_invariant state'"
  using mark_repo_corrupted_impossible[OF assms] ..

text \<open>
  The write of the new root blob is at a generation above the safe one, so it leaves the safe
  generation's root alone. @{text "index.latest"} is not a blob any cleanup lists.
\<close>

lemma write_index_blob_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "protection_invariant state"
    and "write_index_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(3) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and written: "(response, repository_store') \<in> write_blob
                                                      True
                                                      (Index_generation_blob new)
                                                      (Repository_data_blob repository_data)
                                                      (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := repository_store',
      in_flight                := (case response of
                                     Write_succeeded \<Rightarrow>
                                       Some (Write_index_gen snapshot
                                               (Write_index_latest repository_data expected new))
                                   | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state \<or> response = Already_exists),
      written_repository_data  := (case response of
                                    Write_succeeded \<Rightarrow>
                                      (written_repository_data state)(new \<mapsto> repository_data)
                                  | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    unfolding write_index_blob_def by blast
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and above: "expected < new" by simp_all
  have store: "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
               = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
  proof -
    from written have "repository_store' = blob_store state
                       \<or> repository_store' = (blob_store state)
                            (Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
      by (auto simp: write_blob_def write_blob_effect_def split: if_splits)
    with above generation show ?thesis by (auto simp: state')
  qed
  show ?thesis
  proof (rule protocol_move_preserves_protection_invariant[OF assms(2) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                         \<and> set_option (operation_repository_data position')
                           \<subseteq> set_option (operation_repository_data
                                 (Write_index_blob repository_data expected new)))"
      by (cases response) (simp_all add: state')
  qed (use store state' in simp_all)
qed

lemma write_index_latest_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_index_latest state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_latest repository_data expected new))"
    and written: "(response, repository_store') \<in> write_blob
                                                      False
                                                      Index_latest_blob
                                                      (Index_latest_generation new)
                                                      (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := repository_store',
      in_flight  := Some (Write_index_gen snapshot (Set_safe_generation repository_data expected new))
    \<rparr>"
    unfolding write_index_latest_def by blast
  have store: "repository_store' = (blob_store state)(Index_latest_blob \<mapsto> Index_latest_generation new)"
    using write_blob_overwrite[OF written] by simp
  show ?thesis
    by (rule protocol_move_preserves_protection_invariant[OF assms(1) in_flight])
      (use store state' in simp_all)
qed

subsection \<open>The step that creates a cleanup and the step that runs one\<close>

lemma add_cleanup_member:
  "cleanup \<in> add_cleanup outstanding cleanups
    \<Longrightarrow> cleanup \<in> cleanups \<or> cleanup = Delete_old_metadata_blobs outstanding"
  by (auto simp: add_cleanup_def split: if_splits)

lemma add_cleanup_subset:
  "cleanup \<in> cleanups \<Longrightarrow> cleanup \<in> add_cleanup outstanding cleanups"
  by (auto simp: add_cleanup_def)

lemma referenced_blobs_not_root: "Index_generation_blob old \<notin> referenced_blobs repository_data"
  by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def)

lemma ran_empty: "(\<And>key. mapping key = None) \<Longrightarrow> ran mapping = {}"
  by (auto simp: ran_def)

text \<open>
  The last step of @{text writeIndexGen} moves the safe generation to the new root, fixes the
  cleanup's list, and ends the operation and the snapshot. The old cleanups' blobs are protected
  against the data written, which the new root holds, and are of generations below the new one.
  The new list holds the generations below the new one and the shard generations the new data no
  longer names, which were present in the data at the safe generation, so their UUIDs were chosen
  earlier.
\<close>

lemma set_safe_generation_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "set_safe_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(4) obtain snapshot repository_data expected new succeeded metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata      := metadata',
      in_flight                := None,
      snapshots_in_progress    := (if succeeded
                                   then complete_snapshot_task snapshot (snapshots_in_progress state)
                                   else snapshots_in_progress state),
      finalized                := (if succeeded then insert snapshot (finalized state)
                                   else finalized state),
      finalization_generations := (if succeeded
                                then (finalization_generations state)(snapshot \<mapsto> new)
                                else finalization_generations state),
      cleanup_in_flight        := (if succeeded
                                   then add_cleanup
                                          (cleanup_old_metadata_blobs
                                               expected
                                               new
                                               (existing_repository_data (blob_store state) expected)
                                               repository_data)
                                          (cleanup_in_flight state)
                                   else cleanup_in_flight state)
    \<rparr>"
    unfolding set_safe_generation_def by blast
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and pending: "pending_generation (repository_metadata state) = new"
    and above: "expected < new" by simp_all
  from task generation pending have succeeded: succeeded
    and metadata': "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
    by (simp_all add: set_safe_generation_task_def)
  note only = set_safe_generation_only_snapshot[OF assms(2) in_flight]
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and operation0: "operation_integrity state"
    by (rule integrity_invariantE)
  from operation0 in_flight have
    root: "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    by (auto simp: operation_integrity_def protocol_integrity_def)
  have store': "blob_store state' = blob_store state" using state' by simp
  have generation': "generation (repository_metadata state') = new"
    using state' metadata' by simp
  have records': "ran (shard_in_flight state') = {}"
    using state' only(2) by (intro ran_empty) simp
  have statuses': "ran (snapshots_in_progress state') = {}"
  proof (rule ran_empty)
    fix other
    show "snapshots_in_progress state' other = None"
    proof (cases "other = snapshot")
      case True
      then show ?thesis using state' succeeded by (simp add: complete_snapshot_task_def)
    next
      case False
      with only(1)[of other] have "snapshots_in_progress state other = None" by blast
      then show ?thesis using state' succeeded False by (simp add: complete_snapshot_task_def)
    qed
  qed
  have in_flight': "in_flight state' = None" using state' by simp
  have referenced_new: "referenced_blobs (existing_repository_data (blob_store state) new)
                        \<subseteq> referenced_blobs repository_data"
    using root by (auto simp: existing_repository_data_def repository_data_at_def
        empty_repository_data_def referenced_blobs_def shard_generation_blobs_def
        snapshot_references_def split: if_splits)
  have protected': "protected_blobs state'
                    \<subseteq> insert (Index_generation_blob new) (referenced_blobs repository_data)"
    using generation' store' records' statuses' in_flight' referenced_new
    by (auto simp: protected_blobs_def)
  from assms(3) have removable: "cleanup_blobs_removable state"
    and superseded: "cleanup_blobs_superseded state"
    by (simp_all add: protection_invariant_def)
  have written_unprotected: "blob_name \<in> referenced_blobs repository_data \<Longrightarrow> blob_name \<in> protected_blobs state"
    for blob_name
    using protected_blobs_finalize[OF in_flight] by (auto simp: finalize_protected_blobs_protocol)
  from intact0 generation have intact_expected: "intact (blob_store state) expected"
    by (simp add: safe_generation_intact_def)
  then obtain existing where
    existing: "repository_data_at (blob_store state) expected = Some existing"
    and existing_present: "reachable_blobs (blob_store state) existing \<subseteq> present_blobs (blob_store state)"
    by (auto simp: intact_def)
  from existing have existing_is: "existing_repository_data (blob_store state) expected = existing"
    by (simp add: existing_repository_data_def)
  have used: "stored_uuids (blob_store state) \<subseteq> used_uuids state"
    using generation_invariant_stored_uuids[OF assms(1)] .
  have "cleanup_blobs_removable state'"
    unfolding cleanup_blobs_removable_def
  proof (intro ballI)
    fix cleanup blob_name
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
    from cleanup state' succeeded have
      "cleanup \<in> add_cleanup
                   (cleanup_old_metadata_blobs
                        expected
                        new
                        (existing_repository_data (blob_store state) expected)
                        repository_data)
                   (cleanup_in_flight state)"
      by simp
    from add_cleanup_member[OF this] show
      "cleanup_blob blob_name \<and> blob_name \<notin> protected_blobs state'"
    proof
      assume old: "cleanup \<in> cleanup_in_flight state"
      from removable old member have kind: "cleanup_blob blob_name"
        and unprotected: "blob_name \<notin> protected_blobs state"
        by (auto simp: cleanup_blobs_removable_def)
      from superseded old member have below:
        "\<And>old_generation. blob_name = Index_generation_blob old_generation
           \<Longrightarrow> old_generation < expected"
        using generation by (auto simp: cleanup_blobs_superseded_def)
      have "blob_name \<notin> insert (Index_generation_blob new) (referenced_blobs repository_data)"
      proof
        assume "blob_name \<in> insert (Index_generation_blob new) (referenced_blobs repository_data)"
        then show False
        proof
          assume "blob_name = Index_generation_blob new"
          with below above show False by auto
        next
          assume "blob_name \<in> referenced_blobs repository_data"
          with written_unprotected unprotected show False by blast
        qed
      qed
      with kind protected' show ?thesis by blast
    next
      assume "cleanup = Delete_old_metadata_blobs
                           (cleanup_old_metadata_blobs
                                expected
                                new
                                (existing_repository_data (blob_store state) expected)
                                repository_data)"
      with member have listed: "blob_name \<in> cleanup_old_metadata_blobs
                                                expected
                                                new
                                                existing
                                                repository_data"
        using existing_is by simp
      then have kind: "cleanup_blob blob_name" by (rule cleanup_old_metadata_blobs_kind)
      have "blob_name \<notin> insert (Index_generation_blob new) (referenced_blobs repository_data)"
      proof (cases blob_name)
        case (Index_generation_blob old_generation)
        with listed above show ?thesis
          using cleanup_old_metadata_blobs_root_below referenced_blobs_not_root by fastforce
      next
        case (Shard_generation_blob index shard uuid)
        with listed cleanup_old_metadata_blobs_shard_generation(2)
        show ?thesis by auto
      qed (use kind in simp_all)
      with kind protected' show ?thesis by blast
    qed
  qed
  moreover have "cleanup_blobs_superseded state'"
    unfolding cleanup_blobs_superseded_def
  proof (intro ballI conjI allI impI)
    fix cleanup blob_name index shard uuid
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Shard_generation_blob index shard uuid"
    from cleanup state' succeeded have
      "cleanup \<in> add_cleanup
                   (cleanup_old_metadata_blobs
                        expected
                        new
                        (existing_repository_data (blob_store state) expected)
                        repository_data)
                   (cleanup_in_flight state)"
      by simp
    from add_cleanup_member[OF this] show "uuid \<in> used_uuids state'"
    proof
      assume old: "cleanup \<in> cleanup_in_flight state"
      with superseded member name show ?thesis using state' by (auto simp: cleanup_blobs_superseded_def)
    next
      assume "cleanup = Delete_old_metadata_blobs
                           (cleanup_old_metadata_blobs
                                expected
                                new
                                (existing_repository_data (blob_store state) expected)
                                repository_data)"
      with member name have "Shard_generation_blob index shard uuid
                              \<in> cleanup_old_metadata_blobs expected new existing repository_data"
        using existing_is by simp
      from cleanup_old_metadata_blobs_shard_generation(1)[OF this]
      have "Shard_generation_blob index shard uuid \<in> referenced_blobs existing"
        by (auto simp: referenced_blobs_def shard_generation_blobs_def)
      then have "Shard_generation_blob index shard uuid \<in> present_blobs (blob_store state)"
        using existing_present by (auto simp: reachable_blobs_def blob_closure_def)
      then have "uuid \<in> stored_uuids (blob_store state)"
        by (auto simp: stored_uuids_def present_blobs_def)
      with used show ?thesis using state' by auto
    qed
  next
    fix cleanup blob_name old_generation
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Index_generation_blob old_generation"
    from cleanup state' succeeded have
      "cleanup \<in> add_cleanup
                   (cleanup_old_metadata_blobs
                        expected
                        new
                        (existing_repository_data (blob_store state) expected)
                        repository_data)
                   (cleanup_in_flight state)"
      by simp
    from add_cleanup_member[OF this] show "old_generation < generation (repository_metadata state')"
    proof
      assume old: "cleanup \<in> cleanup_in_flight state"
      with superseded member name generation above
      show ?thesis
        using generation' by (fastforce simp: cleanup_blobs_superseded_def)
    next
      assume "cleanup = Delete_old_metadata_blobs
                           (cleanup_old_metadata_blobs
                                expected
                                new
                                (existing_repository_data (blob_store state) expected)
                                repository_data)"
      with member name have "Index_generation_blob old_generation
                              \<in> cleanup_old_metadata_blobs expected new existing repository_data"
        using existing_is by simp
      from cleanup_old_metadata_blobs_root_below[OF this]
      show ?thesis using generation' by simp
    qed
  qed
  ultimately show ?thesis by (simp add: protection_invariant_def)
qed

text \<open>
  One blob of a cleanup is deleted. The blob is of a kind no cleanup protects, and is not the
  root of the safe generation, so the data of the safe generation, which depends on that root
  only, is as before, and so is everything protected. The cleanup keeps its other blobs.
\<close>

lemma delete_old_metadata_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain outstanding blob_name response repository_store' where
    cleanup: "Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state"
    and member: "blob_name \<in> outstanding"
    and deleted: "(response, repository_store')
                  \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  from assms(1) cleanup member have unprotected: "blob_name \<notin> protected_blobs state"
    by (auto simp: protection_invariant_def cleanup_blobs_removable_def)
  have store: "repository_store' = (blob_store state)(blob_name := None)"
    using delete_blobs_single[OF deleted] .
  have root: "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
              = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    using unprotected protected_blobs_root[of state] store state' by auto
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (rule root)
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) have removable: "cleanup_blobs_removable state"
    and superseded: "cleanup_blobs_superseded state"
    by (simp_all add: protection_invariant_def)
  have "cleanup_blobs_removable state'"
    unfolding cleanup_blobs_removable_def
  proof (intro ballI)
    fix other blob
    assume other: "other \<in> cleanup_in_flight state'" and blob: "blob \<in> cleanup_outstanding other"
    from other state' have "other \<in> add_cleanup (outstanding - {blob_name})
                                         (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})"
      by simp
    from add_cleanup_member[OF this] blob show "cleanup_blob blob \<and> blob \<notin> protected_blobs state'"
    proof (elim disjE)
      assume "other \<in> cleanup_in_flight state - {Delete_old_metadata_blobs outstanding}"
      with removable blob show ?thesis using subset by (auto simp: cleanup_blobs_removable_def)
    next
      assume "other = Delete_old_metadata_blobs (outstanding - {blob_name})"
      with blob have "blob \<in> outstanding" by simp
      with removable cleanup show ?thesis using subset by (auto simp: cleanup_blobs_removable_def)
    qed
  qed
  moreover have "cleanup_blobs_superseded state'"
    unfolding cleanup_blobs_superseded_def
  proof (intro ballI conjI allI impI)
    fix other blob index shard uuid
    assume other: "other \<in> cleanup_in_flight state'" and blob: "blob \<in> cleanup_outstanding other"
      and name: "blob = Shard_generation_blob index shard uuid"
    from other state' have "other \<in> add_cleanup (outstanding - {blob_name})
                                         (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})"
      by simp
    from add_cleanup_member[OF this] show "uuid \<in> used_uuids state'"
    proof
      assume "other \<in> cleanup_in_flight state - {Delete_old_metadata_blobs outstanding}"
      with superseded blob name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    next
      assume "other = Delete_old_metadata_blobs (outstanding - {blob_name})"
      with blob have "blob \<in> outstanding" by simp
      with superseded cleanup name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    qed
  next
    fix other blob old_generation
    assume other: "other \<in> cleanup_in_flight state'" and blob: "blob \<in> cleanup_outstanding other"
      and name: "blob = Index_generation_blob old_generation"
    from other state' have "other \<in> add_cleanup (outstanding - {blob_name})
                                         (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})"
      by simp
    from add_cleanup_member[OF this] show "old_generation < generation (repository_metadata state')"
    proof
      assume "other \<in> cleanup_in_flight state - {Delete_old_metadata_blobs outstanding}"
      with superseded blob name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    next
      assume "other = Delete_old_metadata_blobs (outstanding - {blob_name})"
      with blob have "blob \<in> outstanding" by simp
      with superseded cleanup name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    qed
  qed
  ultimately show ?thesis by (simp add: protection_invariant_def)
qed

subsection \<open>Preservation by every step\<close>

text \<open>A restore step changes only the restore records, which no clause mentions.\<close>

lemma restore_step_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "restore_step state state'"
  shows "protection_invariant state'"
proof -
  from restore_step_records_only[OF assms(2)] obtain snapshot_records shard_records where
    "state' = state\<lparr>
      restore_snapshots_in_flight := snapshot_records,
      restore_shards_in_flight    := shard_records
    \<rparr>"
    by blast
  with assms(1) show ?thesis
    by (simp add: protection_invariant_def cleanup_blobs_removable_def cleanup_blobs_superseded_def
        protected_blobs_def finalize_protected_blobs_def existing_repository_data_def
        repository_data_at_def)
qed

theorem system_step_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "system_step state state'"
  shows "protection_invariant state'"
  using assms unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_protection_invariant
      start_snapshot_shard_preserves_protection_invariant
      read_shard_generation_preserves_protection_invariant
      write_shard_generation_blob_preserves_protection_invariant
      write_data_blob_preserves_protection_invariant
      write_shard_snapshot_blob_preserves_protection_invariant
      report_shard_generation_preserves_protection_invariant
      start_finalize_snapshot_preserves_protection_invariant
      get_repository_data_preserves_protection_invariant
      write_metadata_blob_preserves_protection_invariant
      start_write_index_gen_preserves_protection_invariant
      set_pending_generation_preserves_protection_invariant
      ensure_safe_generation_exists_preserves_protection_invariant
      mark_repo_corrupted_preserves_protection_invariant
      write_index_blob_preserves_protection_invariant
      write_index_latest_preserves_protection_invariant
      set_safe_generation_preserves_protection_invariant
      delete_old_metadata_blob_preserves_protection_invariant
      restore_step_preserves_protection_invariant)

text \<open>
  The delete of one blob of a cleanup changes the store and the cleanups, and nothing else. It
  leaves the root blob of the safe generation, and with it the data of the safe generation.
\<close>

lemma delete_old_metadata_blob_frame:
  assumes "protection_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = in_flight state"
    and "finalized state' = finalized state"
    and "restore_snapshots_in_flight state' = restore_snapshots_in_flight state"
    and "restore_shards_in_flight state' = restore_shards_in_flight state"
    and "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
proof -
  from assms(2) obtain outstanding blob_name response repository_store' where
    cleanup: "Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state"
    and member: "blob_name \<in> outstanding"
    and deleted: "(response, repository_store')
                  \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  from assms(1) cleanup member have "blob_name \<notin> protected_blobs state"
    by (auto simp: protection_invariant_def cleanup_blobs_removable_def)
  with protected_blobs_root[of state] have "blob_name
      \<noteq> Index_generation_blob (generation (repository_metadata state))" by blast
  then show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    using delete_blobs_single[OF deleted] state' by simp
  show "repository_metadata state' = repository_metadata state" by (simp add: state')
  show "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
  show "shard_in_flight state' = shard_in_flight state" by (simp add: state')
  show "in_flight state' = in_flight state" by (simp add: state')
  show "finalized state' = finalized state" by (simp add: state')
  show "restore_snapshots_in_flight state' = restore_snapshots_in_flight state"
    by (simp add: state')
  show "restore_shards_in_flight state' = restore_shards_in_flight state" by (simp add: state')
qed

end
