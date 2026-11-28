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

end
