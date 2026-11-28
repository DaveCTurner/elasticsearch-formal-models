theory Repository_Data_Cleanup
  imports Repository_Data
begin

section \<open>The blobs a restore reads, the cleanup list of a finalize and stores that only grow\<close>

text \<open>
  The kinds of blob a restore reads and the kinds a cleanup may remove, the cleanup list of
  @{text "BlobStoreRepository.cleanupOldMetadata"}, what deleting such blobs does to
  @{text intact} and the blob-level clauses, and the relation @{text store_extends} between a store
  and a later one that lost no blob and changed none except @{text "index.latest"}.
\<close>

subsection \<open>The blobs a restore reads and the blobs a cleanup removes\<close>

text \<open>
  A restore reads the root @{text "snap-"} and @{text "meta-"} blobs, the index metadata blobs, the
  shard-level @{text "snap-"} blobs and the data blobs. It never reads a root
  @{text "index-<generation>"} blob, a shard generation blob or @{text "index.latest"}: the master
  reads the root blob of the safe generation to resolve the snapshot, and that is the read of
  @{text get_repository_data}, not of the restore's own record. These are the blobs the restore
  records of the model name.
\<close>

primrec restore_read_blob :: "blob_name \<Rightarrow> bool"
  where "restore_read_blob (Index_generation_blob generation) = False"
  | "restore_read_blob Index_latest_blob = False"
  | "restore_read_blob (Snapshot_info_blob snapshot) = True"
  | "restore_read_blob (Global_metadata_blob snapshot) = True"
  | "restore_read_blob (Index_metadata_blob index uuid) = True"
  | "restore_read_blob (Shard_generation_blob index shard uuid) = False"
  | "restore_read_blob (Shard_snapshot_blob index shard snapshot) = True"
  | "restore_read_blob (Data_blob index shard uuid) = True"

text \<open>
  The kinds of blob the cleanup that follows a finalize may remove: the root
  @{text "index-<generation>"} blobs of old generations and the shard generation blobs that the new
  repository data no longer names (@{text "BlobStoreRepository.cleanupOldMetadata"}).
\<close>

primrec cleanup_blob :: "blob_name \<Rightarrow> bool"
  where "cleanup_blob (Index_generation_blob generation) = True"
  | "cleanup_blob Index_latest_blob = False"
  | "cleanup_blob (Snapshot_info_blob snapshot) = False"
  | "cleanup_blob (Global_metadata_blob snapshot) = False"
  | "cleanup_blob (Index_metadata_blob index uuid) = False"
  | "cleanup_blob (Shard_generation_blob index shard uuid) = True"
  | "cleanup_blob (Shard_snapshot_blob index shard snapshot) = False"
  | "cleanup_blob (Data_blob index shard uuid) = False"

text \<open>
  The set a restore reads and the set a cleanup removes are disjoint. The reason is the kind of
  the blob name alone.
\<close>

lemma restore_read_blob_not_cleanup_blob: "restore_read_blob blob_name \<Longrightarrow> \<not> cleanup_blob blob_name"
  by (cases blob_name) simp_all

text \<open>
  A store keeps what a restore reads when every such blob that was present is present with the
  same content afterwards. A restore record's clause depends on nothing else.
\<close>

definition store_keeps_read_blobs :: "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "store_keeps_read_blobs repository_store repository_store' =
    (\<forall>blob_name. restore_read_blob blob_name \<and> repository_store blob_name \<noteq> None
       \<longrightarrow> repository_store' blob_name = repository_store blob_name)"

lemma store_keeps_read_blobs_present:
  assumes "store_keeps_read_blobs repository_store repository_store'"
    and "restore_read_blob blob_name"
    and "blob_name \<in> present_blobs repository_store"
  shows "blob_name \<in> present_blobs repository_store'"
  using assms by (auto simp: store_keeps_read_blobs_def present_blobs_def)

lemma shard_snapshot_blob_ok_keeps_read_blobs:
  assumes "store_keeps_read_blobs repository_store repository_store'"
    and "shard_snapshot_blob_ok repository_store index shard snapshot"
  shows "shard_snapshot_blob_ok repository_store' index shard snapshot"
proof -
  from assms(2) obtain files where
    content: "repository_store (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_snapshot_blob_ok_def)
  from assms(1) content have "repository_store' (Shard_snapshot_blob index shard snapshot)
                               = Some (Shard_snapshot_content files)"
    by (simp add: store_keeps_read_blobs_def)
  moreover have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store'"
    using present store_keeps_read_blobs_present[OF assms(1)]
    by (auto simp: stored_data_blobs_def)
  ultimately show ?thesis by (auto simp: shard_snapshot_blob_ok_def)
qed

text \<open>
  What a restore of a snapshot reads, in the repository data it resolved the snapshot in, is
  present after any step that keeps the blobs a restore reads.
\<close>

lemma restorable_data_keeps_read_blobs:
  assumes "store_keeps_read_blobs repository_store repository_store'"
    and "restorable_data repository_store repository_data snapshot"
  shows "restorable_data repository_store' repository_data snapshot"
proof -
  have "snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store
          \<Longrightarrow> snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store'"
  proof
    fix blob_name
    assume subset: "snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store"
      and member: "blob_name \<in> snapshot_references repository_data snapshot"
    then have "restore_read_blob blob_name"
      by (auto simp: snapshot_references_def)
    moreover from subset member have "blob_name \<in> present_blobs repository_store" by blast
    ultimately show "blob_name \<in> present_blobs repository_store'"
      by (rule store_keeps_read_blobs_present[OF assms(1)])
  qed
  with assms(2) shard_snapshot_blob_ok_keeps_read_blobs[OF assms(1)]
  show ?thesis
    unfolding restorable_data_def by blast
qed

subsection \<open>The cleanup list of a finalize\<close>

text \<open>
  The root @{text "index-<generation>"} blobs that @{text cleanupOldMetadata} deletes
  (@{text "BlobStoreRepository.java:2231-2240"}): every generation from the previous one (the
  expected generation minus one, and not below zero), but not more than 1000 below the new
  generation, up to the generation before the new one. The Java comment says normally only the
  previous generation, which here is the one the finalize built on.
\<close>

definition obsolete_root_blobs :: "generation \<Rightarrow> generation \<Rightarrow> blob_name set"
  where "obsolete_root_blobs expected new =
    {Index_generation_blob old |old. max (max (expected - 1) 0) (new - 1000) \<le> old \<and> old < new}"

text \<open>
  The shard generation blobs that the old data named and the new data replaces
  (@{text "ShardGenerations.obsoleteShardGenerations"}, @{text "ShardGenerations.java:105-130"}): a
  shard with a generation in the old data and a different one in the new. The contribution of the
  finalize context (@{text "FinalizeSnapshotContext.obsoleteShardGenerations"}, from shard
  generations replaced in the cluster state by operations that the model does not have) is empty.
\<close>

definition obsolete_shard_generation_blobs :: "repository_data \<Rightarrow> repository_data \<Rightarrow> blob_name set"
  where "obsolete_shard_generation_blobs old new =
    {Shard_generation_blob index shard uuid |index shard uuid. shard_generations old index shard = Some (Shard_generation uuid)
                                             \<and> (\<exists>updated. shard_generations new index shard = Some updated
                                                          \<and> updated \<noteq> Shard_generation uuid)}"

text \<open>
  The list a finalize fixes when its new root becomes the safe one, from the expected and new
  generations and the old and new data.
\<close>

definition cleanup_old_metadata_blobs ::
  "generation \<Rightarrow> generation \<Rightarrow> repository_data \<Rightarrow> repository_data \<Rightarrow> blob_name set"
  where "cleanup_old_metadata_blobs expected new old updated =
    obsolete_root_blobs expected new \<union> obsolete_shard_generation_blobs old updated"

lemma cleanup_old_metadata_blobs_kind:
  "blob_name \<in> cleanup_old_metadata_blobs expected new old updated \<Longrightarrow> cleanup_blob blob_name"
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def)

text \<open>A root blob in the list is of a generation below the new one.\<close>

lemma cleanup_old_metadata_blobs_root_below:
  "Index_generation_blob old \<in> cleanup_old_metadata_blobs expected new old_data updated
    \<Longrightarrow> old < new"
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def)

text \<open>
  A shard generation blob in the list was named by the old data and is not named by the new data,
  and the name is a name the old data held.
\<close>

lemma cleanup_old_metadata_blobs_shard_generation:
  assumes "Shard_generation_blob index shard uuid \<in> cleanup_old_metadata_blobs
                                                        expected
                                                        new
                                                        old_data
                                                        updated"
  shows "shard_generations old_data index shard = Some (Shard_generation uuid)"
    and "Shard_generation_blob index shard uuid \<notin> referenced_blobs updated"
  using assms
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def referenced_blobs_def shard_generation_blobs_def
      snapshot_references_def)

text \<open>
  The blobs of the cleanup's kinds that a @{type repository_data} reaches are the ones it names
  directly: the children of a blob are data blobs.
\<close>

lemma blob_children_data_blob:
  assumes "child \<in> blob_children repository_store parent"
  shows "\<exists>index shard uuid. child = Data_blob index shard uuid"
  using assms
  by (cases parent)
    (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)

lemma reachable_blobs_cleanup_blob:
  assumes "cleanup_blob blob_name"
  shows "(blob_name \<in> reachable_blobs repository_store repository_data)
         = (blob_name \<in> referenced_blobs repository_data)"
proof
  assume "blob_name \<in> reachable_blobs repository_store repository_data"
  then obtain root where "root \<in> referenced_blobs repository_data"
    and "blob_name = root \<or> blob_name \<in> blob_children repository_store root"
    by (auto simp: reachable_blobs_def blob_closure_def)
  then show "blob_name \<in> referenced_blobs repository_data"
    using assms blob_children_data_blob by fastforce
next
  assume "blob_name \<in> referenced_blobs repository_data"
  then show "blob_name \<in> reachable_blobs repository_store repository_data"
    by (auto simp: reachable_blobs_def blob_closure_def)
qed

subsection \<open>Deleting a blob of the cleanup's kinds\<close>

text \<open>
  A blob that no data blob, shard blob or root names in its content is a leaf of the reference
  graph, so removing a cleanup-kind blob that a @{type repository_data} does not reference leaves
  what that data reaches as it was. The lemmas below are stated for the store with one blob
  removed, which is what a one-blob delete produces.
\<close>

lemma reachable_blobs_delete:
  assumes "cleanup_blob removed"
    and "removed \<notin> referenced_blobs repository_data"
  shows "reachable_blobs (repository_store(removed := None)) repository_data
         = reachable_blobs repository_store repository_data"
proof -
  have "\<And>root. root \<in> referenced_blobs repository_data
         \<Longrightarrow> blob_children (repository_store(removed := None)) root
             = blob_children repository_store root"
  proof -
    fix root
    assume "root \<in> referenced_blobs repository_data"
    with assms(2) have "root \<noteq> removed" by auto
    then show "blob_children (repository_store(removed := None)) root
               = blob_children repository_store root"
      by (cases root) (auto simp: blob_children_def)
  qed
  then show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
qed

lemma intact_delete:
  assumes "intact repository_store root_generation"
    and "repository_data_at repository_store root_generation = Some repository_data"
    and "cleanup_blob removed"
    and "removed \<notin> referenced_blobs repository_data"
    and "removed \<noteq> Index_generation_blob root_generation"
  shows "intact (repository_store(removed := None)) root_generation"
proof -
  from assms(1,2) have reachable:
    "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def)
  have read: "repository_data_at (repository_store(removed := None)) root_generation
              = Some repository_data"
  proof (cases "root_generation = empty_repo_gen")
    case True
    then show ?thesis using assms(2) by (simp add: repository_data_at_def)
  next
    case False
    then show ?thesis using assms(2,5) by (auto simp: repository_data_at_def split: option.splits)
  qed
  have "removed \<notin> reachable_blobs repository_store repository_data"
    using assms(3,4) reachable_blobs_cleanup_blob by blast
  with reachable have "reachable_blobs repository_store repository_data
                       \<subseteq> present_blobs (repository_store(removed := None))"
    by (auto simp: present_blobs_def)
  with read reachable_blobs_delete[OF assms(3,4)] show ?thesis by (auto simp: intact_def)
qed

lemma shard_generation_blob_ok_delete:
  assumes "shard_generation_blob_ok repository_store index shard uuid"
    and "cleanup_blob removed"
    and "removed \<noteq> Shard_generation_blob index shard uuid"
  shows "shard_generation_blob_ok (repository_store(removed := None)) index shard uuid"
proof -
  from assms(1) obtain files where
    content: "repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_blob_ok_def)
  have "stored_data_blobs index shard files \<subseteq> present_blobs (repository_store(removed := None))"
    using present assms(2) by (auto simp: stored_data_blobs_def present_blobs_def)
  with content assms(3) show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

lemma shard_snapshot_blob_ok_delete:
  assumes "shard_snapshot_blob_ok repository_store index shard snapshot"
    and "cleanup_blob removed"
  shows "shard_snapshot_blob_ok (repository_store(removed := None)) index shard snapshot"
proof -
  from assms(1) obtain files where
    content: "repository_store (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_snapshot_blob_ok_def)
  have "stored_data_blobs index shard files \<subseteq> present_blobs (repository_store(removed := None))"
    using present assms(2) by (auto simp: stored_data_blobs_def present_blobs_def)
  moreover have "removed \<noteq> Shard_snapshot_blob index shard snapshot" using assms(2) by auto
  ultimately show ?thesis using content by (auto simp: shard_snapshot_blob_ok_def)
qed

subsection \<open>Stores that only grow\<close>

text \<open>
  @{text store_extends}: no blob is removed, and no blob changes content, except
  @{text "index.latest"}, which is overwritten in place. Every write the model performs extends
  the store, because it creates a blob that is absent.
\<close>

definition store_extends :: "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "store_extends repository_store repository_store' =
    (\<forall>blob_name. repository_store blob_name \<noteq> None
       \<longrightarrow> repository_store' blob_name \<noteq> None
         \<and> (blob_name \<noteq> Index_latest_blob \<longrightarrow> repository_store' blob_name = repository_store blob_name))"

lemma store_extends_refl: "store_extends repository_store repository_store"
  by (simp add: store_extends_def)

lemma store_extends_write:
  "repository_store blob_name = None \<Longrightarrow> store_extends repository_store (repository_store(blob_name \<mapsto> content))"
  by (auto simp: store_extends_def)

lemma store_extends_write_latest:
  "store_extends repository_store (repository_store(Index_latest_blob \<mapsto> content))"
  by (auto simp: store_extends_def)

lemma store_extends_present:
  "store_extends repository_store repository_store' \<Longrightarrow> present_blobs repository_store \<subseteq> present_blobs repository_store'"
  by (auto simp: store_extends_def present_blobs_def)

lemma shard_generation_blob_ok_extends:
  assumes "store_extends repository_store repository_store'"
    and "shard_generation_blob_ok repository_store index shard uuid"
  shows "shard_generation_blob_ok repository_store' index shard uuid"
proof -
  from assms(2) obtain files where
    content: "repository_store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_blob_ok_def)
  from assms(1) content have "repository_store' (Shard_generation_blob index shard uuid)
                               = Some (Shard_generation_content files)"
    by (simp add: store_extends_def)
  moreover from present store_extends_present[OF assms(1)]
  have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store'" by blast
  ultimately show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

lemma shard_snapshot_blob_ok_extends:
  assumes "store_extends repository_store repository_store'"
    and "shard_snapshot_blob_ok repository_store index shard snapshot"
  shows "shard_snapshot_blob_ok repository_store' index shard snapshot"
proof -
  from assms(2) obtain files where
    content: "repository_store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_snapshot_blob_ok_def)
  from assms(1) content have "repository_store' (Shard_snapshot_blob index shard snapshot)
                               = Some (Shard_snapshot_content files)"
    by (simp add: store_extends_def)
  moreover from present store_extends_present[OF assms(1)]
  have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store'" by blast
  ultimately show ?thesis by (auto simp: shard_snapshot_blob_ok_def)
qed

lemma restorable_data_extends:
  assumes "store_extends repository_store repository_store'"
    and "restorable_data repository_store repository_data snapshot"
  shows "restorable_data repository_store' repository_data snapshot"
  using assms store_extends_present[OF assms(1)] shard_snapshot_blob_ok_extends[OF assms(1)]
  unfolding restorable_data_def by blast

lemma reachable_blobs_extends:
  assumes "store_extends repository_store repository_store'"
    and "referenced_blobs repository_data \<subseteq> present_blobs repository_store"
  shows "reachable_blobs repository_store' repository_data = reachable_blobs repository_store repository_data"
proof -
  have "\<And>root. root \<in> referenced_blobs repository_data
         \<Longrightarrow> blob_children repository_store' root = blob_children repository_store root"
  proof -
    fix root
    assume "root \<in> referenced_blobs repository_data"
    with assms(2) have present: "repository_store root \<noteq> None" by (auto simp: present_blobs_def)
    with assms(1) have "repository_store' root \<noteq> None" "root \<noteq> Index_latest_blob \<longrightarrow> repository_store' root = repository_store root"
      by (auto simp: store_extends_def)
    then show "blob_children repository_store' root = blob_children repository_store root"
      by (cases root) (auto simp: blob_children_def)
  qed
  then show ?thesis
    by (auto simp: reachable_blobs_def blob_closure_def)
qed

lemma reachable_blobs_present_extends:
  assumes "store_extends repository_store repository_store'"
    and "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
  shows "reachable_blobs repository_store' repository_data \<subseteq> present_blobs repository_store'"
proof -
  have "referenced_blobs repository_data \<subseteq> present_blobs repository_store"
    using assms(2) by (auto simp: reachable_blobs_def blob_closure_def)
  from reachable_blobs_extends[OF assms(1) this] store_extends_present[OF assms(1)] assms(2)
  show ?thesis by blast
qed

lemma repository_data_at_extends:
  assumes "store_extends repository_store repository_store'"
    and "repository_data_at repository_store generation = Some repository_data"
  shows "repository_data_at repository_store' generation = Some repository_data"
proof (cases "generation = empty_repo_gen")
  case True
  with assms(2) show ?thesis by (simp add: repository_data_at_def)
next
  case False
  with assms(2) have "repository_store (Index_generation_blob generation)
                       = Some (Repository_data_blob repository_data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  with assms(1) have "repository_store' (Index_generation_blob generation)
                       = Some (Repository_data_blob repository_data)"
    by (auto simp: store_extends_def)
  with False show ?thesis by (simp add: repository_data_at_def)
qed

lemma intact_extends:
  assumes "intact repository_store generation"
    and "store_extends repository_store repository_store'"
  shows "intact repository_store' generation"
proof -
  from assms(1) obtain repository_data where
    read: "repository_data_at repository_store generation = Some repository_data"
    and reachable: "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def)
  have referenced: "referenced_blobs repository_data \<subseteq> present_blobs repository_store"
    using reachable by (auto simp: reachable_blobs_def blob_closure_def)
  have read': "repository_data_at repository_store' generation = Some repository_data"
  proof (cases "generation = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: repository_data_at_def)
  next
    case False
    with read obtain present: "repository_store (Index_generation_blob generation)
                                = Some (Repository_data_blob repository_data)"
      by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
    with assms(2) have "repository_store' (Index_generation_blob generation)
                         = Some (Repository_data_blob repository_data)"
      by (auto simp: store_extends_def)
    with False show ?thesis by (simp add: repository_data_at_def)
  qed
  show ?thesis
    using read' reachable_blobs_extends[OF assms(2) referenced] reachable
      store_extends_present[OF assms(2)]
    by (auto simp: intact_def)
qed

text \<open>
  A store that extends another keeps the blobs a restore reads: none of them is
  @{text "index.latest"}, the one blob that may change.
\<close>

lemma store_extends_keeps_read_blobs:
  "store_extends repository_store repository_store' \<Longrightarrow> store_keeps_read_blobs repository_store repository_store'"
  by (auto simp: store_extends_def store_keeps_read_blobs_def)

end
