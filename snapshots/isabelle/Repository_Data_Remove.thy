theory Repository_Data_Remove
  imports Repository_Data_Cleanup Repository_Data_References
begin

section \<open>Removing snapshots from the repository data\<close>

text \<open>
  The data-level side of a snapshot delete (@{text "BlobStoreRepository.deleteSnapshots"}): the new
  @{type repository_data} (@{text "RepositoryData.removeSnapshots"}), what the delete does to each
  shard generation blob, and the pieces of the list of blobs that the delete removes once its new
  root is committed. Everything here is a pure function of values the delete has read. The delete
  component (@{text Delete_Snapshots_Contract}) puts the effects around them.
\<close>

subsection \<open>The snapshots of an index\<close>

text \<open>
  The snapshots of an index (@{text "RepositoryData.getSnapshots(IndexId)"}): those that record a
  shard of the index or have an index metadata blob for it. The data does not hold the list of
  indices of a snapshot (the Java keeps it in @{text indexSnapshots}), so the model derives it from
  the two fields that mention an index.
\<close>

definition index_snapshots :: "repository_data \<Rightarrow> index_id \<Rightarrow> snapshot_id set"
  where "index_snapshots repository_data index =
    {snapshot \<in> snapshots repository_data.
       (\<exists>shard. (index, shard) \<in> snapshot_shards repository_data snapshot)
     \<or> index_meta_data_generations repository_data snapshot index \<noteq> None}"

text \<open>The indices that some snapshot of the data has (@{text "RepositoryData.getIndices"}).\<close>

definition data_indices :: "repository_data \<Rightarrow> index_id set"
  where "data_indices repository_data = {index. index_snapshots repository_data index \<noteq> {}}"

subsection \<open>@{text RepositoryData.removeSnapshots}\<close>

text \<open>
  What the delete did to the generation of one shard (the shard generations that
  @{text "BlobsToDelete.addShardDeleteResult"} collects): a new shard generation blob was written, or
  no snapshot of the shard remains and the generation is
  @{text "ShardGenerations.DELETED_SHARD_GEN"}.
\<close>

datatype shard_update = Updated_shard_generation uuid | Deleted_shard_generation

text \<open>
  The data without the removed snapshots (@{text "RepositoryData.java:467-510"}). The snapshots go,
  with their shards and index metadata blobs. An index with no remaining snapshot is dropped, with
  its shard generations. Of the others, the shards the delete updated take their new generation
  (@{text DELETED_SHARD_GEN} drops the entry, @{text retainIndicesAndPruneDeletes}) and the rest keep
  theirs. The Java raises @{text ResourceNotFoundException} for a snapshot that is not in the data:
  the delete component has the guard.
\<close>

definition remove_snapshots ::
  "snapshot_id set \<Rightarrow> (index_id \<times> shard_id \<Rightarrow> shard_update option) \<Rightarrow> repository_data
    \<Rightarrow> repository_data"
  where "remove_snapshots removed updates repository_data =
    repository_data\<lparr>
      snapshots                   := snapshots repository_data - removed,
      snapshot_shards             := (\<lambda>snapshot.
        if snapshot \<in> removed then {} else snapshot_shards repository_data snapshot),
      shard_generations           := (\<lambda>index shard.
        if index_snapshots repository_data index - removed = {} then None
        else (case updates (index, shard) of
                Some (Updated_shard_generation uuid) \<Rightarrow> Some (Shard_generation uuid)
              | Some Deleted_shard_generation \<Rightarrow> None
              | None \<Rightarrow> shard_generations repository_data index shard)),
      index_meta_data_generations := (\<lambda>snapshot index.
        if snapshot \<in> removed then None else index_meta_data_generations
                                                 repository_data
                                                 snapshot
                                                 index)
    \<rparr>"

lemma remove_snapshots_snapshots [simp]:
  "snapshots (remove_snapshots removed updates repository_data) = snapshots repository_data - removed"
  by (simp add: remove_snapshots_def)

text \<open>No removed snapshot is recorded: it has no shards and no index metadata blobs.\<close>

lemma remove_snapshots_removed_gone:
  assumes "snapshot \<in> removed"
  shows "snapshot \<notin> snapshots (remove_snapshots removed updates repository_data)"
    and "snapshot_shards (remove_snapshots removed updates repository_data) snapshot = {}"
    and "index_meta_data_generations
             (remove_snapshots removed updates repository_data)
             snapshot
             index
         =
          None"
  using assms by (simp_all add: remove_snapshots_def)

text \<open>
  A snapshot that stays keeps its shards and its references: the shards, the index metadata blobs
  and the shard-level @{text "snap-"} blobs it names are the same.
\<close>

definition keeps_remaining_snapshots ::
  "snapshot_id set \<Rightarrow> repository_data \<Rightarrow> repository_data \<Rightarrow> bool"
  where "keeps_remaining_snapshots removed old new =
    (\<forall>other \<in> snapshots old - removed.
       other \<in> snapshots new
       \<and> snapshot_shards new other = snapshot_shards old other
       \<and> snapshot_references new other = snapshot_references old other)"

lemma remove_snapshots_keeps_remaining_snapshots:
  "keeps_remaining_snapshots removed old (remove_snapshots removed updates old)"
  by (auto simp: keeps_remaining_snapshots_def remove_snapshots_def snapshot_references_def)

text \<open>Names stay unique: the new data records a subset of the snapshots.\<close>

lemma remove_snapshots_names_unique:
  "inj_on snapshot_name_of (snapshots old)
    \<Longrightarrow> inj_on snapshot_name_of (snapshots (remove_snapshots removed updates old))"
  by (auto simp: inj_on_def)

lemma remove_snapshots_index_snapshots:
  "index_snapshots (remove_snapshots removed updates old) index = index_snapshots old index - removed"
  by (auto simp: index_snapshots_def remove_snapshots_def)

lemma remove_snapshots_data_indices:
  "data_indices (remove_snapshots removed updates old)
     = {index. index_snapshots old index - removed \<noteq> {}}"
  by (auto simp: data_indices_def remove_snapshots_index_snapshots)

text \<open>
  The blobs the new data names directly are blobs the old data named, or the shard generation blobs
  that the delete wrote.
\<close>

definition written_shard_generation_blobs ::
  "(index_id \<times> shard_id \<Rightarrow> shard_update option) \<Rightarrow> blob_name set"
  where "written_shard_generation_blobs updates =
    {Shard_generation_blob index shard uuid
     | index shard uuid. updates (index, shard) = Some (Updated_shard_generation uuid)}"

lemma snapshot_references_remove_snapshots:
  "snapshot \<notin> removed
    \<Longrightarrow> snapshot_references (remove_snapshots removed updates old) snapshot
        = snapshot_references old snapshot"
  by (simp add: snapshot_references_def remove_snapshots_def)

lemma referenced_blobs_remove_snapshots:
  "referenced_blobs (remove_snapshots removed updates old)
     \<subseteq> referenced_blobs old \<union> written_shard_generation_blobs updates"
proof
  fix blob_name
  assume "blob_name \<in> referenced_blobs (remove_snapshots removed updates old)"
  then consider
      (snapshot) other where "other \<in> snapshots old - removed"
        "blob_name \<in> snapshot_references old other"
    | (generation) index shard uuid where "blob_name = Shard_generation_blob index shard uuid"
        "shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)"
    unfolding referenced_blobs_def shard_generation_blobs_def
    using snapshot_references_remove_snapshots by auto
  then show "blob_name \<in> referenced_blobs old \<union> written_shard_generation_blobs updates"
  proof cases
    case snapshot
    then show ?thesis by (auto simp: referenced_blobs_def)
  next
    case generation
    then show ?thesis
      by (cases "updates (index, shard)")
        (auto simp: referenced_blobs_def shard_generation_blobs_def remove_snapshots_def
          written_shard_generation_blobs_def split: if_splits shard_update.splits)
  qed
qed

lemma referenced_blobs_remove_snapshots_cases:
  assumes "blob_name \<in> referenced_blobs (remove_snapshots removed updates old)"
  obtains
      (snapshot) other where "other \<in> snapshots old - removed"
        "blob_name \<in> snapshot_references old other"
    | (generation) index shard uuid where "blob_name = Shard_generation_blob index shard uuid"
        "shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)"
        "index_snapshots old index - removed \<noteq> {}"
  using assms
  unfolding referenced_blobs_def shard_generation_blobs_def
  using snapshot_references_remove_snapshots
  by (fastforce simp: remove_snapshots_def split: if_splits)

subsection \<open>The shards a delete rewrites\<close>

text \<open>
  An index needs processing when some of its snapshots are removed and others stay
  (@{text "IndexSnapshotsDeletionLauncher.requiresProcessing"}, @{text "BlobStoreRepository.java:1364-1378"}).
  An index whose snapshots all stay is untouched, and one whose snapshots are all removed is dropped
  with its whole container, without reading anything.
\<close>

definition index_needs_processing :: "repository_data \<Rightarrow> snapshot_id set \<Rightarrow> index_id \<Rightarrow> bool"
  where "index_needs_processing old removed index =
    (index_snapshots old index \<inter> removed \<noteq> {} \<and> index_snapshots old index - removed \<noteq> {})"

text \<open>
  The shards the delete rewrites: the shards that a removed snapshot recorded, in an index that
  needs processing. The Java processes every shard number below the shard count that it reads from
  the affected index metadata blobs. The model leaves out the shards that no removed snapshot
  covers: rewriting one drops no entry. The read of the index metadata blobs for the shard count is
  not modelled.
\<close>

definition shards_to_rewrite :: "repository_data \<Rightarrow> snapshot_id set \<Rightarrow> (index_id \<times> shard_id) set"
  where "shards_to_rewrite old removed =
    {(index, shard). index_needs_processing old removed index
     \<and> (\<exists>snapshot \<in> removed. (index, shard) \<in> snapshot_shards old snapshot)}"

text \<open>The names of the snapshots of an index that stay.\<close>

definition surviving_names :: "repository_data \<Rightarrow> snapshot_id set \<Rightarrow> index_id \<Rightarrow> snapshot_name set"
  where "surviving_names old removed index = snapshot_name_of ` (index_snapshots old index - removed)"

text \<open>
  The entries of a shard generation blob that stay
  (@{text "BlobStoreIndexShardSnapshots.withRetainedSnapshots"}, @{text "BlobStoreIndexShardSnapshots.java:57-75"}):
  those whose snapshot name is one of the names kept.
\<close>

definition retain_entries :: "snapshot_name set \<Rightarrow> shard_snapshot_files \<Rightarrow> shard_snapshot_files"
  where "retain_entries names entries = (\<lambda>name. if name \<in> names then entries name else None)"

definition entries_empty :: "shard_snapshot_files \<Rightarrow> bool"
  where "entries_empty entries = (\<forall>name. entries name = None)"

lemma listed_files_retain_entries:
  "listed_files (retain_entries names entries) \<subseteq> listed_files entries"
  by (auto simp: listed_files_def retain_entries_def split: if_splits)

lemma retain_entries_kept: "name \<in> names \<Longrightarrow> retain_entries names entries name = entries name"
  by (simp add: retain_entries_def)

lemma retain_entries_dropped: "name \<notin> names \<Longrightarrow> retain_entries names entries name = None"
  by (simp add: retain_entries_def)

text \<open>
  With unique names, the retained entries hold no entry of a removed snapshot: only the entries of
  the snapshots that stay, each unchanged.
\<close>

lemma retain_entries_removed_gone:
  assumes "inj_on snapshot_name_of (snapshots old)"
    and "snapshot \<in> removed" and "snapshot \<in> snapshots old"
  shows "retain_entries (surviving_names old removed index) entries (snapshot_name_of snapshot) = None"
proof (rule retain_entries_dropped, rule notI)
  assume "snapshot_name_of snapshot \<in> surviving_names old removed index"
  then obtain other where other: "other \<in> index_snapshots old index - removed"
    and name: "snapshot_name_of other = snapshot_name_of snapshot"
    by (auto simp: surviving_names_def)
  from other have "other \<in> snapshots old" by (auto simp: index_snapshots_def)
  with assms(1,3) name have "other = snapshot" by (auto dest: inj_onD)
  with other assms(2) show False by blast
qed

subsection \<open>The blobs a delete removes\<close>

text \<open>
  The delete removes four kinds of blob. All of them are fixed when the new root is committed, from
  the old data, the new data and what the delete listed at its start.

  \<^item> Stale root blobs (@{text "SnapshotsDeletion.staleRootBlobs"}, @{text "BlobStoreRepository.java:1683-1712"}):
    of the blobs listed in the repository root at the start, the root @{text "snap-"} and
    @{text "meta-"} blobs of snapshots that the new data does not record, and the root
    @{text "index-<generation>"} blobs below the new generation. Temporary blobs are not modelled.
\<close>

definition stale_root_blobs :: "repository_data \<Rightarrow> generation \<Rightarrow> blob_name set \<Rightarrow> blob_name set"
  where "stale_root_blobs new new_generation listed =
    {blob_name \<in> listed.
       (case blob_name of
          Snapshot_info_blob snapshot \<Rightarrow> snapshot \<notin> snapshots new
        | Global_metadata_blob snapshot \<Rightarrow> snapshot \<notin> snapshots new
        | Index_generation_blob generation \<Rightarrow> generation < new_generation
        | _ \<Rightarrow> False)}"

text \<open>
  \<^item> Index metadata blobs that only removed snapshots used
    (@{text "IndexSnapshotsDeletionLauncher.deleteUnreferencedMetaBlobs"}, @{text "lines 1381-1389"}): in an
    index that needs processing, the blobs of the removed snapshots that no remaining snapshot of
    the index shares, since the index metadata is deduplicated.
\<close>

definition unreferenced_index_metadata ::
  "repository_data \<Rightarrow> snapshot_id set \<Rightarrow> blob_name set"
  where "unreferenced_index_metadata old removed =
    {Index_metadata_blob index uuid
     | index uuid. index_needs_processing old removed index
       \<and> (\<exists>snapshot \<in> index_snapshots old index \<inter> removed.
             index_meta_data_generations old snapshot index = Some uuid)
       \<and> (\<forall>snapshot \<in> index_snapshots old index - removed.
             index_meta_data_generations old snapshot index \<noteq> Some uuid)}"

text \<open>
  \<^item> Shard-level blobs of a rewritten shard (@{text "ShardSnapshotsDeletion.unusedBlobs"}, @{text "lines 1547-1572"}):
    of the blobs listed in the shard container before the rewrite, all of them if no snapshot
    remains in the new shard generation blob, and otherwise the shard generation blobs (every
    @{text "index-"} blob, since the new one was written after the listing), the shard-level
    @{text "snap-"} blobs of snapshots that do not stay, and the data blobs that the new shard
    generation blob does not list. Temporary blobs are not modelled.
\<close>

definition shard_removal_blobs ::
  "snapshot_id set \<Rightarrow> shard_snapshot_files \<Rightarrow> blob_name set \<Rightarrow> blob_name set"
  where "shard_removal_blobs surviving retained listed =
    (if entries_empty retained then listed
     else {blob_name \<in> listed.
             (case blob_name of
                Shard_generation_blob index shard uuid \<Rightarrow> True
              | Shard_snapshot_blob index shard snapshot \<Rightarrow> snapshot \<notin> surviving
              | Data_blob index shard uuid \<Rightarrow> Stored_file uuid \<notin> listed_files retained
              | _ \<Rightarrow> False)})"

text \<open>
  \<^item> Dropped index containers (@{text "cleanupUnlinkedRootAndIndicesBlobs"}, @{text "lines 1619-1667"}): of
    the index containers listed at the start, those the new data has no snapshot for. Each is
    deleted whole, with whatever it holds when the delete reaches it.

  The index a blob is in, if it is in an index container.
\<close>

primrec blob_index :: "blob_name \<Rightarrow> index_id option"
  where "blob_index (Index_generation_blob generation) = None"
  | "blob_index (Snapshot_info_blob snapshot) = None"
  | "blob_index (Global_metadata_blob snapshot) = None"
  | "blob_index (Index_metadata_blob index uuid) = Some index"
  | "blob_index (Shard_generation_blob index shard uuid) = Some index"
  | "blob_index (Shard_snapshot_blob index shard snapshot) = Some index"
  | "blob_index (Data_blob index shard uuid) = Some index"

text \<open>The index containers a store has: the indices some blob of the store is in.\<close>

definition listed_containers :: "repository_blob_store \<Rightarrow> index_id set"
  where "listed_containers repository_store =
    {index. \<exists>blob_name. repository_store blob_name \<noteq> None \<and> blob_index blob_name = Some index}"

definition removed_containers :: "repository_data \<Rightarrow> index_id set \<Rightarrow> index_id set"
  where "removed_containers new listed = listed - data_indices new"

subsection \<open>What the new data names\<close>

text \<open>
  Facts about the closure of the new data. The blobs below a shard generation blob and a shard-level
  @{text "snap-"} blob are data blobs of the same shard, and the root blobs and index metadata blobs
  have no children, so everything the new data reaches is either a direct reference or a data blob
  of a shard that a direct reference is in.
\<close>

lemma reachable_blobs_cases:
  assumes "blob_name \<in> reachable_blobs repository_store repository_data"
  shows "blob_name \<in> referenced_blobs repository_data
         \<or> (\<exists>root \<in> referenced_blobs repository_data.
              blob_name \<in> blob_children repository_store root)"
  using assms by (auto simp: reachable_blobs_def blob_closure_def)

lemma blob_children_data_blob:
  assumes "child \<in> blob_children repository_store root"
  shows "\<exists>index shard uuid. child = Data_blob index shard uuid"
  using assms
  by (cases root)
    (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)

lemma stored_data_blobs_member:
  "child \<in> stored_data_blobs index shard files
    \<Longrightarrow> \<exists>uuid. child = Data_blob index shard uuid \<and> Stored_file uuid \<in> files"
  by (auto simp: stored_data_blobs_def)

text \<open>The root blobs of snapshots that stay, and the generation roots, are never below another blob.\<close>

lemma data_blob_child_of_shard_blob:
  assumes "Data_blob index shard uuid \<in> blob_children repository_store root"
  shows "(\<exists>generation_uuid entries. root = Shard_generation_blob index shard generation_uuid
                                    \<and> repository_store root = Some (Shard_generation_content entries)
                                    \<and> Stored_file uuid \<in> listed_files entries)
         \<or> (\<exists>snapshot files. root = Shard_snapshot_blob index shard snapshot
                             \<and> repository_store root = Some (Shard_snapshot_content files)
                             \<and> Stored_file uuid \<in> files)"
  using assms
  by (cases root)
    (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)

subsection \<open>The removal list is not referenced by the new data\<close>

text \<open>
  The stale root blobs are root @{text "snap-"}, @{text "meta-"} and @{text "index-"} blobs, of
  snapshots the new data does not record and of generations that no data references. Nothing the new data
  reaches is one of them.
\<close>

lemma stale_root_blobs_unreferenced:
  assumes "blob_name \<in> stale_root_blobs new new_generation listed"
  shows "blob_name \<notin> reachable_blobs repository_store new"
proof
  assume reach: "blob_name \<in> reachable_blobs repository_store new"
  from assms have kind:
    "(\<exists>snapshot. blob_name = Snapshot_info_blob snapshot \<and> snapshot \<notin> snapshots new)
     \<or> (\<exists>snapshot. blob_name = Global_metadata_blob snapshot \<and> snapshot \<notin> snapshots new)
     \<or> (\<exists>generation. blob_name = Index_generation_blob generation)"
    by (cases blob_name) (auto simp: stale_root_blobs_def)
  from reachable_blobs_cases[OF reach] show False
  proof
    assume "blob_name \<in> referenced_blobs new"
    with kind show False
      by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def)
  next
    assume "\<exists>root \<in> referenced_blobs new. blob_name \<in> blob_children repository_store root"
    then obtain root where "blob_name \<in> blob_children repository_store root" by blast
    from blob_children_data_blob[OF this] kind show False by auto
  qed
qed

text \<open>
  The index metadata blobs that only removed snapshots used are not referenced by the new data:
  the snapshots that stay and have the index are the remaining snapshots of the index, and none of
  them uses the blob.
\<close>

lemma unreferenced_index_metadata_unreferenced:
  assumes "blob_name \<in> unreferenced_index_metadata old removed"
  shows "blob_name \<notin> reachable_blobs repository_store (remove_snapshots removed updates old)"
proof
  assume reach: "blob_name \<in> reachable_blobs repository_store (remove_snapshots removed updates old)"
  from assms obtain index uuid where name: "blob_name = Index_metadata_blob index uuid"
    and unused: "\<forall>snapshot \<in> index_snapshots old index - removed.
                   index_meta_data_generations old snapshot index \<noteq> Some uuid"
    by (auto simp: unreferenced_index_metadata_def)
  from reachable_blobs_cases[OF reach] show False
  proof
    assume reference: "blob_name \<in> referenced_blobs (remove_snapshots removed updates old)"
    have "\<exists>snapshot. snapshot \<in> snapshots old - removed
                     \<and> index_meta_data_generations old snapshot index = Some uuid"
      using reference
    proof (cases rule: referenced_blobs_remove_snapshots_cases)
      case (snapshot other)
      with name show ?thesis by (auto simp: snapshot_references_def)
    next
      case (generation index' shard uuid')
      with name show ?thesis by simp
    qed
    then obtain snapshot where member: "snapshot \<in> snapshots old - removed"
      and meta: "index_meta_data_generations old snapshot index = Some uuid" by blast
    from member meta have "snapshot \<in> index_snapshots old index - removed"
      by (auto simp: index_snapshots_def)
    with unused meta show False by blast
  next
    assume "\<exists>root \<in> referenced_blobs (remove_snapshots removed updates old).
              blob_name \<in> blob_children repository_store root"
    then obtain root where "blob_name \<in> blob_children repository_store root" by blast
    from blob_children_data_blob[OF this] name show False by auto
  qed
qed

text \<open>
  Nothing in a dropped index container is referenced by the new data. A direct reference of the new
  data is in an index that some remaining snapshot has, and the blobs below it are in the same
  container.
\<close>

lemma reachable_blobs_remaining_indices:
  assumes "blob_name \<in> reachable_blobs repository_store (remove_snapshots removed updates old)"
    and "blob_index blob_name = Some index"
  shows "index \<in> data_indices (remove_snapshots removed updates old)"
proof -
  have direct: "\<And>blob_name index. blob_name \<in> referenced_blobs (remove_snapshots removed updates old)
        \<Longrightarrow> blob_index blob_name = Some index
        \<Longrightarrow> index \<in> data_indices (remove_snapshots removed updates old)"
  proof -
    fix blob_name index
    assume ref: "blob_name \<in> referenced_blobs (remove_snapshots removed updates old)"
      and idx: "blob_index blob_name = Some index"
    from ref show "index \<in> data_indices (remove_snapshots removed updates old)"
    proof (cases rule: referenced_blobs_remove_snapshots_cases)
      case (snapshot other)
      with idx have "other \<in> index_snapshots old index"
        by (auto simp: snapshot_references_def index_snapshots_def)
      with snapshot show ?thesis by (auto simp: remove_snapshots_data_indices)
    next
      case (generation index' shard uuid)
      with idx show ?thesis by (auto simp: remove_snapshots_data_indices)
    qed
  qed
  from reachable_blobs_cases[OF assms(1)] show ?thesis
  proof
    assume "blob_name \<in> referenced_blobs (remove_snapshots removed updates old)"
    from direct[OF this assms(2)] show ?thesis .
  next
    assume "\<exists>root \<in> referenced_blobs (remove_snapshots removed updates old).
              blob_name \<in> blob_children repository_store root"
    then obtain root where root: "root \<in> referenced_blobs (remove_snapshots removed updates old)"
      and child: "blob_name \<in> blob_children repository_store root" by blast
    from blob_children_data_blob[OF child] obtain index' shard uuid where
      "blob_name = Data_blob index' shard uuid" by blast
    with assms(2) have "index' = index" by simp
    with \<open>blob_name = Data_blob index' shard uuid\<close>
    have "blob_shard blob_name = Some (index, shard)" by simp
    have "\<exists>shard'. blob_shard root = Some (index, shard')"
    proof (cases root)
      case (Shard_generation_blob index'' shard'' uuid'')
      with child \<open>blob_name = Data_blob index' shard uuid\<close>
      show ?thesis
        by (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)
          (use \<open>index' = index\<close> in auto)
    next
      case (Shard_snapshot_blob index'' shard'' snapshot)
      with child \<open>blob_name = Data_blob index' shard uuid\<close>
      show ?thesis
        by (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)
          (use \<open>index' = index\<close> in auto)
    qed (use child in \<open>auto simp: blob_children_def\<close>)
    then obtain shard' where "blob_shard root = Some (index, shard')" by blast
    then have "blob_index root = Some index" by (cases root) auto
    from direct[OF root this] show ?thesis .
  qed
qed

lemma removed_containers_unreferenced:
  assumes "blob_index blob_name = Some index"
    and "index \<in> removed_containers (remove_snapshots removed updates old) listed"
  shows "blob_name \<notin> reachable_blobs repository_store (remove_snapshots removed updates old)"
  using assms reachable_blobs_remaining_indices by (auto simp: removed_containers_def)

subsection \<open>What the delete assumes of the data it reads, and what it keeps\<close>

text \<open>
  The history of a shard is sound for the data when, for every snapshot the data records for a
  shard, the shard's generation blob has an entry under the snapshot's name that lists at least
  the files of the snapshot's shard-level @{text "snap-"} blob, and both blobs are present with
  their content. It is a lower bound, an inclusion: the entries may list more
  (the sound shard generation clause, SH-G6 and FN-G1 at the system level). The delete needs it to
  tell which data blobs the snapshots that stay use, since it keeps those that the new shard
  generation blob lists.
\<close>

definition history_sound :: "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> bool"
  where "history_sound repository_store repository_data =
    (\<forall>snapshot \<in> snapshots repository_data. \<forall>index shard.
       (index, shard) \<in> snapshot_shards repository_data snapshot
       \<longrightarrow> (\<exists>uuid entries files.
              shard_generations repository_data index shard = Some (Shard_generation uuid)
              \<and> repository_store (Shard_generation_blob index shard uuid)
                  = Some (Shard_generation_content entries)
              \<and> repository_store (Shard_snapshot_blob index shard snapshot)
                  = Some (Shard_snapshot_content files)
              \<and> entry_includes entries (snapshot_name_of snapshot) files))"

text \<open>
  The entries of the shard generation blob that the data records for a shard
  (@{text "buildBlobStoreIndexShardSnapshots"}, @{text "BlobStoreRepository.java:4250-4270"}): the
  content of the blob, or none for a shard whose generation is @{const New_shard_generation}.
\<close>

definition old_shard_entries ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_snapshot_files \<Rightarrow> bool"
  where "old_shard_entries repository_store repository_data index shard entries =
    ((shard_generations repository_data index shard = Some New_shard_generation
      \<and> entries_empty entries)
     \<or> (\<exists>uuid. shard_generations repository_data index shard = Some (Shard_generation uuid)
               \<and> repository_store (Shard_generation_blob index shard uuid)
                   = Some (Shard_generation_content entries)))"

text \<open>
  What the delete did to one shard: the entries it kept, and either the new shard generation blob it
  wrote, which holds exactly those entries and lists at least one snapshot, or the deleted marker,
  when none is left.
\<close>

definition rewrite_matches ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> snapshot_id set \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_update
    \<Rightarrow> shard_snapshot_files \<Rightarrow> bool"
  where "rewrite_matches repository_store old removed index shard update retained =
    (\<exists>entries. old_shard_entries repository_store old index shard entries
               \<and> retained = retain_entries (surviving_names old removed index) entries
               \<and> (case update of
                    Updated_shard_generation uuid \<Rightarrow>
                      \<not> entries_empty retained
                    \<and> repository_store (Shard_generation_blob index shard uuid)
                        = Some (Shard_generation_content retained)
                  | Deleted_shard_generation \<Rightarrow> entries_empty retained))"

text \<open>
  A snapshot that stays and has a shard keeps its entry. Its shard-level @{text "snap-"} blob is
  present, the files it lists are among those the retained entries list, and so the retained
  entries are not empty.
\<close>

lemma survivor_keeps_entry:
  assumes sound: "history_sound repository_store old"
    and member: "snapshot \<in> index_snapshots old index - removed"
    and covers: "(index, shard) \<in> snapshot_shards old snapshot"
    and entries: "old_shard_entries repository_store old index shard entries"
  shows "\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                  = Some (Shard_snapshot_content files)
                 \<and> files \<subseteq> listed_files (retain_entries (surviving_names old removed index) entries)
                 \<and> \<not> entries_empty (retain_entries (surviving_names old removed index) entries)"
proof -
  from member have snapshot_member: "snapshot \<in> snapshots old"
    and not_removed: "snapshot \<notin> removed" by (auto simp: index_snapshots_def)
  from sound snapshot_member covers obtain uuid entries' files where
    generation: "shard_generations old index shard = Some (Shard_generation uuid)"
    and blob: "repository_store (Shard_generation_blob index shard uuid)
                 = Some (Shard_generation_content entries')"
    and snapshot_blob: "repository_store (Shard_snapshot_blob index shard snapshot)
                          = Some (Shard_snapshot_content files)"
    and listed_in_entry: "entry_includes entries' (snapshot_name_of snapshot) files"
    unfolding history_sound_def by blast
  from entries generation blob have same: "entries = entries'"
    by (auto simp: old_shard_entries_def)
  from listed_in_entry same obtain listed where entry: "entries (snapshot_name_of snapshot) = Some listed"
    and subset: "files \<subseteq> listed" by (auto simp: entry_includes_def)
  have kept: "snapshot_name_of snapshot \<in> surviving_names old removed index"
    using member by (auto simp: surviving_names_def)
  have retained_entry: "retain_entries
                            (surviving_names old removed index)
                            entries
                            (snapshot_name_of snapshot)
                        =
                         Some listed"
    using kept entry by (simp add: retain_entries_def)
  have "files \<subseteq> listed_files (retain_entries (surviving_names old removed index) entries)"
    using subset retained_entry by (auto simp: listed_files_def)
  moreover have "\<not> entries_empty (retain_entries (surviving_names old removed index) entries)"
    using retained_entry by (auto simp: entries_empty_def)
  ultimately show ?thesis using snapshot_blob by blast
qed

text \<open>
  The history of the new data is sound, if the old is and each shard the delete updated has the
  new blob it says. A shard that was not updated keeps its generation blob and its snapshots. An
  updated shard has the new blob, which holds the entries of the snapshots that stay, each unchanged.
\<close>

lemma history_sound_remove_snapshots:
  assumes sound: "history_sound repository_store old"
    and match: "\<And>index shard update. updates (index, shard) = Some update
                  \<Longrightarrow> \<exists>retained. rewrite_matches
                                   repository_store
                                   old
                                   removed
                                   index
                                   shard
                                   update
                                   retained"
  shows "history_sound repository_store (remove_snapshots removed updates old)"
  unfolding history_sound_def
proof (intro ballI allI impI)
  fix snapshot index shard
  assume member: "snapshot \<in> snapshots (remove_snapshots removed updates old)"
    and covers: "(index, shard) \<in> snapshot_shards (remove_snapshots removed updates old) snapshot"
  from member have in_old: "snapshot \<in> snapshots old" and not_removed: "snapshot \<notin> removed" by simp_all
  from covers not_removed have covers_old: "(index, shard) \<in> snapshot_shards old snapshot"
    by (simp add: remove_snapshots_def)
  have survivor: "snapshot \<in> index_snapshots old index - removed"
    using in_old not_removed covers_old by (auto simp: index_snapshots_def)
  from sound in_old covers_old obtain uuid entries files where
    generation: "shard_generations old index shard = Some (Shard_generation uuid)"
    and blob: "repository_store (Shard_generation_blob index shard uuid)
                 = Some (Shard_generation_content entries)"
    and snapshot_blob: "repository_store (Shard_snapshot_blob index shard snapshot)
                          = Some (Shard_snapshot_content files)"
    and listed_in_entry: "entry_includes entries (snapshot_name_of snapshot) files"
    unfolding history_sound_def by blast
  have entries_ok: "old_shard_entries repository_store old index shard entries"
    using generation blob by (auto simp: old_shard_entries_def)
  show "\<exists>uuid entries files.
          shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)
          \<and> repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content entries)
          \<and> repository_store (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)
          \<and> entry_includes entries (snapshot_name_of snapshot) files"
  proof (cases "updates (index, shard)")
    case None
    with generation survivor show ?thesis
      using blob snapshot_blob listed_in_entry by (auto simp: remove_snapshots_def)
  next
    case (Some update)
    from match[OF Some] obtain retained where
      matches: "rewrite_matches repository_store old removed index shard update retained" by blast
    then obtain entries'' where old_entries: "old_shard_entries
                                                  repository_store
                                                  old
                                                  index
                                                  shard
                                                  entries''"
      and retained: "retained = retain_entries (surviving_names old removed index) entries''"
      and result: "case update of
            Updated_shard_generation uuid \<Rightarrow>
              \<not> entries_empty retained
            \<and> repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
      by (auto simp: rewrite_matches_def)
    from old_entries generation blob have same: "entries'' = entries"
      by (auto simp: old_shard_entries_def)
    from survivor_keeps_entry[OF sound survivor covers_old entries_ok]
    have nonempty: "\<not> entries_empty (retain_entries (surviving_names old removed index) entries)" by blast
    from listed_in_entry obtain listed where entry: "entries (snapshot_name_of snapshot) = Some listed"
      and subset: "files \<subseteq> listed" by (auto simp: entry_includes_def)
    have kept: "snapshot_name_of snapshot \<in> surviving_names old removed index"
      using survivor by (auto simp: surviving_names_def)
    show ?thesis
    proof (cases update)
      case (Updated_shard_generation new_uuid)
      with result retained same have
        new_blob: "repository_store (Shard_generation_blob index shard new_uuid)
                     = Some (Shard_generation_content (retain_entries (surviving_names
                                                                           old
                                                                           removed
                                                                           index) entries))"
        by simp
      have "entry_includes
                (retain_entries (surviving_names old removed index) entries)
                (snapshot_name_of snapshot)
                files"
        using kept entry subset by (auto simp: entry_includes_def retain_entries_def)
      with Some Updated_shard_generation new_blob snapshot_blob survivor
      show ?thesis
        by (auto simp: remove_snapshots_def)
    next
      case Deleted_shard_generation
      with result retained same nonempty show ?thesis by simp
    qed
  qed
qed

text \<open>
  The references of the new data are present, if the old data's are, and each shard the delete
  updated has the new blob it says, with the files it lists present. The files of the new blob are
  among those of the old one, which the old data reaches.
\<close>

lemma references_present_remove_snapshots:
  assumes present: "references_present repository_store old"
    and match: "\<And>index shard uuid. updates (index, shard) = Some (Updated_shard_generation uuid)
                  \<Longrightarrow> \<exists>retained. rewrite_matches
                                   repository_store
                                   old
                                   removed
                                   index
                                   shard
                                   (Updated_shard_generation uuid)
                                   retained"
  shows "references_present repository_store (remove_snapshots removed updates old)"
proof -
  have old_present: "reachable_blobs repository_store old \<subseteq> present_blobs repository_store"
    using present by (simp add: references_present_def)
  have written: "written_shard_generation_blobs updates \<subseteq> present_blobs repository_store"
  proof
    fix blob_name
    assume "blob_name \<in> written_shard_generation_blobs updates"
    then obtain index shard uuid where name: "blob_name = Shard_generation_blob index shard uuid"
      and update: "updates (index, shard) = Some (Updated_shard_generation uuid)"
      by (auto simp: written_shard_generation_blobs_def)
    from match[OF update] obtain retained where
      "rewrite_matches
           repository_store
           old
           removed
           index
           shard
           (Updated_shard_generation uuid)
           retained" by blast
    then show "blob_name \<in> present_blobs repository_store"
      using name by (auto simp: rewrite_matches_def present_blobs_def)
  qed
  have referenced: "referenced_blobs (remove_snapshots removed updates old) \<subseteq> present_blobs repository_store"
    using referenced_blobs_remove_snapshots[of removed updates old] old_present written
      referenced_blobs_reachable[of old repository_store] by blast
  have children: "\<And>root child. root \<in> referenced_blobs (remove_snapshots removed updates old)
        \<Longrightarrow> child \<in> blob_children repository_store root \<Longrightarrow> child \<in> present_blobs repository_store"
  proof -
    fix root child
    assume root: "root \<in> referenced_blobs (remove_snapshots removed updates old)"
      and child: "child \<in> blob_children repository_store root"
    from referenced_blobs_remove_snapshots root consider
        (old_root) "root \<in> referenced_blobs old"
      | (new_root) "root \<in> written_shard_generation_blobs updates" by blast
    then show "child \<in> present_blobs repository_store"
    proof cases
      case old_root
      with child old_present show ?thesis
        by (auto simp: reachable_blobs_def blob_closure_def)
    next
      case new_root
      then obtain index shard uuid where name: "root = Shard_generation_blob index shard uuid"
        and update: "updates (index, shard) = Some (Updated_shard_generation uuid)"
        by (auto simp: written_shard_generation_blobs_def)
      from match[OF update] obtain retained entries where
        old_entries: "old_shard_entries repository_store old index shard entries"
        and retained: "retained = retain_entries (surviving_names old removed index) entries"
        and nonempty: "\<not> entries_empty retained"
        and blob: "repository_store (Shard_generation_blob index shard uuid)
                     = Some (Shard_generation_content retained)"
        by (auto simp: rewrite_matches_def)
      from child name blob obtain uuid' where
        child_name: "child = Data_blob index shard uuid'" and listed_file: "Stored_file uuid' \<in> listed_files retained"
        by (auto simp: blob_children_def stored_data_blobs_def)
      have not_new: "\<not> (shard_generations old index shard = Some New_shard_generation
                        \<and> entries_empty entries)"
      proof
        assume "shard_generations old index shard = Some New_shard_generation
                \<and> entries_empty entries"
        then have "entries_empty retained" by (simp add: retained entries_empty_def retain_entries_def)
        with nonempty show False by blast
      qed
      from old_entries not_new obtain old_uuid where
        generation: "shard_generations old index shard = Some (Shard_generation old_uuid)"
        and old_blob: "repository_store (Shard_generation_blob index shard old_uuid)
                         = Some (Shard_generation_content entries)"
        by (auto simp: old_shard_entries_def)
      have root_old: "Shard_generation_blob index shard old_uuid \<in> referenced_blobs old"
        using generation by (auto simp: referenced_blobs_def shard_generation_blobs_def)
      from listed_file retained listed_files_retain_entries
      have "Stored_file uuid' \<in> listed_files entries" by blast
      with old_blob child_name have "child \<in> blob_children repository_store (Shard_generation_blob
                                                                                 index
                                                                                 shard
                                                                                 old_uuid)"
        by (auto simp: blob_children_def stored_data_blobs_def)
      with root_old old_present show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
    qed
  qed
  show ?thesis
    unfolding references_present_def reachable_blobs_def blob_closure_def
    using referenced children by blast
qed

text \<open>
  A shard that a delete rewrote has no removed blob that the new data reaches. The blobs of the
  removal list for the shard, from the listing of the shard container taken before the rewrite, are
  not named by the new data: not by a snapshot that stays, nor by the new shard generation blob, nor
  below either. The proof needs the soundness of the history for the snapshots that stay, which
  tells that the files they use are among those the retained entries list.
\<close>

lemma shard_removal_blobs_unreferenced:
  assumes sound: "history_sound repository_store old"
    and names: "\<forall>blob_name \<in> names. blob_shard blob_name = Some (index, shard)"
    and update: "updates (index, shard) = Some update"
    and match: "rewrite_matches repository_store old removed index shard update retained"
    and fresh: "\<forall>uuid. update = Updated_shard_generation uuid
                  \<longrightarrow> Shard_generation_blob index shard uuid \<notin> names"
  shows "shard_removal_blobs (index_snapshots old index - removed) retained names
           \<inter> reachable_blobs repository_store (remove_snapshots removed updates old) = {}"
proof (rule equals0I)
  fix blob_name
  assume member: "blob_name \<in> shard_removal_blobs
                                  (index_snapshots old index - removed)
                                  retained
                                  names
                    \<inter> reachable_blobs repository_store (remove_snapshots removed updates old)"
  then have removal: "blob_name \<in> shard_removal_blobs
                                      (index_snapshots old index - removed)
                                      retained
                                      names"
    and reach: "blob_name \<in> reachable_blobs repository_store (remove_snapshots removed updates old)"
    by blast+
  from removal have in_names: "blob_name \<in> names"
    by (auto simp: shard_removal_blobs_def split: if_splits)
  with names have shard_of: "blob_shard blob_name = Some (index, shard)" by blast
  from match obtain entries where old_entries: "old_shard_entries
                                                    repository_store
                                                    old
                                                    index
                                                    shard
                                                    entries"
    and retained: "retained = retain_entries (surviving_names old removed index) entries"
    and result: "case update of
            Updated_shard_generation uuid \<Rightarrow>
              \<not> entries_empty retained
            \<and> repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
    by (auto simp: rewrite_matches_def)
  have covered: "\<And>snapshot. snapshot \<in> snapshots old - removed
      \<Longrightarrow> (index, shard) \<in> snapshot_shards old snapshot
      \<Longrightarrow> snapshot \<in> index_snapshots old index - removed
        \<and> (\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                     = Some (Shard_snapshot_content files)
                   \<and> files \<subseteq> listed_files retained)
        \<and> \<not> entries_empty retained"
  proof -
    fix snapshot
    assume member: "snapshot \<in> snapshots old - removed"
      and covers: "(index, shard) \<in> snapshot_shards old snapshot"
    then have survivor: "snapshot \<in> index_snapshots old index - removed"
      by (auto simp: index_snapshots_def)
    from survivor_keeps_entry[OF sound survivor covers old_entries] retained
    show "snapshot \<in> index_snapshots old index - removed
          \<and> (\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                       = Some (Shard_snapshot_content files)
                     \<and> files \<subseteq> listed_files retained)
          \<and> \<not> entries_empty retained"
      using survivor by blast
  qed
  from reachable_blobs_cases[OF reach] show False
  proof
    assume "blob_name \<in> referenced_blobs (remove_snapshots removed updates old)"
    then show False
    proof (cases rule: referenced_blobs_remove_snapshots_cases)
      case (snapshot other)
      from snapshot(2) shard_of obtain other_shard where
        name: "blob_name = Shard_snapshot_blob index other_shard other"
        and covers: "(index, other_shard) \<in> snapshot_shards old other"
        by (cases blob_name) (auto simp: snapshot_references_def)
      with shard_of have "other_shard = shard" by simp
      with covers have "(index, shard) \<in> snapshot_shards old other" by simp
      from covered[OF snapshot(1) this] have survivor: "other \<in> index_snapshots old index - removed"
        and nonempty: "\<not> entries_empty retained" by blast+
      from removal nonempty name survivor show False
        by (auto simp: shard_removal_blobs_def)
    next
      case (generation index' shard' uuid)
      with shard_of have "index' = index" "shard' = shard" by simp_all
      with generation have new_gen:
        "shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)"
        by simp
      from update new_gen show False
      proof (cases update)
        case (Updated_shard_generation new_uuid)
        with new_gen update have "uuid = new_uuid" by (simp add: remove_snapshots_def split: if_splits)
        with fresh Updated_shard_generation in_names generation(1) \<open>index' = index\<close> \<open>shard' = shard\<close>
        show False
          by blast
      next
        case Deleted_shard_generation
        with update new_gen show False by (simp add: remove_snapshots_def split: if_splits)
      qed
    qed
  next
    assume "\<exists>root \<in> referenced_blobs (remove_snapshots removed updates old).
              blob_name \<in> blob_children repository_store root"
    then obtain root where root: "root \<in> referenced_blobs (remove_snapshots removed updates old)"
      and child: "blob_name \<in> blob_children repository_store root" by blast
    from blob_children_data_blob[OF child] obtain index' shard' uuid where
      name: "blob_name = Data_blob index' shard' uuid" by blast
    with shard_of have "index' = index" "shard' = shard" by simp_all
    with name have name: "blob_name = Data_blob index shard uuid" by simp
    from data_blob_child_of_shard_blob[OF child[unfolded name]]
    show False
    proof
      assume "\<exists>generation_uuid entries'. root = Shard_generation_blob index shard generation_uuid
                                         \<and> repository_store root = Some (Shard_generation_content entries')
                                         \<and> Stored_file uuid \<in> listed_files entries'"
      then obtain generation_uuid entries' where root_name: "root = Shard_generation_blob
                                                                        index
                                                                        shard
                                                                        generation_uuid"
        and content: "repository_store root = Some (Shard_generation_content entries')"
        and listed_file: "Stored_file uuid \<in> listed_files entries'" by blast
      from root root_name show False
      proof (cases rule: referenced_blobs_remove_snapshots_cases)
        case (snapshot other)
        with root_name show ?thesis by (auto simp: snapshot_references_def)
      next
        case (generation index' shard' uuid')
        with root_name have "uuid' = generation_uuid" "index' = index" "shard' = shard" by simp_all
        with generation update show ?thesis
        proof (cases update)
          case (Updated_shard_generation new_uuid)
          with generation update \<open>uuid' = generation_uuid\<close> \<open>index' = index\<close> \<open>shard' = shard\<close>
          have "generation_uuid = new_uuid" by (simp add: remove_snapshots_def split: if_splits)
          with result Updated_shard_generation content root_name
          have
            "entries' = retained" "\<not> entries_empty retained" by auto
          with listed_file removal name show ?thesis
            by (auto simp: shard_removal_blobs_def)
        next
          case Deleted_shard_generation
          with generation update \<open>index' = index\<close> \<open>shard' = shard\<close>
          show ?thesis
            by (simp add: remove_snapshots_def split: if_splits)
        qed
      qed
    next
      assume "\<exists>snapshot files. root = Shard_snapshot_blob index shard snapshot
                               \<and> repository_store root = Some (Shard_snapshot_content files)
                               \<and> Stored_file uuid \<in> files"
      then obtain snapshot files where root_name: "root = Shard_snapshot_blob index shard snapshot"
        and content: "repository_store root = Some (Shard_snapshot_content files)"
        and listed_file: "Stored_file uuid \<in> files" by blast
      from root root_name show False
      proof (cases rule: referenced_blobs_remove_snapshots_cases)
        case (snapshot other)
        with root_name have other: "other = snapshot" "(index, shard) \<in> snapshot_shards old other"
          by (auto simp: snapshot_references_def)
        from covered[OF snapshot(1) other(2)] obtain files' where
          blob: "repository_store (Shard_snapshot_blob index shard other) = Some (Shard_snapshot_content files')"
          and subset: "files' \<subseteq> listed_files retained" and nonempty: "\<not> entries_empty retained"
          by blast
        from blob content root_name other(1) have "files = files'" by simp
        with listed_file subset have "Stored_file uuid \<in> listed_files retained" by blast
        with removal nonempty name show ?thesis by (auto simp: shard_removal_blobs_def)
      next
        case (generation index' shard' uuid')
        with root_name show ?thesis by simp
      qed
    qed
  qed
qed

end
