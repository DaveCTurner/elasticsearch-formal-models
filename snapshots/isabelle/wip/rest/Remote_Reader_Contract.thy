theory Remote_Reader_Contract
  imports Snapshots_Base.Repository_Data
begin

section \<open>The remote read-only reader\<close>

text \<open>
  A cluster that has registered the repository read-only (@{text BlobStoreRepository} with
  @{text isReadOnly}). It has no access to the cluster state of the writing cluster and writes and
  deletes nothing: its step relation takes the blob store as an argument and returns no blob store,
  so a step of the reader changes no shared state (RR-G1, the footprint of the reader is empty).

  It finds the root by listing the repository root and taking the highest @{text "index-<generation>"}
  of the listing (@{text "latestIndexBlobId"}; the fallback to @{text "index.latest"} is excluded,
  assumption A10). The listing may be stale: it is the listing of the root at some earlier time, so
  the reader is given the set of listings the root has had (@{text history}) and takes one pair of it:
  the generation and the data of the highest root blob. It reads that root blob later
  (@{text "getRepositoryData"}), and much later it restores a snapshot of the data it read.
\<close>

text \<open>
  The local state. @{text reader_listed} is the highest root of the listing it took and
  @{text reader_data} the data it read, each as the generation and the data. @{text reader_restores}
  records every restore it attempted as the snapshot and whether every blob of the snapshot was
  found.
\<close>

record reader_local =
  reader_listed :: "(generation \<times> repository_data) option"
  reader_data :: "(generation \<times> repository_data) option"
  reader_restores :: "(snapshot_id \<times> bool) set"

definition reader_initial :: "reader_local \<Rightarrow> bool"
  where "reader_initial local =
    (reader_listed local = None \<and> reader_data local = None \<and> reader_restores local = {})"

text \<open>
  The highest root blob of a store: the generation above the empty one whose root blob is present
  and above which there is none, with the data it holds. This is what listing the root and taking the
  greatest @{text "index-<generation>"} yields.
\<close>

definition highest_root_data ::
  "repository_blob_store \<Rightarrow> generation \<Rightarrow> repository_data \<Rightarrow> bool"
  where "highest_root_data repository_store root_generation repository_data =
    (empty_repo_gen < root_generation
     \<and> repository_store (Index_generation_blob root_generation) = Some (Repository_data_blob repository_data)
     \<and> (\<forall>above. root_generation < above \<longrightarrow> repository_store (Index_generation_blob above) = None))"

subsection \<open>The steps\<close>

text \<open>
  @{text observe}: take the listing of some earlier time. @{text read_data}: read the root blob of
  the generation listed; the read finds it absent (removed since: a clean failure, no step) or finds
  the blob, which an atomic read (A9) returns whole. The step is enabled only when the blob holds the
  data that the listing showed (assumption A18: a root blob that a cleanup removed and a late
  landing re-created with other data is not read after the listing that found the earlier one).
  @{text restore}: read every blob of the snapshot in the data that was read; each read finds
  the blob of that name or fails (RR-G3: a blob name has one content, so a read never returns the
  content of another blob), and the restore succeeds when every blob is found. The last disjunct is
  a restore that fails although every blob is present: a read that overlapped the overwrite of a
  metadata blob of the snapshot (the file store deletes and writes again, a resumed cloud read
  finds another version) fails cleanly. @{text rewritten} is the set of snapshots whose metadata
  some finalize has been rewriting so far (a ghost of the world); the restore spans many reads, so
  it may meet the window at any time since it started.
\<close>

definition reader_step ::
  "reader_local \<Rightarrow> repository_blob_store \<Rightarrow> (generation \<times> repository_data) set
   \<Rightarrow> snapshot_id set \<Rightarrow> reader_local \<Rightarrow> bool"
  where "reader_step local repository_store history rewritten local' =
    ((\<exists>listing \<in> history. local' = local\<lparr>reader_listed := Some listing\<rparr>)
     \<or> (\<exists>root_generation repository_data.
           reader_listed local = Some (root_generation, repository_data)
           \<and> repository_store (Index_generation_blob root_generation)
               = Some (Repository_data_blob repository_data)
           \<and> local' = local\<lparr>reader_data := Some (root_generation, repository_data)\<rparr>)
     \<or> (\<exists>root_generation repository_data snapshot_id.
           reader_data local = Some (root_generation, repository_data)
           \<and> snapshot_id \<in> snapshots repository_data
           \<and> local' = local\<lparr>reader_restores := insert
                (snapshot_id, restorable_data repository_store repository_data snapshot_id)
                (reader_restores local)\<rparr>)
     \<or> (\<exists>root_generation repository_data snapshot_id.
           reader_data local = Some (root_generation, repository_data)
           \<and> snapshot_id \<in> snapshots repository_data
           \<and> snapshot_id \<in> rewritten
           \<and> local' = local\<lparr>reader_restores := insert (snapshot_id, False) (reader_restores local)\<rparr>))"

text \<open>
  What the reader holds is always one of the listings of the history: the data it read is the data it
  listed (the read is enabled only then), and it listed a pair of the history.
\<close>

definition reader_guarantee ::
  "reader_local \<Rightarrow> (generation \<times> repository_data) set \<Rightarrow> bool"
  where "reader_guarantee local history =
    ((\<forall>listing. reader_listed local = Some listing \<longrightarrow> listing \<in> history)
     \<and> (\<forall>listing. reader_data local = Some listing \<longrightarrow> listing \<in> history))"

lemma reader_guarantee_initial: "reader_initial local \<Longrightarrow> reader_guarantee local history"
  by (simp add: reader_initial_def reader_guarantee_def)

lemma reader_step_guarantee:
  assumes "reader_guarantee local history" and "reader_step
                                                    local
                                                    repository_store
                                                    history
                                                    rewritten
                                                    local'"
  shows "reader_guarantee local' history"
  using assms
  by (auto simp: reader_guarantee_def reader_step_def)

text \<open>
  A larger history keeps the guarantee (the history only grows).
\<close>

lemma reader_guarantee_history:
  assumes "reader_guarantee local history" and "history \<subseteq> history'"
  shows "reader_guarantee local history'"
  using assms by (auto simp: reader_guarantee_def)

text \<open>
  The restore a reader attempts does not depend on anything but the store and the data it read: its
  outcome is @{const restorable_data} of the store at the time of the restore, or a failure of a
  snapshot whose metadata was being rewritten.
\<close>

lemma reader_step_restore_result:
  assumes "reader_step local repository_store history rewritten local'"
    and "(snapshot_id, outcome) \<in> reader_restores local'" and "(snapshot_id, outcome) \<notin> reader_restores local"
  shows "\<exists>root_generation repository_data.
           reader_data local = Some (root_generation, repository_data)
           \<and> snapshot_id \<in> snapshots repository_data
           \<and> (outcome = restorable_data repository_store repository_data snapshot_id
              \<or> (outcome = False \<and> snapshot_id \<in> rewritten))"
  using assms by (auto simp: reader_step_def)

text \<open>
  DC-G7 and RR-G3. A read of a root blob that has been removed finds nothing: the step of the reader
  that reads it is not enabled, so no data comes back (a clean failure), and a read that is enabled
  returns exactly the blob that was listed.
\<close>

lemma reader_read_removed_root:
  assumes "repository_store (Index_generation_blob root_generation) = None"
    and "reader_step local repository_store history rewritten local'"
  shows "reader_data local' \<noteq> Some (root_generation, repository_data)
         \<or> reader_data local' = reader_data local"
  using assms by (auto simp: reader_step_def)

lemma reader_read_returns_listed_blob:
  assumes "reader_step local repository_store history rewritten local'"
    and "reader_data local' \<noteq> reader_data local"
    and "reader_data local' = Some (root_generation, repository_data)"
  shows "repository_store (Index_generation_blob root_generation) = Some (Repository_data_blob repository_data)"
  using assms by (auto simp: reader_step_def)

end
