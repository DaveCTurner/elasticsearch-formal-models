theory Shard_Generation_Invariants
  imports Snapshots.Repository_Data_Consistency
begin

section \<open>Sound shard generation blobs\<close>

text \<open>
  A shard generation blob @{text "indices/<index id>/<shard id>/index-<shard generation>"} lists
  the data files of every snapshot of the shard (@{text BlobStoreIndexShardSnapshots}). The data node
  writes it in step 7 of @{text snapshotShard}, before it uploads the data blobs it lists and
  before the master finalizes the snapshot (steps/M0-java-notes.md section 1). So a shard generation
  blob in the store need not be one the repository data references, and one that it does reference
  is not exact: it may list more than the data's own snapshots. The invariant is the weak one of
  DESIGN.md section 15.

  A shard generation blob that a @{type repository_data} references is sound:

  \<^enum> (lower bound) it lists every data file of every shard snapshot the data records for that
    shard;
  \<^enum> (danger bound) every data blob it lists is present, so a later snapshot that reuses a blob
    from it reuses a blob that exists;
  \<^enum> the entries it lists beyond the data's own snapshots need not be restorable, and nothing
    below requires them to be.

  The model's blob lists data files, not snapshots, so the lower bound is stated on the data files
  of the shard snapshots, which each shard-level @{text "snap-"} blob lists. The bound is the
  inequality: the shard generation blob's files are a superset of those of the data's shard
  snapshots. No definition, clause or proof in this family or in the theories before it needs
  equality between the files a shard generation blob lists and those of the data's snapshots. The
  operations that will make the superset strict are a snapshot delete that rewrites the blob
  without the removed snapshot's files (the blob may then list files of a snapshot the data no
  longer records until the next write), a failed shard snapshot whose generation blob was written
  but never reported, and a write of the blob whose outcome is ambiguous. Restore, snapshot,
  finalize and delete must work against such a blob exactly as against an exact one, which is why
  every clause below is an inclusion.
\<close>

subsection \<open>Definitions\<close>

text \<open>
  The shard generation the data records for a shard, or @{const New_shard_generation} if it records
  none. This is the generation a new snapshot of the shard is assigned
  (@{const initial_shard_statuses}).
\<close>

definition recorded_shard_generation ::
  "repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_generation"
  where "recorded_shard_generation repository_data index shard =
    (case shard_generations repository_data index shard of
       Some current \<Rightarrow> current
     | None \<Rightarrow> New_shard_generation)"

text \<open>
  The lower bound. The listed data files include the files of the shard-level @{text "snap-"}
  blob of every snapshot the data records for the shard, and each of those blobs is present. A
  superset of the files is allowed: nothing says the listed files are exactly those.
\<close>

definition shard_snapshots_listed ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> data_file set \<Rightarrow> bool"
  where "shard_snapshots_listed repository_store repository_data index shard listed =
    (\<forall>snapshot \<in> snapshots repository_data.
       (index, shard) \<in> snapshot_shards repository_data snapshot
       \<longrightarrow> (\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                     = Some (Shard_snapshot_content files)
                  \<and> files \<subseteq> listed))"

text \<open>
  A shard generation blob is sound for the data: it is present, it satisfies the lower bound
  (@{const shard_snapshots_listed}) and the danger bound (every stored data blob it lists is
  present).
\<close>

definition shard_generation_sound ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "shard_generation_sound repository_store repository_data index shard uuid =
    (\<exists>listed. repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content listed)
              \<and> shard_snapshots_listed repository_store repository_data index shard listed
              \<and> stored_data_blobs index shard listed \<subseteq> present_blobs repository_store)"

text \<open>
  The shard generation blobs the data references are sound whenever they are in the store. A
  generation the data references need not be in the store: a generation below the safe one has
  had its blobs removed by the cleanup, and the data of the safe and the pending generation are
  intact, which the corollary in @{text Safety} uses. A blob that is present never changes, so
  soundness of a present blob is stable.
\<close>

definition data_shard_generations_sound :: "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> bool"
  where "data_shard_generations_sound repository_store repository_data =
    (\<forall>index shard uuid.
       shard_generations repository_data index shard = Some (Shard_generation uuid)
       \<longrightarrow> repository_store (Shard_generation_blob index shard uuid) \<noteq> None
       \<longrightarrow> shard_generation_sound repository_store repository_data index shard uuid)"

text \<open>The shard generation UUIDs the data names are UUIDs that were chosen.\<close>

definition data_uuids_used :: "uuid set \<Rightarrow> repository_data \<Rightarrow> bool"
  where "data_uuids_used used repository_data =
    (\<forall>index shard uuid.
       shard_generations repository_data index shard = Some (Shard_generation uuid)
       \<longrightarrow> uuid \<in> used)"

text \<open>
  A shard that has reported: the generation blob it wrote lists the files of its own shard
  snapshot, and satisfies the lower bound for the data the snapshot builds on.
\<close>

definition reported_shard_sound ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "reported_shard_sound repository_store repository_data snapshot index shard uuid =
    (\<exists>listed files.
       repository_store (Shard_generation_blob index shard uuid)
         = Some (Shard_generation_content listed)
       \<and> repository_store (Shard_snapshot_blob index shard snapshot)
         = Some (Shard_snapshot_content files)
       \<and> files \<subseteq> listed
       \<and> shard_snapshots_listed repository_store repository_data index shard listed)"

subsection \<open>Data-level facts\<close>

text \<open>
  A shard the data has no generation for is recorded by no snapshot, since the data is consistent,
  so the empty list satisfies the lower bound.
\<close>

lemma shard_snapshots_listed_new:
  assumes "repository_data_consistent repository_data"
    and "shard_generations repository_data index shard = None"
  shows "shard_snapshots_listed repository_store repository_data index shard {}"
proof -
  from assms(1) have covered:
    "\<forall>snapshot \<in> snapshots repository_data. \<forall>index shard.
       (index, shard) \<in> snapshot_shards repository_data snapshot
       \<longrightarrow> shard_generations repository_data index shard \<noteq> None"
    by (simp add: repository_data_consistent_def)
  with assms(2) show ?thesis
    unfolding shard_snapshots_listed_def by blast
qed

text \<open>
  A shard snapshot that reports a generation blob satisfying the lower bound for the existing data
  makes the data that adds the snapshot sound, if the existing data was. A shard the snapshot does
  not cover keeps the generation the existing data records, whose blob is sound by assumption. A
  shard it covers has the reported blob, which lists the files of the snapshot's own shard snapshot
  and, by the lower bound for the existing data, those of every earlier snapshot of the shard.
\<close>

lemma add_snapshot_generations_sound:
  assumes "data_shard_generations_sound repository_store existing"
    and "\<And>index shard uuid. generations (index, shard) = Some (Shard_generation uuid)
           \<Longrightarrow> reported_shard_sound repository_store existing snapshot index shard uuid
             \<and> shard_generation_blob_ok repository_store index shard uuid"
  shows "data_shard_generations_sound repository_store
           (add_snapshot snapshot generations metas existing)"
  unfolding data_shard_generations_sound_def
proof (intro allI impI)
  fix index shard uuid
  assume current: "shard_generations (add_snapshot snapshot generations metas existing) index shard
                   = Some (Shard_generation uuid)"
    and present: "repository_store (Shard_generation_blob index shard uuid) \<noteq> None"
  show "shard_generation_sound
            repository_store
            (add_snapshot snapshot generations metas existing)
            index
            shard
            uuid"
  proof (cases "generations (index, shard)")
    case (Some reported)
    with current have reported: "reported = Shard_generation uuid"
      by (simp add: add_snapshot_def)
    with Some have generated: "generations (index, shard) = Some (Shard_generation uuid)" by simp
    from assms(2)[OF generated] have
      reported_sound: "reported_shard_sound repository_store existing snapshot index shard uuid"
      and ok: "shard_generation_blob_ok repository_store index shard uuid"
      by blast+
    from reported_sound obtain listed files where
      content: "repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content listed)"
      and snap: "repository_store (Shard_snapshot_blob index shard snapshot)
                 = Some (Shard_snapshot_content files)"
      and files: "files \<subseteq> listed"
      and earlier: "shard_snapshots_listed repository_store existing index shard listed"
      by (auto simp: reported_shard_sound_def)
    from ok content have danger: "stored_data_blobs index shard listed \<subseteq> present_blobs repository_store"
      by (auto simp: shard_generation_blob_ok_def)
    have "shard_snapshots_listed
              repository_store
              (add_snapshot snapshot generations metas existing)
              index
              shard
              listed"
      unfolding shard_snapshots_listed_def
    proof (intro ballI impI)
      fix other
      assume member: "other \<in> snapshots (add_snapshot snapshot generations metas existing)"
        and recorded: "(index, shard) \<in> snapshot_shards
                                           (add_snapshot snapshot generations metas existing) other"
      show "\<exists>files. repository_store (Shard_snapshot_blob index shard other)
                      = Some (Shard_snapshot_content files)
                    \<and> files \<subseteq> listed"
      proof (cases "other = snapshot")
        case True
        with snap files show ?thesis by blast
      next
        case False
        with member recorded earlier show ?thesis
          by (auto simp: add_snapshot_def shard_snapshots_listed_def)
      qed
    qed
    with content danger show ?thesis by (auto simp: shard_generation_sound_def)
  next
    case None
    with current have old: "shard_generations existing index shard = Some (Shard_generation uuid)"
      by (simp add: add_snapshot_def)
    from assms(1) old present have "shard_generation_sound
                                        repository_store
                                        existing
                                        index
                                        shard
                                        uuid"
      by (simp add: data_shard_generations_sound_def)
    then obtain listed where
      content: "repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content listed)"
      and earlier: "shard_snapshots_listed repository_store existing index shard listed"
      and danger: "stored_data_blobs index shard listed \<subseteq> present_blobs repository_store"
      by (auto simp: shard_generation_sound_def)
    have "shard_snapshots_listed
              repository_store
              (add_snapshot snapshot generations metas existing)
              index
              shard
              listed"
      unfolding shard_snapshots_listed_def
    proof (intro ballI impI)
      fix other
      assume member: "other \<in> snapshots (add_snapshot snapshot generations metas existing)"
        and recorded: "(index, shard) \<in> snapshot_shards
                                           (add_snapshot snapshot generations metas existing) other"
      from None recorded have "other \<noteq> snapshot"
        by (auto simp: add_snapshot_def)
      with member recorded earlier show "\<exists>files. repository_store
                                                   (Shard_snapshot_blob index shard other)
                                                 = Some (Shard_snapshot_content files)
                                                 \<and> files \<subseteq> listed"
        by (auto simp: add_snapshot_def shard_snapshots_listed_def)
    qed
    with content danger show ?thesis by (auto simp: shard_generation_sound_def)
  qed
qed

text \<open>The UUIDs the data that adds a snapshot names are those of the old data and those the shards reported.\<close>

lemma add_snapshot_uuids_used:
  assumes "data_uuids_used used existing"
    and "\<And>index shard uuid. generations (index, shard) = Some (Shard_generation uuid)
           \<Longrightarrow> uuid \<in> used"
  shows "data_uuids_used used (add_snapshot snapshot generations metas existing)"
  using assms
  by (auto simp: data_uuids_used_def add_snapshot_def split: option.splits)

end
