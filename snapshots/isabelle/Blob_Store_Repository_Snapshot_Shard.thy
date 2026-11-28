theory Blob_Store_Repository_Snapshot_Shard
  imports Blob_Store_Repository
begin

section \<open>Rules of @{text snapshotShard}\<close>

text \<open>
  The rules of @{text BlobStoreRepository.snapshotShard}. The in-flight record and the state they act on are in @{text Blob_Store_Repository}.
\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a cluster-state task
  is one step, a blob-store call is one step, and local computation merges into the neighbouring
  effect. The blob writes of the data node and of the master that may replace an existing blob
  (the Java passes @{text failIfAlreadyExists} false for them) set @{const blob_overwritten} if
  they find the blob present. The failure of any blob effect is not modelled.
\<close>

text \<open>
  @{text buildBlobStoreIndexShardSnapshots} (@{text "BlobStoreRepository.java:4250-4358"}): a
  @{const read_blob} of the previous shard generation blob. It yields the entries of the
  previous snapshots, the history. The Java's recovery path for a missing blob is not modelled:
  a read that does not find the blob has no step.
\<close>

definition read_shard_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_shard_generation state state' =
    (\<exists>snapshot index shard previous history repository_store'.
       shard_in_flight state (index, shard) = Some (Read_shard_generation
                                                        snapshot
                                                        index
                                                        shard
                                                        previous)
       \<and> (Blob_content (Shard_generation_content history), repository_store') \<in>
           read_blob (Shard_generation_blob index shard previous) (blob_store state)
       \<and> state' = state\<lparr>
         blob_store      := repository_store',
         shard_in_flight := (shard_in_flight state)
                              ((index, shard) \<mapsto> Write_shard_generation_blob
                                                    snapshot
                                                    index
                                                    shard
                                                    history)
       \<rparr>)"

text \<open>
  The new @{text "index-<new generation>"} blob (@{text "BlobStoreRepository.java:3687-3716"}),
  written before any data blob. The diff of the commit's files against the history
  (@{text "BlobStoreRepository.java:3591-3659"}) is local and merges into this step: it chooses
  the files the snapshot uses, and the data node chooses the new generation. Each file is either
  @{text reused}, a file of the history whose blob already exists and is not written again, or
  new, with a fresh UUID, stored or virtual. The model lets any file of the history be reused,
  which includes every reuse the Java makes: whether the Java's comparison by name, size and
  checksum is sound is not modelled. The blob is the history with one entry added, for the new
  snapshot's name (@{text "SnapshotFiles(snapshotId.getName(), ...)"}, @{text "BlobStoreRepository.java:3683"}),
  holding the reused and the new files. The Java aborts the shard snapshot if the history already
  holds the name; the rule has no such guard, because @{text write_shard_generation_blob_name_unused}
  shows that case unreachable. Only the stored new files are uploaded, so only they are
  outstanding.
\<close>

definition write_shard_generation_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_shard_generation_blob state state' =
    (\<exists>snapshot index shard history new_generation reused new_files response repository_store'.
       shard_in_flight state (index, shard) = Some (Write_shard_generation_blob
                                                        snapshot
                                                        index
                                                        shard
                                                        history)
       \<and> reused \<subseteq> listed_files history
       \<and> new_generation \<notin> used_uuids state
       \<and> data_file_uuid ` new_files \<inter> used_uuids state = {}
       \<and> new_generation \<notin> data_file_uuid ` new_files
       \<and> (response, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob index shard new_generation)
               (Shard_generation_content
                  (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files)))
               (blob_store state)
       \<and> state' = state\<lparr>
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
       \<rparr>)"

text \<open>
  @{text snapshotFile} (@{text "BlobStoreRepository.java:4399-4468"}): the upload of one data blob
  @{text "__<uuid>"}, with @{text "writeBlob(..., false)"} (@{text "line 4445"}). The uploads run
  concurrently in any order, so each step writes one blob of the outstanding set.
\<close>

definition write_data_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_data_blob state state' =
    (\<exists>snapshot index shard new_generation files outstanding uuid response repository_store'.
       shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                        snapshot
                                                        index
                                                        shard
                                                        new_generation
                                                        files
                                                        outstanding)
       \<and> uuid \<in> outstanding
       \<and> (response, repository_store') \<in>
           write_blob False (Data_blob index shard uuid) Data_content (blob_store state)
       \<and> state' = state\<lparr>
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
       \<rparr>)"

text \<open>
  The shard-level @{text "snap-<snapshot uuid>.dat"} blob (@{text "BlobStoreRepository.java:3799"}),
  written on the thread that finished the last upload, so once every data blob is written. It
  lists all the data files of this snapshot, the reused ones and the new ones.
\<close>

definition write_shard_snapshot_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_shard_snapshot_blob state state' =
    (\<exists>snapshot index shard new_generation files response repository_store'.
       shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                        snapshot
                                                        index
                                                        shard
                                                        new_generation
                                                        files
                                                        {})
       \<and> (response, repository_store') \<in>
           write_blob
               False
               (Shard_snapshot_blob index shard snapshot)
               (Shard_snapshot_content files)
               (blob_store state)
       \<and> state' = state\<lparr>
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
       \<rparr>)"

end
