theory Blob_Store_Repository_Finalize
  imports Blob_Store_Repository
begin

section \<open>Rules of @{text finalizeSnapshot} and of the cleanup that follows it\<close>

text \<open>
  The rules of @{text BlobStoreRepository.finalizeSnapshot} and of the cleanup of old metadata that follows a finalize.
\<close>

text \<open>
  Step 1 of @{text finalizeSnapshot} (@{text "BlobStoreRepository.java:1974"}):
  @{text getRepositoryData}, which returns the existing @{type repository_data}, normally the
  cached copy. The model reads the blob @{text "index-<expected>"}, or takes the empty data for
  the empty generation, which has no blob. The Java reads the cache, so the model is a
  deliberate over-approximation: it lets the data be as fresh as the read.

  The index metadata blobs of the snapshot (@{text "lines 2067-2077"}) get fresh UUIDs, chosen
  here because the choice is local. One blob per index of the snapshot. The Java skips the write
  of an index metadata blob that the existing data already maps (deduplication); the model always
  writes a new one, but @{type repository_data} can already map two snapshots to one blob.
\<close>

definition get_repository_data :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "get_repository_data state state' =
    (\<exists>snapshot generations expected existing metas repository_store'.
       in_flight state = Some (Get_repository_data snapshot generations expected)
       \<and> (if expected = empty_repo_gen
          then existing = empty_repository_data \<and> repository_store' = blob_store state
          else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                 read_blob (Index_generation_blob expected) (blob_store state))
       \<and> (\<forall>index. (metas index \<noteq> None) = (\<exists>shard. generations (index, shard) \<noteq> None))
       \<and> (\<forall>index uuid. metas index = Some uuid \<longrightarrow> uuid \<notin> used_uuids state)
       \<and> state' = state\<lparr>
         blob_store := repository_store',
         in_flight  := Some (Write_metadata_blobs
                                 snapshot
                                 generations
                                 expected
                                 existing
                                 metas
                                 (snapshot_metadata_blobs snapshot metas)),
         used_uuids := used_uuids state \<union> {uuid. \<exists>index. metas index = Some uuid}
       \<rparr>)"

text \<open>
  The concurrent writes of step 3 (@{text "BlobStoreRepository.java:1996-2102"}): the root
  @{text "meta-<snapshot uuid>.dat"}, the index @{text "meta-<uuid>.dat"} and the root
  @{text "snap-<snapshot uuid>.dat"}. They are format writes, with @{text failIfAlreadyExists}
  false, and in any order, so each step writes one blob of the outstanding set.
\<close>

definition write_metadata_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_metadata_blob state state' =
    (\<exists>snapshot generations expected existing metas outstanding blob_name response repository_store'.
       in_flight state = Some (Write_metadata_blobs
                                   snapshot
                                   generations
                                   expected
                                   existing
                                   metas
                                   outstanding)
       \<and> blob_name \<in> outstanding
       \<and> (response, repository_store') \<in>
           write_blob False blob_name (metadata_blob_content blob_name) (blob_store state)
       \<and> state' = state\<lparr>
         blob_store       := repository_store',
         in_flight        := Some (Write_metadata_blobs
                                       snapshot
                                       generations
                                       expected
                                       existing
                                       metas
                                       (outstanding - {blob_name})),
         blob_overwritten := (blob_overwritten state \<or> blob_store state blob_name \<noteq> None)
       \<rparr>)"

subsection \<open>Rules of the cleanup\<close>

text \<open>
  One blob of a cleanup's list is deleted (@{text "BlobStoreRepository.java:2263-2285"}, the bulk
  @{text deleteBlobsIgnoringIfNotExists} on a snapshot thread). The Java deletes the whole list
  in one call that only logs a failure, and the model deletes its blobs one per step, in any
  order, by the container's delete (DESIGN.md section 3.1, decision 3). Deleting a blob that is
  already absent is not an error. The store is reliable, so there is no failed or partial delete.
\<close>

definition delete_old_metadata_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "delete_old_metadata_blob state state' =
    (\<exists>outstanding blob_name response repository_store'.
       Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state
       \<and> blob_name \<in> outstanding
       \<and> (response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                             {blob_name}
                                             (blob_store state)
       \<and> state' = state\<lparr>
         blob_store        := repository_store',
         cleanup_in_flight := add_cleanup
                                (outstanding - {blob_name})
                                (cleanup_in_flight state
                                 - {Delete_old_metadata_blobs outstanding})
       \<rparr>)"

end
