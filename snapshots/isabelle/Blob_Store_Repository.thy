theory Blob_Store_Repository
  imports Repository_Data_Cleanup Cluster_State
begin

section \<open>@{text BlobStoreRepository}\<close>

text \<open>
  The repository's operations as in-flight records and rules: the root-blob protocol
  (@{text writeIndexGen}), @{text finalizeSnapshot}, @{text snapshotShard} and the reads of a
  restore. Each Java method is a record whose constructors are the positions in the method, and
  each effect of the method is one rule that moves a record to its next position (DESIGN.md
  section 3). The state they act on, @{text repository_state}, is defined here with the rules.

  Naming of variables. The record fields @{text blob_store}, @{text repository_metadata},
  @{text generation}, @{text pending_generation}, @{text snapshots},
  @{text shard_generations}, @{text snapshots_in_progress} and @{text in_flight} are selector
  functions, so a bound variable of the same name would hide the selector. Theories therefore
  call a blob store value @{text repository_store}, a generation read from the cluster state
  @{text root_generation}, and a value of type @{type repository_data} @{text repository_data}
  (its fields are read with @{text "snapshots repository_data"}). Every other variable is named for
  its type or role.
\<close>

subsection \<open>The root-blob protocol in flight\<close>

text \<open>
  A running @{text writeIndexGen} (@{text "BlobStoreRepository.java:3025-3265"}) is a record with
  a position. The constructors are the positions, named after the phases of the method, and carry
  the local variables live there: the @{type repository_data} being written, the
  @{text expected_generation} (the safe generation the writer believes current) and, once step 1
  has run, the claimed @{text new_generation}. The state a position carries is first order, so
  what an operation may still do is a function defined by recursion over the constructors.
\<close>

datatype write_index_gen =
    Set_pending_generation repository_data generation
    \<comment> \<open>before step 1, the local check @{text "genId == expectedGen"} done\<close>
  | Ensure_safe_generation_exists repository_data generation generation
    \<comment> \<open>step 1 done, about to run @{text ensureSafeGenerationExists}\<close>
  | Mark_repo_corrupted generation
    \<comment> \<open>the safe generation's blob was found missing, about to run @{text markRepoCorrupted}\<close>
  | Write_index_blob repository_data generation generation
    \<comment> \<open>about to write @{text "index-<new_generation>"}\<close>
  | Write_index_latest repository_data generation generation
    \<comment> \<open>root blob written, about to write @{text "index.latest"}\<close>
  | Set_safe_generation repository_data generation generation
    \<comment> \<open>both writes done, about to run step 3\<close>

text \<open>The generation the writer believes is the safe one.\<close>

primrec expected_generation :: "write_index_gen \<Rightarrow> generation"
  where "expected_generation (Set_pending_generation repository_data expected) = expected"
  | "expected_generation (Ensure_safe_generation_exists repository_data expected new) = expected"
  | "expected_generation (Mark_repo_corrupted expected) = expected"
  | "expected_generation (Write_index_blob repository_data expected new) = expected"
  | "expected_generation (Write_index_latest repository_data expected new) = expected"
  | "expected_generation (Set_safe_generation repository_data expected new) = expected"

text \<open>The generation the operation has claimed in step 1, once it has claimed one.\<close>

primrec claimed_generation :: "write_index_gen \<Rightarrow> generation option"
  where "claimed_generation (Set_pending_generation repository_data expected) = None"
  | "claimed_generation (Ensure_safe_generation_exists repository_data expected new) = Some new"
  | "claimed_generation (Mark_repo_corrupted expected) = None"
  | "claimed_generation (Write_index_blob repository_data expected new) = Some new"
  | "claimed_generation (Write_index_latest repository_data expected new) = Some new"
  | "claimed_generation (Set_safe_generation repository_data expected new) = Some new"

text \<open>The @{type repository_data} the operation is writing, while it still needs it.\<close>

primrec operation_repository_data :: "write_index_gen \<Rightarrow> repository_data option"
  where "operation_repository_data (Set_pending_generation repository_data expected) =
    Some repository_data"
  | "operation_repository_data (Ensure_safe_generation_exists repository_data expected new) =
    Some repository_data"
  | "operation_repository_data (Mark_repo_corrupted expected) = None"
  | "operation_repository_data (Write_index_blob repository_data expected new) =
    Some repository_data"
  | "operation_repository_data (Write_index_latest repository_data expected new) =
    Some repository_data"
  | "operation_repository_data (Set_safe_generation repository_data expected new) =
    Some repository_data"

text \<open>Positions at which the operation has claimed a generation but not yet written its root blob.\<close>

primrec index_blob_unwritten :: "write_index_gen \<Rightarrow> bool"
  where "index_blob_unwritten (Set_pending_generation repository_data expected) = False"
  | "index_blob_unwritten (Ensure_safe_generation_exists repository_data expected new) = True"
  | "index_blob_unwritten (Mark_repo_corrupted expected) = False"
  | "index_blob_unwritten (Write_index_blob repository_data expected new) = True"
  | "index_blob_unwritten (Write_index_latest repository_data expected new) = False"
  | "index_blob_unwritten (Set_safe_generation repository_data expected new) = False"

text \<open>Positions after the root blob has been written.\<close>

primrec index_blob_written :: "write_index_gen \<Rightarrow> bool"
  where "index_blob_written (Set_pending_generation repository_data expected) = False"
  | "index_blob_written (Ensure_safe_generation_exists repository_data expected new) = False"
  | "index_blob_written (Mark_repo_corrupted expected) = False"
  | "index_blob_written (Write_index_blob repository_data expected new) = False"
  | "index_blob_written (Write_index_latest repository_data expected new) = True"
  | "index_blob_written (Set_safe_generation repository_data expected new) = True"

subsection \<open>The finalize in flight\<close>

text \<open>
  A running @{text finalizeSnapshot} (@{text "BlobStoreRepository.java:1942-2133"}), on the master.
  The positions are the phases of the method. @{text expected} is the root generation the master
  believes current (@{text repositoryStateId}), and @{text generations} is the context's updated
  shard generations, taken from the snapshot's shard statuses when finalize starts.

  \<^item> @{text Get_repository_data}: about to obtain the existing @{type repository_data}, and
    to choose the names of the index metadata blobs;
  \<^item> @{text Write_metadata_blobs}: the root @{text "meta-"}, the index @{text "meta-"} and the
    root @{text "snap-"} blobs are written concurrently in any order. The record holds the set of
    names not yet written, and each step writes one. When it is empty the master computes the new
    @{type repository_data} and calls @{text writeIndexGen};
  \<^item> @{text Write_index_gen}: the root-blob protocol of the previous section is running for this
    snapshot. The protocol's positions are a field, because @{text writeIndexGen} is shared by
    every operation that changes the root blob, and the state filter at its last step needs to
    know which snapshot is completing.
\<close>

datatype finalize_snapshot =
    Get_repository_data snapshot_id "index_id \<times> shard_id \<Rightarrow> shard_generation option" generation
  | Write_metadata_blobs snapshot_id "index_id \<times> shard_id \<Rightarrow> shard_generation option" generation
      repository_data "index_id \<Rightarrow> uuid option" "blob_name set"
  | Write_index_gen snapshot_id write_index_gen

text \<open>The snapshot being finalized.\<close>

primrec finalizing_snapshot :: "finalize_snapshot \<Rightarrow> snapshot_id"
  where "finalizing_snapshot (Get_repository_data snapshot generations expected) = snapshot"
  | "finalizing_snapshot (Write_metadata_blobs
                              snapshot
                              generations
                              expected
                              existing
                              metas
                              outstanding)
     =
      snapshot"
  | "finalizing_snapshot (Write_index_gen snapshot protocol) = snapshot"

text \<open>The root generation the finalize builds on.\<close>

primrec finalize_expected_generation :: "finalize_snapshot \<Rightarrow> generation"
  where "finalize_expected_generation (Get_repository_data snapshot generations expected) = expected"
  | "finalize_expected_generation (Write_metadata_blobs
                                       snapshot
                                       generations
                                       expected
                                       existing
                                       metas
                                       outstanding)
     =
      expected"
  | "finalize_expected_generation (Write_index_gen snapshot protocol) = expected_generation protocol"

text \<open>The position of the root-blob protocol, when the finalize has reached it.\<close>

primrec protocol_position :: "finalize_snapshot \<Rightarrow> write_index_gen option"
  where "protocol_position (Get_repository_data snapshot generations expected) = None"
  | "protocol_position (Write_metadata_blobs
                            snapshot
                            generations
                            expected
                            existing
                            metas
                            outstanding)
     =
      None"
  | "protocol_position (Write_index_gen snapshot protocol) = Some protocol"

subsection \<open>The shard snapshot in flight\<close>

text \<open>
  A running @{text snapshotShard} (@{text "BlobStoreRepository.java:3546-3836"}), on a data node.
  The positions are its phases, and the constructors carry the snapshot, index and shard and the
  local variables live there.

  \<^item> @{text Read_shard_generation}: about to read the previous shard generation blob, whose
    generation the master supplied. A first snapshot of the shard has the generation
    @{const New_shard_generation} and starts at the next position, because nothing is read;
  \<^item> @{text Write_shard_generation_blob}: the data files of the previous generation are known (the
    history). The diff against the shard's files is local. It chooses the files the snapshot uses,
    reused from the history or new, and the new generation, and the position is left by writing the
    new shard generation blob, which the Java writes before any data blob;
  \<^item> @{text Write_data_blobs}: the new generation, the data files of the snapshot (reused and
    new), and the UUIDs of the new data blobs not yet written. The uploads run concurrently, and each step writes one. When none is
    left the shard-level @{text "snap-"} blob is written;
  \<^item> @{text Report_shard_generation}: the new generation is known and every blob is written. The
    data node reports it to the master.
\<close>

datatype snapshot_shard =
    Read_shard_generation snapshot_id index_id shard_id uuid
  | Write_shard_generation_blob snapshot_id index_id shard_id "data_file set"
  | Write_data_blobs snapshot_id index_id shard_id uuid "data_file set" "uuid set"
  | Report_shard_generation snapshot_id index_id shard_id uuid

text \<open>The snapshot, index and shard of a shard snapshot.\<close>

primrec shard_snapshot_target :: "snapshot_shard \<Rightarrow> snapshot_id \<times> index_id \<times> shard_id"
  where "shard_snapshot_target (Read_shard_generation snapshot index shard previous) =
    (snapshot, index, shard)"
  | "shard_snapshot_target (Write_shard_generation_blob snapshot index shard history) =
    (snapshot, index, shard)"
  | "shard_snapshot_target (Write_data_blobs snapshot index shard new files outstanding) =
    (snapshot, index, shard)"
  | "shard_snapshot_target (Report_shard_generation snapshot index shard new) =
    (snapshot, index, shard)"

text \<open>Positions after the shard-level @{text "snap-"} blob has been written.\<close>

primrec shard_snapshot_written :: "snapshot_shard \<Rightarrow> bool"
  where "shard_snapshot_written (Read_shard_generation snapshot index shard previous) = False"
  | "shard_snapshot_written (Write_shard_generation_blob snapshot index shard history) = False"
  | "shard_snapshot_written (Write_data_blobs snapshot index shard new files outstanding) = False"
  | "shard_snapshot_written (Report_shard_generation snapshot index shard new) = True"

text \<open>
  The position at which @{text snapshotShard} begins, given the generation the master supplied. A
  shard with no previous generation reads nothing, so it begins at the write of the new generation
  blob with an empty history.
\<close>

primrec initial_shard_position ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_generation \<Rightarrow> snapshot_shard"
  where "initial_shard_position snapshot index shard New_shard_generation
         = Write_shard_generation_blob snapshot index shard {}"
  | "initial_shard_position snapshot index shard (Shard_generation uuid)
     = Read_shard_generation snapshot index shard uuid"

lemma initial_shard_position_target:
  "shard_snapshot_target (initial_shard_position snapshot index shard previous)
    = (snapshot, index, shard)"
  by (cases previous) simp_all

text \<open>The UUIDs the data node has chosen and not yet written a blob for, or still names.\<close>

primrec shard_chosen_uuids :: "snapshot_shard \<Rightarrow> uuid set"
  where "shard_chosen_uuids (Read_shard_generation snapshot index shard previous) = {}"
  | "shard_chosen_uuids (Write_shard_generation_blob snapshot index shard history) = {}"
  | "shard_chosen_uuids (Write_data_blobs snapshot index shard new files outstanding) =
    insert new outstanding"
  | "shard_chosen_uuids (Report_shard_generation snapshot index shard new) = {new}"

text \<open>
  The blobs a shard snapshot record names directly: the shard-level @{text "snap-"} blob it will
  write, the new shard generation blob once the record has chosen it, and the data blobs it has
  still to upload. Every one is built from the record's own index and shard, so it lies in that
  shard's container.
\<close>

primrec shard_record_blobs :: "snapshot_shard \<Rightarrow> blob_name set"
  where "shard_record_blobs (Read_shard_generation snapshot index shard previous) =
    {Shard_snapshot_blob index shard snapshot}"
  | "shard_record_blobs (Write_shard_generation_blob snapshot index shard history) =
    {Shard_snapshot_blob index shard snapshot}"
  | "shard_record_blobs (Write_data_blobs snapshot index shard new files outstanding) =
    {Shard_snapshot_blob index shard snapshot, Shard_generation_blob index shard new}
    \<union> Data_blob index shard ` outstanding"
  | "shard_record_blobs (Report_shard_generation snapshot index shard new) =
    {Shard_snapshot_blob index shard snapshot, Shard_generation_blob index shard new}"

text \<open>
  The metadata blobs not yet written are among the snapshot's own metadata blobs: the root
  @{text "meta-"} and @{text "snap-"} blobs and the index @{text "meta-"} blobs, never a root
  @{text "index-<generation>"} blob.
\<close>

primrec outstanding_confined :: "finalize_snapshot \<Rightarrow> bool"
  where "outstanding_confined (Get_repository_data snapshot generations expected) = True"
  | "outstanding_confined (Write_metadata_blobs
                               snapshot
                               generations
                               expected
                               existing
                               metas
                               outstanding)
     =
      (outstanding \<subseteq> snapshot_metadata_blobs snapshot metas)"
  | "outstanding_confined (Write_index_gen snapshot protocol) = True"

text \<open>The UUIDs of the index metadata blobs the master has chosen and not yet written.\<close>

primrec finalize_chosen_uuids :: "finalize_snapshot \<Rightarrow> uuid set"
  where "finalize_chosen_uuids (Get_repository_data snapshot generations expected) = {}"
  | "finalize_chosen_uuids (Write_metadata_blobs
                                snapshot
                                generations
                                expected
                                existing
                                metas
                                outstanding)
     =
      {uuid. \<exists>blob_name \<in> outstanding. blob_uuid blob_name = Some uuid}"
  | "finalize_chosen_uuids (Write_index_gen snapshot protocol) = {}"

subsection \<open>The restore in flight\<close>

text \<open>
  A running restore reads blobs only, so its records have positions and no effect on the store.
  The master's part (@{text RestoreService.restoreSnapshot}, @{text "RestoreService.java:354-640"})
  calls @{text getSnapshotInfo}, @{text getSnapshotGlobalMetadata} and
  @{text getSnapshotIndexMetaData} of the repository, in this order. Each record carries the
  @{type repository_data} the master resolved the snapshot in and the indices requested.

  \<^item> @{text Get_snapshot_info}: about to read the root @{text "snap-<snapshot uuid>.dat"}. The
    flag says whether the restore includes the global state, which is chosen when the restore
    starts;
  \<^item> @{text Get_global_metadata}: about to read the root @{text "meta-<snapshot uuid>.dat"}. A
    restore that does not include the global state skips this position;
  \<^item> @{text Get_index_metadata}: the indices whose metadata blob has not been read yet. They are
    read in any order, which over-approximates the Java's loop.
\<close>

datatype restore_snapshot =
    Get_snapshot_info snapshot_id repository_data bool "index_id set"
  | Get_global_metadata snapshot_id repository_data "index_id set"
  | Get_index_metadata snapshot_id repository_data "index_id set" "index_id set"

text \<open>
  The data node's part of a restore, per shard (@{text BlobStoreRepository.restoreShard},
  @{text "BlobStoreRepository.java:3889-4010"}).

  \<^item> @{text Load_shard_snapshot}: about to read the shard-level @{text "snap-<snapshot uuid>.dat"}.
    The shard generation blob is not read;
  \<^item> @{text Restore_files}: the data blobs listed in that blob that have not been read yet. Virtual
    files have no blob. The reads run concurrently, so they take place in any order.
\<close>

datatype restore_shard =
    Load_shard_snapshot snapshot_id index_id shard_id
  | Restore_files snapshot_id index_id shard_id "uuid set"

subsection \<open>The cleanup in flight\<close>

text \<open>
  The cleanup that follows a finalize (@{text "BlobStoreRepository.cleanupOldMetadata"},
  @{text "BlobStoreRepository.java:2224-2288"}). The Java reports the finalize done first, then
  fixes the list of blobs to delete from the old and the new repository data, and deletes them
  with one bulk @{text deleteBlobsIgnoringIfNotExists} in a separate task on a snapshot thread.
  The record holds the blobs of that list not yet deleted. It is separate from the finalize
  record: the finalize ends at the safe generation, and the next snapshot may start while a
  cleanup is pending, as it does in the Java.
\<close>

datatype cleanup_old_metadata = Delete_old_metadata_blobs "blob_name set"

text \<open>The blobs of the list a cleanup has still to delete.\<close>

primrec cleanup_outstanding :: "cleanup_old_metadata \<Rightarrow> blob_name set"
  where "cleanup_outstanding (Delete_old_metadata_blobs outstanding) = outstanding"

text \<open>
  The cleanups after one has been added or has lost a blob. A list with nothing to delete starts
  no task in the Java (@{text "BlobStoreRepository.java:2262"}), so it leaves no record.
\<close>

definition add_cleanup :: "blob_name set \<Rightarrow> cleanup_old_metadata set \<Rightarrow> cleanup_old_metadata set"
  where "add_cleanup outstanding cleanups =
    (if outstanding = {} then cleanups else insert (Delete_old_metadata_blobs outstanding) cleanups)"

subsection \<open>The repository state\<close>

text \<open>
  The shared objects and the actors' records. The blob store and the repository metadata are the
  shared objects. @{text snapshots_in_progress} is the cluster state of the snapshots, shared by
  the master and the data nodes. @{text shard_in_flight} holds the data node's shard snapshots,
  one record per shard of the snapshot in progress, keyed by index and shard: the shard snapshots
  of one snapshot run concurrently on the data node, each one a @{text snapshotShard} call.
  @{text in_flight} is the master's finalize, of which there is at most one, since snapshots run
  one at a time. @{text cleanup_in_flight} holds the cleanups that follow finalizes, a set because
  a cleanup may still be pending when the next snapshot has finalized and started its own.

  @{text restore_snapshots_in_flight} and @{text restore_shards_in_flight} are the records of the
  restores, on the master and on the data nodes. Any number of restores may run at once. They are
  sets: two restores whose records are equal are not told apart, which loses nothing because a
  restore only reads.

  The remaining fields are ghosts. @{text finalized} holds the snapshots whose finalize completed.
  @{text delete_started} holds the snapshots for which a delete has started. Deletes are not
  modelled, so no rule adds to it and the premise "not deleted" of the restorability theorem
  is vacuous.
  @{text index_blob_written_twice} is set when a create-if-absent write of a root blob found the
  blob already present. @{text blob_overwritten} is set when a write that may overwrite found its
  target present. @{text used_uuids} contains every UUID that was ever chosen, so that a UUID
  chosen outside it is fresh. The ghost is global because the data node and the master both draw
  from the same supply of UUIDs.

  Two further ghosts record the history of the root blob. @{text written_repository_data} maps each
  generation whose root blob was ever written to the @{type repository_data} it holds, whether or
  not the blob is still in the store (the cleanup removes old ones) and whether or not the safe
  generation has reached it yet, so a written but uncommitted pending generation is in it.
  @{text finalization_generations} maps each finalized snapshot to the generation whose root blob
  first held it, the generation the safe generation moved to when its finalize completed. Neither
  is read by any rule's guard: they only record.
\<close>

record repository_state =
  blob_store :: repository_blob_store
  repository_metadata :: repository_metadata
  snapshots_in_progress :: "snapshot_id \<Rightarrow> shard_statuses option"
  shard_in_flight :: "index_id \<times> shard_id \<Rightarrow> snapshot_shard option"
  in_flight :: "finalize_snapshot option"
  cleanup_in_flight :: "cleanup_old_metadata set"
  finalized :: "snapshot_id set"
  restore_snapshots_in_flight :: "restore_snapshot set"
  restore_shards_in_flight :: "restore_shard set"
  delete_started :: "snapshot_id set"
  index_blob_written_twice :: bool
  blob_overwritten :: bool
  used_uuids :: "uuid set"
  written_repository_data :: "generation \<Rightarrow> repository_data option"
  finalization_generations :: "snapshot_id \<Rightarrow> generation option"

text \<open>
  The history of the root blob, in the words of the headline theorem. A generation is written once
  its root blob has been written, even if the safe generation has not reached it, or the cleanup has
  deleted the blob since. @{text snapshots_in} are the snapshots in the data written at a generation
  (none if nothing was written there). @{text finalization_generation} is the generation of the
  root blob that first held a finalized snapshot, and is meaningful only for a finalized snapshot.
\<close>

definition written_generations :: "repository_state \<Rightarrow> generation set"
  where "written_generations state = dom (written_repository_data state)"

definition snapshots_in :: "repository_state \<Rightarrow> generation \<Rightarrow> snapshot_id set"
  where "snapshots_in state root_generation =
    (case written_repository_data state root_generation of
       Some repository_data \<Rightarrow> snapshots repository_data
     | None \<Rightarrow> {})"

definition finalization_generation :: "repository_state \<Rightarrow> snapshot_id \<Rightarrow> generation"
  where "finalization_generation state snapshot = the (finalization_generations state snapshot)"

subsection \<open>Rules of @{text snapshotShard}\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a cluster-state task
  is one step, a blob-store call is one step, and local computation merges into the neighbouring
  effect. The blob writes of the data node and of the master that may replace an existing blob
  (the Java passes @{text failIfAlreadyExists} false for them) set @{const blob_overwritten} if
  they find the blob present. The failure of any blob effect is not modelled.
\<close>

text \<open>
  @{text buildBlobStoreIndexShardSnapshots} (@{text "BlobStoreRepository.java:4250-4358"}): a
  @{const read_blob} of the previous shard generation blob. It yields the data files of the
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
  checksum is sound is not modelled. The blob lists the history and the files of the snapshot, as
  the generation blob lists the files of every snapshot of the shard. Only the stored new files are
  uploaded, so only they are outstanding.
\<close>

definition write_shard_generation_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_shard_generation_blob state state' =
    (\<exists>snapshot index shard history new_generation reused new_files response repository_store'.
       shard_in_flight state (index, shard) = Some (Write_shard_generation_blob
                                                        snapshot
                                                        index
                                                        shard
                                                        history)
       \<and> reused \<subseteq> history
       \<and> new_generation \<notin> used_uuids state
       \<and> data_file_uuid ` new_files \<inter> used_uuids state = {}
       \<and> new_generation \<notin> data_file_uuid ` new_files
       \<and> (response, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob index shard new_generation)
               (Shard_generation_content (history \<union> reused \<union> new_files))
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

subsection \<open>Rules of @{text finalizeSnapshot}\<close>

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

subsection \<open>Rules of @{text writeIndexGen}\<close>

text \<open>
  Each rule of the root-blob protocol is one step with the atomicity of one effect on a shared
  object. The repository's failure outcomes are in the rules: an operation that fails is removed
  from @{const in_flight}, and its snapshot stays in progress.
\<close>

text \<open>
  End of step 3 of @{text finalizeSnapshot} and start of @{text writeIndexGen}, including its
  local check @{text "genId == expectedGen"} (@{text "BlobStoreRepository.java:2109-2133"},
  @{text "3036-3048"}). The new @{type repository_data} is computed locally from the existing data
  with the snapshot added. The existing data was read at the expected generation, so the check
  holds by construction. Every blob the new data references is present because the finalize wrote
  its own blobs first and the shards wrote theirs before reporting. The model does not check it
  when it starts: the invariant of the finalize record establishes it.
\<close>

definition start_write_index_gen :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_write_index_gen state state' =
    (\<exists>snapshot generations expected existing metas.
       in_flight state = Some (Write_metadata_blobs snapshot generations expected existing metas {})
       \<and> state' = state\<lparr>
         in_flight := Some (Write_index_gen snapshot
                              (Set_pending_generation
                                 (add_snapshot snapshot generations metas existing)
                                 expected))
       \<rparr>)"

text \<open>
  Step 1 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3051-3135"}), a master-service
  task. The new pending generation is computed from the cluster state inside the task. The Java
  reads the repository object's cached copy (@{text "line 3093"}), see JAVA-6.
\<close>

definition set_pending_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "set_pending_generation state state' =
    (\<exists>snapshot repository_data expected new metadata'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Set_pending_generation repository_data expected))
       \<and> (new, metadata') = set_pending_generation_task (repository_metadata state)
       \<and> state' = state\<lparr>
         repository_metadata := metadata',
         in_flight           := Some (Write_index_gen snapshot
                                        (Ensure_safe_generation_exists repository_data expected new))
       \<rparr>)"

text \<open>
  @{text ensureSafeGenerationExists} (@{text "BlobStoreRepository.java:3335-3369"}), on a snapshot
  thread: a @{const blob_exists} effect on @{text "index-<expected_generation>"}, skipped when the
  expected generation is @{const empty_repo_gen}. If the blob is missing the operation goes on to
  @{text mark_repo_corrupted}.
\<close>

definition ensure_safe_generation_exists :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "ensure_safe_generation_exists state state' =
    (\<exists>snapshot repository_data expected new.
       in_flight state = Some (Write_index_gen snapshot
                                 (Ensure_safe_generation_exists repository_data expected new))
       \<and> (if expected = empty_repo_gen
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
                 \<rparr>))"

text \<open>
  @{text markRepoCorrupted} (@{text "BlobStoreRepository.java:2900-2950"}), a master-service task.
  The operation then fails whether or not the task took effect. This is the corruption detector:
  the safety theorems show that it never fires.
\<close>

definition mark_repo_corrupted :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "mark_repo_corrupted state state' =
    (\<exists>snapshot expected succeeded metadata'.
       in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))
       \<and> (succeeded, metadata') = mark_repo_corrupted_task expected (repository_metadata state)
       \<and> state' = state\<lparr>repository_metadata := metadata', in_flight := None\<rparr>)"

text \<open>
  The write of @{text "index-<new_generation>"} (@{text "BlobStoreRepository.java:3196-3202"}) is
  create-if-absent. If the blob is already there the write reports @{const Already_exists}, the
  operation fails, and the ghost flag records the attempt.
\<close>

definition write_index_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_index_blob state state' =
    (\<exists>snapshot repository_data expected new response repository_store'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Write_index_blob repository_data expected new))
       \<and> (response, repository_store') \<in> write_blob
                                             True
                                             (Index_generation_blob new)
                                             (Repository_data_blob repository_data)
                                             (blob_store state)
       \<and> state' = state\<lparr>
         blob_store               := repository_store',
         in_flight                := (case response of
                                        Write_succeeded \<Rightarrow>
                                          Some (Write_index_gen snapshot
                                                  (Write_index_latest repository_data expected new))
                                      | Already_exists \<Rightarrow> None),
         index_blob_written_twice := (index_blob_written_twice state
                                      \<or> response = Already_exists),
         written_repository_data  := (case response of
                                        Write_succeeded \<Rightarrow>
                                          (written_repository_data state)(new \<mapsto> repository_data)
                                      | Already_exists \<Rightarrow> written_repository_data state)
       \<rparr>)"

text \<open>
  @{text maybeWriteIndexLatest} (@{text "BlobStoreRepository.java:3301-3322"}): a best-effort
  overwrite of @{text "index.latest"}. The Java catches and ignores every failure, so the response
  does not matter. The Java writes it only if @{text SUPPORT_URL_REPO} is set (the default), and
  the model always writes it.
\<close>

definition write_index_latest :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_index_latest state state' =
    (\<exists>snapshot repository_data expected new response repository_store'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Write_index_latest repository_data expected new))
       \<and> (response, repository_store') \<in> write_blob
                                             False
                                             Index_latest_blob
                                             (Index_latest_generation new)
                                             (blob_store state)
       \<and> state' = state\<lparr>
         blob_store := repository_store',
         in_flight  := Some (Write_index_gen snapshot (Set_safe_generation
                                                           repository_data
                                                           expected
                                                           new))
       \<rparr>)"

text \<open>
  Step 3 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3221-3263"}), a master-service
  task, atomic. It requires @{text "generation == expected_generation"} and
  @{text "pending_generation == new_generation"}. A master that lost its mastership (a zombie)
  finds that a newer writer has moved the cluster state, so one of the two equalities fails, the
  task changes nothing, and the operation fails even though its blob was written.

  The same Java task applies the caller's state filter, and re-bases the
  @{text repositoryStateId} of other operations on the repository
  (@{text "updateRepositoryGenerationsIfNecessary"}, @{text "lines 3246-3251"}). In the successful
  case the state filter of a finalize completes the snapshot in @{const snapshots_in_progress},
  and the snapshot is finalized because the reply to the caller follows the task's
  @{text clusterStateProcessed}. Re-basing the other operations is not modelled: there is at most
  one operation. Its place is here, in the successful case.

  The same step creates the cleanup record (@{text cleanupOldMetadata},
  @{text "BlobStoreRepository.java:2224-2288"}). The Java reports the finalize done and then, in
  local computation that nothing can interfere with, fixes the list of blobs to delete from the
  existing data and the new data, so the computation merges into this step (DESIGN.md section 3.1).
  The existing data is a local variable of the Java's @{text finalizeSnapshot}. The model reads the
  root blob at the expected generation, which holds the same value because root blobs are written
  once and the expected generation is the safe generation, which the cleanup never removes.
\<close>

definition existing_repository_data :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> repository_data"
  where "existing_repository_data repository_store root_generation =
    (case repository_data_at repository_store root_generation of
       Some repository_data \<Rightarrow> repository_data
     | None \<Rightarrow> empty_repository_data)"

definition set_safe_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "set_safe_generation state state' =
    (\<exists>snapshot repository_data expected new succeeded metadata'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Set_safe_generation repository_data expected new))
       \<and> (succeeded, metadata') = set_safe_generation_task expected new (repository_metadata state)
       \<and> state' = state\<lparr>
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

subsection \<open>Rules of the restore reads\<close>

text \<open>
  Every read is one atomic step (assumption A9) and changes nothing in the store, the cluster state
  or any other operation's record. A read of a blob that is absent has no step, because the model
  has no blob store faults, and the cleanup deletes only blobs a restore never reads. In the Java such a read fails the restore
  (@{text NoSuchFileException} becomes @{text SnapshotMissingException}); the model does not
  represent that failure. A record moves to its next position by replacing itself in the set of records.
\<close>

text \<open>
  @{text getSnapshotInfo} (@{text "BlobStoreRepository.java:2328"}): a @{const read_blob} of the root
  @{text "snap-<snapshot uuid>.dat"}. The next position reads the global state if the restore
  includes it, and otherwise goes straight to the index metadata of the requested indices.
\<close>

definition read_snapshot_info :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_snapshot_info state state' =
    (\<exists>snapshot repository_data include_global_state indices content repository_store'.
       Get_snapshot_info snapshot repository_data include_global_state indices
         \<in> restore_snapshots_in_flight state
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Snapshot_info_blob snapshot) (blob_store state)
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight := insert
                                          (if include_global_state
                                           then Get_global_metadata snapshot repository_data indices
                                           else Get_index_metadata
                                                    snapshot
                                                    repository_data
                                                    indices
                                                    indices)
                                          (restore_snapshots_in_flight state
                                           - {Get_snapshot_info
                                                  snapshot
                                                  repository_data
                                                  include_global_state
                                                  indices})
       \<rparr>)"

text \<open>
  @{text getSnapshotGlobalMetadata} (@{text "BlobStoreRepository.java:2352-2370"}): a
  @{const read_blob} of the root @{text "meta-<snapshot uuid>.dat"}.
\<close>

definition read_global_metadata :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_global_metadata state state' =
    (\<exists>snapshot repository_data indices content repository_store'.
       Get_global_metadata snapshot repository_data indices \<in> restore_snapshots_in_flight state
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Global_metadata_blob snapshot) (blob_store state)
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight := insert
                                          (Get_index_metadata
                                               snapshot
                                               repository_data
                                               indices
                                               indices)
                                          (restore_snapshots_in_flight state
                                           - {Get_global_metadata snapshot repository_data indices})
       \<rparr>)"

text \<open>
  @{text getSnapshotIndexMetaData} (@{text "BlobStoreRepository.java:2373-2384"}): a
  @{const read_blob} of @{text "indices/<index id>/meta-<blob id>.dat"}, where the blob is the one
  @{const index_meta_data_generations} maps the snapshot and index to. The Java's fallback to the
  snapshot's UUID for the legacy layout is not modelled.
\<close>

definition read_index_metadata :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_index_metadata state state' =
    (\<exists>snapshot repository_data indices outstanding index uuid content repository_store'.
       Get_index_metadata snapshot repository_data indices outstanding
         \<in> restore_snapshots_in_flight state
       \<and> index \<in> outstanding
       \<and> index_meta_data_generations repository_data snapshot index = Some uuid
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Index_metadata_blob index uuid) (blob_store state)
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight := insert
                                          (Get_index_metadata
                                               snapshot
                                               repository_data
                                               indices
                                               (outstanding - {index}))
                                          (restore_snapshots_in_flight state
                                           - {Get_index_metadata
                                                  snapshot
                                                  repository_data
                                                  indices
                                                  outstanding})
       \<rparr>)"

text \<open>
  @{text loadShardSnapshot} (@{text "BlobStoreRepository.java:3925, 4207-4218"}): a
  @{const read_blob} of the shard-level @{text "snap-<snapshot uuid>.dat"}. It lists the data files
  of the shard snapshot, and the stored ones are the blobs @{text restoreFiles} then reads. The
  diff against the target shard (@{text FileRestoreContext}) is local, and the model reads every
  stored file, which is the most a restore can read.
\<close>

definition read_shard_snapshot :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_shard_snapshot state state' =
    (\<exists>snapshot index shard files repository_store'.
       Load_shard_snapshot snapshot index shard \<in> restore_shards_in_flight state
       \<and> (Blob_content (Shard_snapshot_content files), repository_store') \<in>
           read_blob (Shard_snapshot_blob index shard snapshot) (blob_store state)
       \<and> state' = state\<lparr>
         restore_shards_in_flight := insert
                                       (Restore_files
                                            snapshot
                                            index
                                            shard
                                            {uuid. Stored_file uuid \<in> files})
                                       (restore_shards_in_flight state - {Load_shard_snapshot
                                                                              snapshot
                                                                              index
                                                                              shard})
       \<rparr>)"

text \<open>
  @{text restoreFiles} (@{text "BlobStoreRepository.java:3987"}): a @{const read_blob} of one data
  blob @{text "__<uuid>"}. The reads of a shard run concurrently in any order, so each step reads
  one outstanding blob. A record with none outstanding has finished its reads.
\<close>

definition read_data_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_data_blob state state' =
    (\<exists>snapshot index shard outstanding uuid content repository_store'.
       Restore_files snapshot index shard outstanding \<in> restore_shards_in_flight state
       \<and> uuid \<in> outstanding
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Data_blob index shard uuid) (blob_store state)
       \<and> state' = state\<lparr>
         restore_shards_in_flight := insert
                                       (Restore_files snapshot index shard (outstanding - {uuid}))
                                       (restore_shards_in_flight state - {Restore_files
                                                                              snapshot
                                                                              index
                                                                              shard
                                                                              outstanding})
       \<rparr>)"

end
