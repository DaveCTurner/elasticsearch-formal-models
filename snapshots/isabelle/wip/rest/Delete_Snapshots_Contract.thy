theory Delete_Snapshots_Contract
  imports Snapshots_Base.Contract_Events Snapshots_Base.Boundary_Events Snapshots_Base.Repository_Data_Cleanup Snapshots_Base.Repository_Data_References Snapshots_Base.Repository_Data_Remove Snapshots_Base.Repository_Data_Remove_History Snapshots_Base.Repository_Ghosts
begin

section \<open>The snapshot delete as a component: state, rules, rely and guarantee\<close>

text \<open>
  The delete (DC, @{text "doc/contracts/delete-and-cleanup.md"}) is a component with its own state
  types and its own rules. It imports only data-level theories: the blob container, the repository
  data, the removal of snapshots from it, the shared ghosts and the boundary events. It models
  @{text "BlobStoreRepository.deleteSnapshots"} (one delete at a time, SIP-G3 and SIP-G5) up to and
  including the report @{const Delete_done}. The root protocol is a black box to it: the delete sends
  @{const Write_index_gen} and receives @{const Published}. The removals that follow the report are
  not the delete's: it fixes the list of blobs and index containers to remove at the moment its new
  root is committed, and emits it.

  The local state is the delete in flight. The shared state is the footprint of the rules:

  \<^item> the blob store: the rules list the root container, the index containers and each rewritten
    shard container, read the root blob @{text "index-<expected generation>"} and the old shard
    generation blobs, and write the new shard generation blobs. The clauses read the references of the
    data;
  \<^item> the two ghosts of the proofs (@{text repository_ghosts}): the UUIDs chosen so far, the supply
    of fresh names (A3), and whether a write replaced a blob (A9).

  Not in the footprint: the repository metadata register (the root protocol owns it) and the cluster
  state (the master removes the delete entry in a task of its own, from the response).

  Abstractions. The legacy numeric naming of shard blobs, the read of the affected index metadata
  blobs for the shard count, temporary blobs, the Java's rewrite of shards that no removed snapshot
  covers (it writes an identical blob) and every failure outcome are not modelled: a list, read or
  write that fails has no step, so @{const Delete_failed} is never produced. The shard rewrite_map of
  one delete run concurrently in the Java and each takes one step per effect here, in any order.
\<close>

subsection \<open>The state\<close>

text \<open>
  The progress of the rewrite of one shard (@{text "ShardSnapshotsDeletion.doRun"},
  @{text "BlobStoreRepository.java:1474-1503"}), one position per effect on a shared object:

  \<^item> @{text Shard_to_list}: the shard container is not listed yet;
  \<^item> @{text Shard_listed}: the blobs listed in the shard container, before the new blob is written
    (@{text originalShardBlobs});
  \<^item> @{text Shard_read}: the listing and the entries of the old shard generation blob, which keep at
    least one snapshot. The blob is about to be written;
  \<^item> @{text Shard_rewritten}: the shard is done. It holds what the delete did to the shard
    generation, the entries it kept and the blobs of the shard that the removal list takes
    (@{text "BlobsToDelete.addShardDeleteResult"}).
\<close>

datatype shard_progress =
    Shard_to_list
  | Shard_listed "blob_name set"
  | Shard_read "blob_name set" shard_snapshot_files
  | Shard_rewritten shard_update shard_snapshot_files "blob_name set"

type_synonym shard_rewrites = "index_id \<times> shard_id \<Rightarrow> shard_progress option"

text \<open>
  What a delete has fixed by the time it rewrite_map shards: the snapshots to delete, the generation it
  expects to be the safe one, the blobs listed in the repository root, the data it read and the index
  containers that exist (@{text SnapshotsDeletion}, @{text "BlobStoreRepository.java:1092-1181"}).
\<close>

record delete_run =
  run_targets :: "snapshot_id set"
  run_expected :: generation
  run_root_blobs :: "blob_name set"
  run_old :: repository_data
  run_containers :: "index_id set"

text \<open>
  The positions of one @{text deleteSnapshots} call, one per effect on a shared object, carrying the
  local variables live there (@{text "BlobStoreRepository.java:1050-1243"}).

  \<^item> @{text List_root_blobs}: the snapshots and the expected generation, about to list the root
    container;
  \<^item> @{text Read_old_data}: holds the root listing, about to read the data;
  \<^item> @{text List_index_containers}: holds the data, about to list the index containers;
  \<^item> @{text Rewrite_shards}: the shards the delete rewrite_map, each with its progress. When every shard
    is rewritten the new data is built and the request is sent;
  \<^item> @{text Await_publication}: the request is sent. Holds the new data;
  \<^item> @{text Report_deleted}: the new root is committed. Holds the generation it was published as and
    the removal list, which is fixed here and never recomputed;
  \<^item> @{text Emit_removal_list}: the delete has been reported done, the list is about to go out.
\<close>

datatype delete_position =
    List_root_blobs "snapshot_id set" generation
  | Read_old_data "snapshot_id set" generation "blob_name set"
  | List_index_containers "snapshot_id set" generation "blob_name set" repository_data
  | Rewrite_shards delete_run shard_rewrites
  | Await_publication delete_run shard_rewrites repository_data
  | Report_deleted delete_run shard_rewrites repository_data generation "blob_name set \<times> index_id set"
  | Emit_removal_list delete_run shard_rewrites repository_data generation "blob_name set \<times> index_id set"

text \<open>The local state: the delete in flight, at most one (SIP-G3, SIP-G5).\<close>

type_synonym delete_local = "delete_position option"

record delete_shared = repository_ghosts +
  delete_store :: repository_blob_store

text \<open>
  The events at the interface: the request that starts a delete, the request sent to the root
  protocol, the result that comes back, the report to the master and the removal list. The two root
  events are the delete's side of the root protocol's @{text Root_requested} and @{text Root_answered}.
\<close>

datatype delete_event =
    Delete_requested delete_request
  | Delete_write_sent root_write_request
  | Delete_published root_write_result "index_id set"
  | Delete_reported delete_response
  | Removal_emitted delete_cleanup_request

subsection \<open>Data-level definitions\<close>

text \<open>The blobs directly under the repository root: the root generations and the snapshot metadata blobs.\<close>

primrec root_container_blob :: "blob_name \<Rightarrow> bool"
  where "root_container_blob (Index_generation_blob generation) = True"
  | "root_container_blob (Snapshot_info_blob snapshot) = True"
  | "root_container_blob (Global_metadata_blob snapshot) = True"
  | "root_container_blob (Index_metadata_blob index uuid) = False"
  | "root_container_blob (Shard_generation_blob index shard uuid) = False"
  | "root_container_blob (Shard_snapshot_blob index shard snapshot) = False"
  | "root_container_blob (Data_blob index shard uuid) = False"

text \<open>
  The data the delete reads is sound for it: its snapshot names are unique (the Java refuses a name
  in use, @{text SnapshotNameAlreadyInUseException}) and the history of each shard is sound
  (@{const history_sound}: the system-level sound shard generation clause, SH-G6 with FN-G1). Both
  are facts about the data of the safe generation that the delete is given, not something it proves.
\<close>

definition delete_data_sound :: "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> bool"
  where "delete_data_sound repository_store old =
    (inj_on snapshot_name_of (snapshots old) \<and> history_sound repository_store old)"

text \<open>
  The shards of a delete that have no progress yet. Every shard to rewrite is to be listed.
\<close>

definition initial_rewrites :: "repository_data \<Rightarrow> snapshot_id set \<Rightarrow> shard_rewrites"
  where "initial_rewrites old targets =
    (\<lambda>key. if key \<in> shards_to_rewrite old targets then Some Shard_to_list else None)"

text \<open>What the delete did to a shard's generation, once the shard is rewritten.\<close>

definition rewrite_updates :: "shard_rewrites \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_update option"
  where "rewrite_updates rewrite_map key =
    (case rewrite_map key of
       Some (Shard_rewritten update retained blobs) \<Rightarrow> Some update
     | _ \<Rightarrow> None)"

text \<open>The blobs of all the rewritten shards that the removal list takes.\<close>

definition rewrite_removal_blobs :: "shard_rewrites \<Rightarrow> blob_name set"
  where "rewrite_removal_blobs rewrite_map =
    (\<Union>key. case rewrite_map key of
              Some (Shard_rewritten update retained blobs) \<Rightarrow> blobs
            | _ \<Rightarrow> {})"

text \<open>Every shard that has progress is rewritten.\<close>

definition shards_rewritten :: "shard_rewrites \<Rightarrow> bool"
  where "shards_rewritten rewrite_map =
    (\<forall>key progress. rewrite_map key = Some progress
       \<longrightarrow> (\<exists>update retained blobs. progress = Shard_rewritten update retained blobs))"

text \<open>
  The list of blobs and index containers to remove, as fixed when the new root is committed
  (@{text "BlobStoreRepository.java:1595-1672"}): the stale root blobs, the index metadata blobs
  that only removed snapshots used, the blobs of the rewritten shards, and the index containers
  that the new data has no snapshot for. It is a function of the old and new data, the root
  generation the new data was published as, and what the delete listed. The Java computes it
  after reporting done, in local computation that nothing can interfere with.
\<close>

definition delete_removals ::
  "delete_run \<Rightarrow> shard_rewrites \<Rightarrow> repository_data \<Rightarrow> generation \<Rightarrow> index_id set
    \<Rightarrow> blob_name set \<times> index_id set"
  where "delete_removals run rewrite_map new_data published preserved =
    (stale_root_blobs new_data published (run_root_blobs run)
       \<union> unreferenced_index_metadata (run_old run) (run_targets run)
       \<union> rewrite_removal_blobs rewrite_map,
     removed_containers new_data (run_containers run) - preserved)"

text \<open>
  The shard generations the response carries: for each shard the generation of the new data,
  @{const New_shard_generation} for a shard that has none (as SIP keeps them).
\<close>

definition delete_done_shard_generations ::
  "repository_data \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_generation"
  where "delete_done_shard_generations new_data key =
    (case shard_generations new_data (fst key) (snd key) of
       Some generation \<Rightarrow> generation
     | None \<Rightarrow> New_shard_generation)"

subsection \<open>The rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a list, a read or a
  write on the blob container is one step, and local computation merges into the neighbouring
  effect.
\<close>

text \<open>
  Start of @{text deleteSnapshots} (@{text "BlobStoreRepository.java:1012-1025"}), the event
  @{const Delete_start}. The guard is the precondition of the event:

  \<^item> the snapshots are not empty and are all in the data of the expected generation (the master
    resolved them from the repository data, SDSB, and @{text removeSnapshots} refuses a snapshot
    that is not there);
  \<^item> the expected generation is intact (it is the safe generation, RP-G5, which SIP-G5 re-bases the
    delete on);
  \<^item> that data is sound for the delete (see @{const delete_data_sound}).
\<close>

definition delete_start ::
  "snapshot_id set \<Rightarrow> generation \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared
    \<Rightarrow> bool"
  where "delete_start targets expected local shared local' shared' =
    (local = None
     \<and> targets \<noteq> {}
     \<and> intact (delete_store shared) expected
     \<and> (\<forall>old. repository_data_at (delete_store shared) expected = Some old
           \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old)
     \<and> local' = Some (List_root_blobs targets expected)
     \<and> shared' = shared)"

text \<open>
  Step 1a of @{text createSnapshotsDeletion} (@{text "BlobStoreRepository.java:1060"}): list the
  repository root. The model keeps the names of the blobs present.
\<close>

definition delete_list_root_blobs ::
  "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_list_root_blobs local shared local' shared' =
    (\<exists>targets expected root_blobs repository_store'.
       local = Some (List_root_blobs targets expected)
       \<and> (root_blobs, repository_store') \<in>
           list_blobs_by_prefix
               (\<lambda>blob_name unit. root_container_blob blob_name)
               ()
               (delete_store shared)
       \<and> local' = Some (Read_old_data targets expected root_blobs)
       \<and> shared' = shared\<lparr>delete_store := repository_store'\<rparr>)"

text \<open>
  Step 1b (@{text "BlobStoreRepository.java:971-1004"}, @{text safeRepositoryData}): read the data.
  The Java returns the cached copy or reads @{text "index-<expected>"}; the model reads the root
  blob, or takes the empty data for the empty generation, which has no blob. It is a deliberate
  over-approximation, as in the finalizer. The check that the master's belief of the safe generation
  is the expected one is the guard of the event.
\<close>

definition delete_read_old_data ::
  "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_read_old_data local shared local' shared' =
    (\<exists>targets expected root_blobs old repository_store'.
       local = Some (Read_old_data targets expected root_blobs)
       \<and> (if expected = empty_repo_gen
          then old = empty_repository_data \<and> repository_store' = delete_store shared
          else (Blob_content (Repository_data_blob old), repository_store') \<in>
                 read_blob (Index_generation_blob expected) (delete_store shared))
       \<and> local' = Some (List_index_containers targets expected root_blobs old)
       \<and> shared' = shared\<lparr>delete_store := repository_store'\<rparr>)"

text \<open>
  Step 1c (@{text "BlobStoreRepository.java:1070"}): list the index containers
  (@{text "blobContainer(indicesPath()).children"}). The model lists the blobs under @{text "indices/"}
  and keeps the indices they are in. The shards to rewrite are then known (local computation, merged
  into this step) and each has to be listed.
\<close>

definition delete_list_index_containers ::
  "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_list_index_containers local shared local' shared' =
    (\<exists>targets expected root_blobs old names repository_store'.
       local = Some (List_index_containers targets expected root_blobs old)
       \<and> (names, repository_store') \<in>
           list_blobs_by_prefix
               (\<lambda>blob_name unit. blob_index blob_name \<noteq> None)
               ()
               (delete_store shared)
       \<and> local' = Some (Rewrite_shards
                            \<lparr>
                              run_targets    = targets,
                              run_expected   = expected,
                              run_root_blobs = root_blobs,
                              run_old        = old,
                              run_containers = {index. \<exists>blob_name \<in> names. blob_index blob_name = Some index}
                            \<rparr>
                            (initial_rewrites old targets))
       \<and> shared' = shared\<lparr>delete_store := repository_store'\<rparr>)"

text \<open>
  Step 3a of @{text ShardSnapshotsDeletion.doRun} (@{text "BlobStoreRepository.java:1476"}): list the
  shard container. The listing is taken before the new blob is written.
\<close>

definition delete_list_shard ::
  "index_id \<times> shard_id \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_list_shard key local shared local' shared' =
    (\<exists>run rewrite_map names repository_store'.
       local = Some (Rewrite_shards run rewrite_map)
       \<and> rewrite_map key = Some Shard_to_list
       \<and> (names, repository_store') \<in>
           list_blobs_by_prefix
               (\<lambda>blob_name key'. blob_shard blob_name = Some key')
               key
               (delete_store shared)
       \<and> local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> Shard_listed names)))
       \<and> shared' = shared\<lparr>delete_store := repository_store'\<rparr>)"

text \<open>
  Steps 3b and 3c (@{text "BlobStoreRepository.java:1479-1503"}, @{text buildBlobStoreIndexShardSnapshots},
  @{text withRetainedSnapshots}): read the old shard generation blob, or take no entries for the
  generation @{const New_shard_generation}, and keep the entries of the snapshots of the index that
  stay. If none is left, the shard is done with no new blob: its generation is deleted and all the
  blobs listed go (@{text "BlobStoreRepository.java:1507-1509"}). That is local computation and
  merges into the read. The Java's recovery path for a missing blob (@{text "lines 4267-4350"}) and a
  failed read (the shard is skipped, @{text "lines 1570-1578"}) are not modelled.
\<close>

definition delete_read_shard_generation ::
  "index_id \<times> shard_id \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_read_shard_generation key local shared local' shared' =
    (\<exists>run rewrite_map names entries repository_store'.
       local = Some (Rewrite_shards run rewrite_map)
       \<and> rewrite_map key = Some (Shard_listed names)
       \<and> (case shard_generations (run_old run) (fst key) (snd key) of
            Some New_shard_generation \<Rightarrow> entries_empty entries
            \<and> repository_store' = delete_store shared
          | Some (Shard_generation uuid) \<Rightarrow>
              (Blob_content (Shard_generation_content entries), repository_store') \<in>
                read_blob (Shard_generation_blob (fst key) (snd key) uuid) (delete_store shared)
          | None \<Rightarrow> False)
       \<and> local' = Some (Rewrite_shards
                            run
                            (rewrite_map(key \<mapsto>
                               (let retained = retain_entries
                                                 (surviving_names
                                                      (run_old run)
                                                      (run_targets run)
                                                      (fst key))
                                                 entries
                                in if entries_empty retained
                                   then Shard_rewritten Deleted_shard_generation retained names
                                   else Shard_read names entries))))
       \<and> shared' = shared\<lparr>delete_store := repository_store'\<rparr>)"

text \<open>
  Step 3d (@{text "BlobStoreRepository.java:1510-1535"}): write the new shard generation blob under
  a fresh UUID, holding the entries that stay. It is a format write with @{text failIfAlreadyExists}
  false. The blobs the removal list takes for the shard are fixed here from the listing, the entries
  and the surviving snapshots (@{text unusedBlobs}, local computation merged into the write). The
  fresh UUID goes into the used set in the same step.
\<close>

definition delete_write_shard_generation ::
  "index_id \<times> shard_id \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_write_shard_generation key local shared local' shared' =
    (\<exists>run rewrite_map names entries new_uuid repository_store'.
       local = Some (Rewrite_shards run rewrite_map)
       \<and> rewrite_map key = Some (Shard_read names entries)
       \<and> new_uuid \<notin> chosen_uuids shared
       \<and> (Write_succeeded, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob (fst key) (snd key) new_uuid)
               (Shard_generation_content
                  (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
               (delete_store shared)
       \<and> local' = Some (Rewrite_shards
                            run
                            (rewrite_map(key \<mapsto>
                               Shard_rewritten
                                   (Updated_shard_generation new_uuid)
                                   (retain_entries
                                      (surviving_names (run_old run) (run_targets run) (fst key))
                                      entries)
                                   (shard_removal_blobs
                                        (index_snapshots (run_old run) (fst key) - run_targets run)
                                        (retain_entries
                                           (surviving_names
                                                (run_old run)
                                                (run_targets run)
                                                (fst key))
                                           entries)
                                        names))))
       \<and> shared' = shared\<lparr>
         delete_store   := repository_store',
         chosen_uuids   := insert new_uuid (chosen_uuids shared),
         overwrote_blob := (overwrote_blob shared
                            \<or> delete_store shared (Shard_generation_blob
                                                       (fst key)
                                                       (snd key)
                                                       new_uuid) \<noteq> None)
       \<rparr>)"

text \<open>
  Step 4 (@{text "BlobStoreRepository.java:1214-1223"}, @{text "1588-1591"}): when every shard is
  rewritten, compute the new data with @{text removeSnapshots} (local, merged into the effect that
  follows) and call @{text writeIndexGen} with the expected generation. The step is the event
  @{const Write_index_gen}. It changes no shared object.
\<close>

definition delete_send_write_index_gen ::
  "repository_data \<Rightarrow> generation \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared
    \<Rightarrow> bool"
  where "delete_send_write_index_gen new_data expected local shared local' shared' =
    (\<exists>run rewrite_map.
       local = Some (Rewrite_shards run rewrite_map)
       \<and> shards_rewritten rewrite_map
       \<and> expected = run_expected run
       \<and> new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)
       \<and> local' = Some (Await_publication run rewrite_map new_data)
       \<and> shared' = shared)"

text \<open>
  The result of the root protocol (@{text "BlobStoreRepository.java:1230"}): the event
  @{const Published}. What the delete needs of the root protocol (DC-R2) is the guard: the generation
  is above the expected one and above the empty generation, and its root blob holds the data that was
  sent. The removal list is fixed here, from the old and new data and the generation
  (@{text "cleanupUnlinkedRootAndIndicesBlobs"}, @{text "cleanupUnlinkedShardLevelBlobs"}), and
  carried unchanged.

  A11 (JAVA-10, delete-side fix): the commit is a cluster-state task, which re-checks the cluster
  state. The event carries the index ids that @{text SnapshotsInProgress} mentions at that moment
  (the @{text preserved} set), and the containers to drop exclude them: such an index keeps its
  objects (they leak, accepted). The delete does not read the master's state: the set arrives as
  a parameter of the event, which the system fixes to the indices of the entries.
\<close>

definition delete_receive_published ::
  "generation \<Rightarrow> index_id set \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_receive_published new_generation preserved local shared local' shared' =
    (\<exists>run rewrite_map new_data.
       local = Some (Await_publication run rewrite_map new_data)
       \<and> run_expected run < new_generation
       \<and> empty_repo_gen < new_generation
       \<and> delete_store shared (Index_generation_blob new_generation)
           = Some (Repository_data_blob new_data)
       \<and> local' = Some (Report_deleted
                            run
                            rewrite_map
                            new_data
                            new_generation
                            (delete_removals run rewrite_map new_data new_generation preserved))
       \<and> shared' = shared)"

text \<open>
  The report to the master (@{text "l.onResponse"}, @{text "BlobStoreRepository.java:1232"}): the event
  @{const Delete_done}, with the new generation and the shard generations of the new data, before the
  removals run.
\<close>

definition delete_report_done ::
  "generation \<Rightarrow> (index_id \<times> shard_id \<Rightarrow> shard_generation) \<Rightarrow> delete_local \<Rightarrow> delete_shared
    \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_report_done new_generation shard_gens local shared local' shared' =
    (\<exists>run rewrite_map new_data removals.
       local = Some (Report_deleted run rewrite_map new_data new_generation removals)
       \<and> shard_gens = delete_done_shard_generations new_data
       \<and> local' = Some (Emit_removal_list run rewrite_map new_data new_generation removals)
       \<and> shared' = shared)"

text \<open>
  The hand-over of the list to the tails (@{text "BlobStoreRepository.java:1234-1238"}): the event
  @{const Delete_cleanup_list}. The removals are not the delete's. The delete ends.
\<close>

definition delete_emit_removal_list ::
  "blob_name set \<Rightarrow> index_id set \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared
    \<Rightarrow> bool"
  where "delete_emit_removal_list blobs containers local shared local' shared' =
    (\<exists>run rewrite_map new_data new_generation.
       local = Some (Emit_removal_list run rewrite_map new_data new_generation (blobs, containers))
       \<and> local' = None
       \<and> shared' = shared)"

subsection \<open>The labelled step and the initial states\<close>

definition delete_step ::
  "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_event option \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_step local shared event local' shared' =
    ((event = None
      \<and> (delete_list_root_blobs local shared local' shared'
         \<or> delete_read_old_data local shared local' shared'
         \<or> delete_list_index_containers local shared local' shared'
         \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                  \<or> delete_read_shard_generation key local shared local' shared'
                  \<or> delete_write_shard_generation key local shared local' shared')))
     \<or> (\<exists>targets expected.
          event = Some (Delete_requested (Delete_start targets expected))
          \<and> delete_start targets expected local shared local' shared')
     \<or> (\<exists>new_data expected.
          event = Some (Delete_write_sent (Write_index_gen new_data expected))
          \<and> delete_send_write_index_gen new_data expected local shared local' shared')
     \<or> (\<exists>new_generation preserved.
          event = Some (Delete_published (Published new_generation) preserved)
          \<and> delete_receive_published new_generation preserved local shared local' shared')
     \<or> (\<exists>new_generation shard_gens.
          event = Some (Delete_reported (Delete_done new_generation shard_gens))
          \<and> delete_report_done new_generation shard_gens local shared local' shared')
     \<or> (\<exists>blobs containers.
          event = Some (Removal_emitted (Delete_cleanup_list blobs containers))
          \<and> delete_emit_removal_list blobs containers local shared local' shared'))"

definition delete_initial :: "delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_initial local shared =
    (local = None
     \<and> delete_store shared = Map.empty
     \<and> chosen_uuids shared = {}
     \<and> \<not> overwrote_blob shared)"

subsection \<open>The rely\<close>

text \<open>
  The environment is every other component. What the delete assumes of it is a relation on the
  shared state, indexed by the local state, in named conjuncts. Each cites its contract id and the
  component whose guarantee discharges it.

  What the environment may do while the delete runs is exactly what no conjunct forbids. It may
  create blobs and remove blobs the delete does not rely on, and it may run the tail of an earlier
  finalize or delete, which removes blobs of data older than the safe generation and cannot touch
  the blobs of the data the delete reads (DC-R1). The proofs do not need it to create nothing: the
  listings hold only blobs that were present when the delete took them, and the delete's own blobs
  have fresh names. DC-R1 and SIP-G3 give more than the rely says, so the guarantee holds for any
  environment that satisfies this weaker rely. DC-R3 (no restore reads the snapshots deleted) is not a
  conjunct: the delete removes no blob, and it first constrains the tails.
\<close>

primrec delete_position_expected :: "delete_position \<Rightarrow> generation option"
  where "delete_position_expected (List_root_blobs targets expected) = Some expected"
  | "delete_position_expected (Read_old_data targets expected root_blobs) = Some expected"
  | "delete_position_expected (List_index_containers targets expected root_blobs old) = Some expected"
  | "delete_position_expected (Rewrite_shards run rewrite_map) = Some (run_expected run)"
  | "delete_position_expected (Await_publication run rewrite_map new_data) = None"
  | "delete_position_expected (Report_deleted run rewrite_map new_data published removals) = None"
  | "delete_position_expected (Emit_removal_list run rewrite_map new_data published removals) = None"

text \<open>
  The expected generation, until the request is sent (DC-R1, RP-G5, RP-R4): while the delete reads
  the data and rewrite_map the shards it is the safe generation. Its root blob and every blob its data
  reaches that are present stay present, so the reads find their blobs. Discharged by RP-G5 (the
  safe generation is intact), DC-G2 (a removal skips the blobs of the safe generation, which also
  covers the tail of an earlier finalize or delete) and SIP-G3, SIP-G4, SIP-G5 (nothing else runs).
\<close>

definition rely_delete_expected_stays :: "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "rely_delete_expected_stays local shared shared' =
    (\<forall>position expected repository_data. local = Some position
       \<longrightarrow> delete_position_expected position = Some expected
       \<longrightarrow> repository_data_at (delete_store shared) expected = Some repository_data
       \<longrightarrow> (expected \<noteq> empty_repo_gen
             \<longrightarrow> delete_store shared' (Index_generation_blob expected) \<noteq> None)
         \<and> (\<forall>blob_name \<in> reachable_blobs (delete_store shared) repository_data.
              delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None))"

text \<open>
  The blobs the position has written or built a reference to, which must stay until the commit and
  until it reports. Once a shard is rewritten, its new shard generation blob. Once the data is
  built, every blob it reaches. After the commit, also the root blob that holds the new data.
\<close>

primrec delete_position_protected :: "repository_blob_store \<Rightarrow> delete_position \<Rightarrow> blob_name set"
  where "delete_position_protected repository_store (List_root_blobs targets expected) = {}"
  | "delete_position_protected repository_store (Read_old_data targets expected root_blobs) = {}"
  | "delete_position_protected repository_store
       (List_index_containers targets expected root_blobs old) = {}"
  | "delete_position_protected repository_store (Rewrite_shards run rewrite_map) =
      written_shard_generation_blobs (rewrite_updates rewrite_map)"
  | "delete_position_protected repository_store (Await_publication run rewrite_map new_data) =
      reachable_blobs repository_store new_data"
  | "delete_position_protected repository_store
       (Report_deleted run rewrite_map new_data published removals)
     = insert (Index_generation_blob published) (reachable_blobs repository_store new_data)"
  | "delete_position_protected repository_store
       (Emit_removal_list run rewrite_map new_data published removals) = {}"

text \<open>
  DC-G2's counterpart in the rely, the blobs the delete adds to the protected set: nothing removes
  the shard generation blobs it wrote, or the blobs its data reaches, from the moment it has them
  until the new root is committed and reported. Discharged by DC-G2 (the removal skips the protected
  set) and SIP-G3, SIP-G4 (no other operation runs).
\<close>

definition rely_delete_references_stay :: "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "rely_delete_references_stay local shared shared' =
    (\<forall>position. local = Some position
       \<longrightarrow> (\<forall>blob_name \<in> delete_position_protected (delete_store shared) position.
              delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None))"

text \<open>
  A9 and BC-G3: no present blob changes its content. The environment may remove a blob and create an
  absent one, never replace one. Discharged by BC-G3 and the no-overwrite guarantees of SH, FN and
  RP.
\<close>

definition rely_delete_blobs_write_once :: "delete_shared \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "rely_delete_blobs_write_once shared shared' =
    (\<forall>blob_name. delete_store shared blob_name \<noteq> None
       \<longrightarrow> delete_store shared' blob_name = delete_store shared blob_name
         \<or> delete_store shared' blob_name = None)"

text \<open>
  A3: the supply of UUIDs. The used set only grows, a blob named by a UUID exists only for a used
  UUID, and the environment replaces no blob. Discharged by A3 for the supply, and by the
  no-overwrite guarantees of the other components for the ghost.
\<close>

definition rely_delete_fresh :: "delete_shared \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "rely_delete_fresh shared shared' =
    (chosen_uuids shared \<subseteq> chosen_uuids shared'
     \<and> (overwrote_blob shared' \<longrightarrow> overwrote_blob shared)
     \<and> (\<forall>blob_name uuid. delete_store shared' blob_name \<noteq> None
          \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared'))"

definition delete_rely :: "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_rely local shared shared' =
    (rely_delete_expected_stays local shared shared'
     \<and> rely_delete_references_stay local shared shared'
     \<and> rely_delete_blobs_write_once shared shared'
     \<and> rely_delete_fresh shared shared')"

interpretation delete:
  labelled_rely_guarantee delete_initial delete_step delete_rely .

subsection \<open>The guarantee\<close>

text \<open>The store holds a blob named by a UUID only for a UUID that has been used.\<close>

definition delete_uuid_blobs_used :: "delete_shared \<Rightarrow> bool"
  where "delete_uuid_blobs_used shared =
    (\<forall>blob_name uuid. delete_store shared blob_name \<noteq> None \<longrightarrow> blob_uuid blob_name = Some uuid
       \<longrightarrow> uuid \<in> chosen_uuids shared)"

text \<open>
  The blobs listed in a shard container are blobs of that container, and the ones with a generated
  name have a used UUID, so that a UUID chosen later is none of theirs.
\<close>

definition listing_ok :: "delete_shared \<Rightarrow> index_id \<times> shard_id \<Rightarrow> blob_name set \<Rightarrow> bool"
  where "listing_ok shared key names =
    (\<forall>blob_name \<in> names. blob_shard blob_name = Some key
                         \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared))"

text \<open>
  What holds of the progress of one shard (DC-G5). Listed: the listing is of the shard's container.
  Read: also the entries are those of the old shard generation blob, and some snapshot stays in
  them. Rewritten: what the delete did to the shard is what it says (@{const rewrite_matches}): the new
  blob holds exactly the entries of the snapshots that stay, or none stay and the generation is
  deleted. The blobs it takes are those of @{const shard_removal_blobs} for the listing. The new
  blob is not in the listing and its UUID is used.
\<close>

primrec shard_progress_ok ::
  "delete_shared \<Rightarrow> delete_run \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_progress \<Rightarrow> bool"
  where "shard_progress_ok shared run key Shard_to_list = True"
  | "shard_progress_ok shared run key (Shard_listed names) = listing_ok shared key names"
  | "shard_progress_ok shared run key (Shard_read names entries) =
      (listing_ok shared key names
       \<and> old_shard_entries (delete_store shared) (run_old run) (fst key) (snd key) entries
       \<and> \<not> entries_empty (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))"
  | "shard_progress_ok shared run key (Shard_rewritten update retained blobs) =
      (\<exists>names. listing_ok shared key names
               \<and> rewrite_matches
                     (delete_store shared)
                     (run_old run)
                     (run_targets run)
                     (fst key)
                     (snd key)
                     update
                     retained
               \<and> blobs = shard_removal_blobs
                             (index_snapshots (run_old run) (fst key) - run_targets run)
                             retained
                             names
               \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                     \<longrightarrow> Shard_generation_blob (fst key) (snd key) uuid \<notin> names
                       \<and> uuid \<in> chosen_uuids shared))"

text \<open>
  The blobs a rewrite takes for the removal list are shard-level blobs, listed in a shard container:
  none is a root blob.
\<close>

definition rewrite_blobs_in_shards :: "shard_rewrites \<Rightarrow> bool"
  where "rewrite_blobs_in_shards rewrite_map =
    (\<forall>blob_name \<in> rewrite_removal_blobs rewrite_map. blob_shard blob_name \<noteq> None)"

text \<open>
  The blobs of the removal list that are named by a UUID have used UUIDs: the index metadata blobs
  that the old data named (present when it was read) and the shard blobs that were listed.
\<close>

definition delete_list_uuids_used :: "delete_shared \<Rightarrow> delete_run \<Rightarrow> shard_rewrites \<Rightarrow> bool"
  where "delete_list_uuids_used shared run rewrite_map =
    (\<forall>blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
                        \<union> rewrite_removal_blobs rewrite_map.
       \<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared)"

text \<open>
  The removal list names nothing the new data reaches (DC-G1, DC-G6): no stale root blob, no index
  metadata blob a snapshot that stays uses, no blob a remaining snapshot or the new shard generation
  blobs name, and nothing in a dropped container.
\<close>

definition removals_unreferenced ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> blob_name set \<times> index_id set \<Rightarrow> bool"
  where "removals_unreferenced repository_store new_data removals =
    (\<forall>blob_name. (blob_name \<in> fst removals
                  \<or> (\<exists>index. blob_index blob_name = Some index \<and> index \<in> snd removals))
       \<longrightarrow> blob_name \<notin> reachable_blobs repository_store new_data)"

text \<open>
  What holds at each position (DC-G4, DC-G5, write-before-reference).

  \<^item> From the start, the snapshots are not empty and are in the data of the expected generation, which
    is intact and sound for the delete.
  \<^item> Once the data is read, it is the data of the expected generation, its references are present, it
    is sound for the delete and the snapshots are in it.
  \<^item> While the shards are rewritten, every shard to rewrite has progress and no other shard has, and
    each progress is as @{const shard_progress_ok} says.
  \<^item> Once the data is built, it is @{const remove_snapshots} of the data read for exactly the
    snapshots requested, with the shard generations of the rewritten shards, and its snapshot names
    are unique. Its references are present (write-before-reference) and its history is sound, and the
    removal list that it will fix is unreferenced whatever generation it is published as.
  \<^item> After the commit, the root blob of the generation holds the data, and the removal list is the
    function of the old and new data and the generation that it was fixed as. Once it has been
    reported, only that and the generation, above the expected one, are left.
\<close>

primrec delete_position_ok :: "delete_shared \<Rightarrow> delete_position \<Rightarrow> bool"
  where "delete_position_ok shared (List_root_blobs targets expected) =
    (targets \<noteq> {}
     \<and> intact (delete_store shared) expected
     \<and> (\<forall>old. repository_data_at (delete_store shared) expected = Some old
           \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old))"
  | "delete_position_ok shared (Read_old_data targets expected root_blobs) =
    (targets \<noteq> {}
     \<and> intact (delete_store shared) expected
     \<and> (\<forall>old. repository_data_at (delete_store shared) expected = Some old
           \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old))"
  | "delete_position_ok shared (List_index_containers targets expected root_blobs old) =
    (targets \<noteq> {}
     \<and> targets \<subseteq> snapshots old
     \<and> repository_data_at (delete_store shared) expected = Some old
     \<and> references_present (delete_store shared) old
     \<and> delete_data_sound (delete_store shared) old)"
  | "delete_position_ok shared (Rewrite_shards run rewrite_map) =
    (run_targets run \<noteq> {}
     \<and> run_targets run \<subseteq> snapshots (run_old run)
     \<and> repository_data_at (delete_store shared) (run_expected run) = Some (run_old run)
     \<and> references_present (delete_store shared) (run_old run)
     \<and> delete_data_sound (delete_store shared) (run_old run)
     \<and> (\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None)
     \<and> (\<forall>key progress. rewrite_map key = Some progress
           \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
             \<and> shard_progress_ok shared run key progress))"
  | "delete_position_ok shared (Await_publication run rewrite_map new_data) =
    (run_targets run \<subseteq> snapshots (run_old run)
     \<and> inj_on snapshot_name_of (snapshots new_data)
     \<and> (\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None)
     \<and> shards_rewritten rewrite_map
     \<and> rewrite_blobs_in_shards rewrite_map
     \<and> delete_list_uuids_used shared run rewrite_map
     \<and> new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)
     \<and> references_present (delete_store shared) new_data
     \<and> history_sound (delete_store shared) new_data
     \<and> (\<forall>published preserved. removals_unreferenced
                                  (delete_store shared)
                                  new_data
                                  (delete_removals run rewrite_map new_data published preserved)))"
  | "delete_position_ok shared (Report_deleted run rewrite_map new_data published removals) =
    (empty_repo_gen < published
     \<and> run_expected run < published
     \<and> delete_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)
     \<and> run_targets run \<subseteq> snapshots (run_old run)
     \<and> inj_on snapshot_name_of (snapshots new_data)
     \<and> (\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None)
     \<and> shards_rewritten rewrite_map
     \<and> rewrite_blobs_in_shards rewrite_map
     \<and> delete_list_uuids_used shared run rewrite_map
     \<and> new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)
     \<and> references_present (delete_store shared) new_data
     \<and> history_sound (delete_store shared) new_data
     \<and> (\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved)
     \<and> removals_unreferenced (delete_store shared) new_data removals)"
  | "delete_position_ok shared (Emit_removal_list run rewrite_map new_data published removals) =
    (empty_repo_gen < published
     \<and> run_expected run < published
     \<and> run_targets run \<subseteq> snapshots (run_old run)
     \<and> (\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None)
     \<and> shards_rewritten rewrite_map
     \<and> rewrite_blobs_in_shards rewrite_map
     \<and> delete_list_uuids_used shared run rewrite_map
     \<and> new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)
     \<and> (\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved))"

definition delete_guarantee :: "delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_guarantee local shared =
    (\<not> overwrote_blob shared
     \<and> delete_uuid_blobs_used shared
     \<and> (\<forall>position. local = Some position \<longrightarrow> delete_position_ok shared position))"

end
