theory Restore_Snapshot_Contract
  imports Contract_Events Boundary_Events Repository_Data_Cleanup
begin

section \<open>Restore as a component: state, rules, footprint, rely and guarantee\<close>

text \<open>
  Restore (RS, @{text "doc/contracts/restore.md"}) is a component with its own state types and its
  own rules. It imports only data-level theories: the blob container, the repository data, the kinds
  of blob a restore reads and the boundary events. It models the reads of a restore in the order of
  the Java: the master resolves the snapshot in the
  repository data of the safe generation, reads the root @{text "snap-"} blob, the root
  @{text "meta-"} blob when the global state is restored, and the index metadata blobs of the
  requested indices; then each data node reads the shard-level @{text "snap-"} blob of each shard
  and the data blobs it names. The component writes nothing (RS-G1).

  The local state is the restores in flight, as many as there are. The shared state is the blob
  container, which the component only reads. The request that starts a restore comes from outside
  the model (it is not an event between modelled components): the rule that starts a restore
  chooses the snapshot, the indices, whether the global state is restored and the generation the
  master read, and the composition fixes that generation as the safe one (RS-R5, RP-G8). The events
  out are the in-use markers of cluster state (@{type restore_marker}), sent when the restore
  starts and when it ends.

  Abstractions. The data nodes' diff against the target shard is local and not modelled: a shard
  restore reads every stored file the shard snapshot names, which is the most it can read. Virtual
  files have no blob. The legacy layout fallback for an index metadata blob is not modelled. The
  restore chooses a snapshot by id where the Java chooses it by name. A read of an absent blob has
  no step: in the Java it fails the restore (@{text NoSuchFileException} becomes
  @{text SnapshotMissingException}), and RS-G2 is the statement that it does not happen for a
  snapshot in use. The restore has two phases, as in the Java. First the master reads, with no marker
  and no protection: the repository data, the root @{text "snap-"} and @{text "meta-"} blobs and the
  index metadata blobs (the read records, @{text restore_reads}). A read that finds a blob missing
  fails the restore there, before any shard exists. Then a cluster-state task adds
  @{text RestoreInProgress} and creates the shards in one update (@{const restore_start_shards}): that
  step moves the read record into @{const restore_runs} and sends the in-use marker, and the
  composition decides whether the task may run on the data the master read (the task's check,
  JAVA-9). Only the restores of @{const restore_runs} have a footprint. The searchable-snapshot read
  path is not modelled.
\<close>

subsection \<open>The state\<close>

text \<open>The shared state: the blob container.\<close>

record restore_shared = restore_store :: repository_blob_store

text \<open>
  Where the master is (@{text "RestoreService.restoreSnapshot"}, @{text "RestoreService.java:354-640"}):

  \<^item> @{text Read_snapshot_info}: about to read the root @{text "snap-<snapshot uuid>.dat"}
    (@{text getSnapshotInfo});
  \<^item> @{text Read_global_metadata}: about to read the root @{text "meta-<snapshot uuid>.dat"}
    (@{text getSnapshotGlobalMetadata}); a restore without the global state skips it;
  \<^item> @{text Read_index_metadata}: the indices whose metadata blob is still to be read
    (@{text getSnapshotIndexMetaData}), read in any order, which over-approximates the Java's loop;
  \<^item> @{text Restoring_shards}: the master is done and the data nodes restore the shards.
\<close>

datatype restore_master_position =
    Read_snapshot_info
  | Read_global_metadata
  | Read_index_metadata "index_id set"
  | Restoring_shards

text \<open>
  Where the data node is for one shard (@{text "BlobStoreRepository.restoreShard"},
  @{text "BlobStoreRepository.java:3889-4010"}): about to read the shard-level
  @{text "snap-<snapshot uuid>.dat"} (@{text loadShardSnapshot}), the shard generation blob is not
  read; or reading the stored data blobs it named, the ones still to read, concurrently and in any
  order (@{text restoreFiles}).
\<close>

datatype restore_shard_position =
    Load_shard_snapshot
  | Restore_files "uuid set"

text \<open>
  One restore. The snapshot, the repository data the master resolved it in, whether the global state
  is restored and the requested indices are fixed when it starts. The master's position and the
  shards' positions move. The ghost @{text restore_run_named} holds, for a shard whose shard-level
  @{text "snap-"} blob was read, the data blob UUIDs that blob named (the ones its restore must read,
  RS-G3).
\<close>

record restore_run =
  restore_run_snapshot :: snapshot_id
  restore_run_data :: repository_data
  restore_run_include_global_state :: bool
  restore_run_indices :: "index_id set"
  restore_run_master :: restore_master_position
  restore_run_shards :: "index_id \<times> shard_id \<Rightarrow> restore_shard_position option"
  restore_run_named :: "index_id \<times> shard_id \<Rightarrow> uuid set"

text \<open>
  The local state: the restores in flight, keyed by a number that only tells them apart (several
  restores of one snapshot may run at once, RS-G4). A restore is first a read record of
  @{text restore_reads}: the master is reading and no marker is set, so nothing protects the blobs
  it will read; its master position is one of the reading ones. When the marker task runs it becomes
  an entry of @{const restore_runs}, with the master at @{const Restoring_shards}.
\<close>

record restore_local =
  restore_runs :: "nat \<Rightarrow> restore_run option"
  restore_reads :: "nat \<Rightarrow> restore_run option"

text \<open>The events at the interface: the in-use marker, sent to snapshots in progress (SIP-G7).\<close>

datatype restore_event = Restore_marker_sent restore_marker

subsection \<open>The footprint: what a restore still relies on\<close>

text \<open>
  The footprint of the component is @{text restore_protects}: the blobs the restores in flight
  have not read yet and still will. Others must not remove them (RS-R3). It shrinks as the restores
  advance and is the component's part of the protected set that the removal tails skip.

  The blobs of the index metadata of some indices of the snapshot, found through the repository data
  the master resolved the snapshot in.
\<close>

definition restore_index_metadata_blobs ::
  "repository_data \<Rightarrow> snapshot_id \<Rightarrow> index_id set \<Rightarrow> blob_name set"
  where "restore_index_metadata_blobs repository_data snapshot indices =
    {Index_metadata_blob index uuid | index uuid.
       index \<in> indices
                                      \<and> index_meta_data_generations repository_data snapshot index = Some uuid}"

text \<open>The shards a restore restores: those of the snapshot that belong to a requested index.\<close>

definition restore_shard_keys :: "restore_run \<Rightarrow> (index_id \<times> shard_id) set"
  where "restore_shard_keys run =
    {key \<in> snapshot_shards (restore_run_data run) (restore_run_snapshot run).
       fst key \<in> restore_run_indices run}"

text \<open>
  Where each shard is: before the master is done no data node has started, and every shard is about
  to read its shard-level @{text "snap-"} blob. After that the shards' own positions say, and a shard
  that has finished has none.
\<close>

definition restore_pending_shard ::
  "restore_run \<Rightarrow> index_id \<times> shard_id \<Rightarrow> restore_shard_position option"
  where "restore_pending_shard run key =
    (if restore_run_master run = Restoring_shards then restore_run_shards run key
     else if key \<in> restore_shard_keys run then Some Load_shard_snapshot
     else None)"

text \<open>
  The master's blobs not yet read. The blobs of the root @{text "snap-"} and @{text "meta-"} are named
  by the snapshot id, and a restore without the global state never reads the @{text "meta-"} blob.
\<close>

definition restore_master_protects :: "restore_run \<Rightarrow> blob_name set"
  where "restore_master_protects run =
    (let snapshot = restore_run_snapshot run;
         metadata = restore_index_metadata_blobs (restore_run_data run) snapshot
     in case restore_run_master run of
          Read_snapshot_info \<Rightarrow>
            insert (Snapshot_info_blob snapshot)
              ((if restore_run_include_global_state run then {Global_metadata_blob snapshot} else {})
               \<union> metadata (restore_run_indices run))
        | Read_global_metadata \<Rightarrow>
            insert (Global_metadata_blob snapshot) (metadata (restore_run_indices run))
        | Read_index_metadata outstanding \<Rightarrow> metadata outstanding
        | Restoring_shards \<Rightarrow> {})"

text \<open>
  The blobs of one shard not yet read. A shard about to read its shard-level @{text "snap-"} blob
  relies on that blob and on the stored data blobs it names (@{const blob_children} of it in the
  store). A shard that has read it relies on the data blobs still outstanding.
\<close>

definition restore_shard_protects ::
  "repository_blob_store \<Rightarrow> snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    restore_shard_position option \<Rightarrow> blob_name set"
  where "restore_shard_protects repository_store snapshot index shard position =
    (case position of
       None \<Rightarrow> {}
     | Some Load_shard_snapshot \<Rightarrow>
         insert (Shard_snapshot_blob index shard snapshot)
           (blob_children repository_store (Shard_snapshot_blob index shard snapshot))
     | Some (Restore_files outstanding) \<Rightarrow> {Data_blob index shard uuid | uuid. uuid \<in> outstanding})"

definition restore_run_protects :: "repository_blob_store \<Rightarrow> restore_run \<Rightarrow> blob_name set"
  where "restore_run_protects repository_store run =
    restore_master_protects run
    \<union> (\<Union>key.
            restore_shard_protects
            repository_store
            (restore_run_snapshot run)
            (fst key)
            (snd key)
            (restore_pending_shard run key))"

definition restore_protects :: "restore_local \<Rightarrow> restore_shared \<Rightarrow> blob_name set"
  where "restore_protects local shared =
    (\<Union>key. case restore_runs local key of
              None \<Rightarrow> {}
            | Some run \<Rightarrow> restore_run_protects (restore_store shared) run)"

text \<open>
  The blobs the next step of a restore may read: the one the master is about to read (any
  outstanding index metadata blob), and for each shard the shard-level @{text "snap-"} blob or any
  outstanding data blob. Every one is in the footprint (@{text restore_next_reads_protected}).
\<close>

definition restore_run_next_reads :: "restore_run \<Rightarrow> blob_name set"
  where "restore_run_next_reads run =
    (let snapshot = restore_run_snapshot run
     in case restore_run_master run of
          Read_snapshot_info \<Rightarrow> {Snapshot_info_blob snapshot}
        | Read_global_metadata \<Rightarrow> {Global_metadata_blob snapshot}
        | Read_index_metadata outstanding \<Rightarrow>
            restore_index_metadata_blobs (restore_run_data run) snapshot outstanding
        | Restoring_shards \<Rightarrow>
            (\<Union>key. case restore_run_shards run key of
                     None \<Rightarrow> {}
                   | Some Load_shard_snapshot \<Rightarrow> {Shard_snapshot_blob (fst key) (snd key) snapshot}
                   | Some (Restore_files outstanding) \<Rightarrow>
                       {Data_blob (fst key) (snd key) uuid | uuid. uuid \<in> outstanding}))"

definition restore_next_reads :: "restore_local \<Rightarrow> blob_name set"
  where "restore_next_reads local =
    (\<Union>key. case restore_runs local key of None \<Rightarrow> {} | Some run \<Rightarrow> restore_run_next_reads run)"

subsection \<open>The rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: one read of one blob
  (A9, RS-R4). A read changes nothing in the store, so no rule changes the shared state.

  A read of one blob (@{text BlobContainer.readBlob}) that finds it: the content is what the store
  holds at the step, and the store is unchanged.
\<close>

definition restore_read :: "blob_name \<Rightarrow> blob_content \<Rightarrow> restore_shared \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_read blob_name content shared shared' =
    (\<exists>repository_store'.
       (Blob_content content, repository_store') \<in> read_blob blob_name (restore_store shared)
       \<and> shared' = shared\<lparr>restore_store := repository_store'\<rparr>)"

text \<open>
  The record of a restore that has just started: the master is about to read the root
  @{text "snap-"} blob and no shard has started.
\<close>

definition restore_new_run ::
  "snapshot_id \<Rightarrow> repository_data \<Rightarrow> bool \<Rightarrow> index_id set \<Rightarrow> restore_run"
  where "restore_new_run snapshot repository_data include_global_state indices =
    \<lparr>
      restore_run_snapshot             = snapshot,
      restore_run_data                 = repository_data,
      restore_run_include_global_state = include_global_state,
      restore_run_indices              = indices,
      restore_run_master               = Read_snapshot_info,
      restore_run_shards               = (\<lambda>shard_key. None),
      restore_run_named                = (\<lambda>shard_key. {})
    \<rparr>"

text \<open>
  A restore starts (@{text "RestoreService.restoreSnapshot"}, @{text "RestoreService.java:354-425"}):
  the master has read the repository data of some generation (the reply to
  @{text getRepositoryData}, @{text "RestoreService.java:402"}), finds the snapshot in it by name
  (@{text "RestoreService.java:407-418"}: otherwise the request fails, nothing is created) and the
  requested indices are indices of the snapshot. The restore is a new read record: no marker is set
  and nothing protects what it will read. The generation of the data is the model's choice: nothing
  in the Java ties it to the repository metadata.
\<close>

definition restore_start ::
  "snapshot_id \<Rightarrow> index_id set \<Rightarrow> bool \<Rightarrow> generation \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow>
    restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_start snapshot indices include_global_state expected local shared local' shared' =
    (\<exists>key repository_data.
       restore_reads local key = None
       \<and> repository_data_at (restore_store shared) expected = Some repository_data
       \<and> snapshot \<in> snapshots repository_data
       \<and> (\<forall>index \<in> indices. index_meta_data_generations repository_data snapshot index \<noteq> None)
       \<and> local' = local\<lparr>
           restore_reads := (restore_reads local)
             (key \<mapsto> restore_new_run snapshot repository_data include_global_state indices)
         \<rparr>
       \<and> shared' = shared)"

text \<open>
  @{text getSnapshotInfo} (@{text "BlobStoreRepository.java:2328"}): read the root
  @{text "snap-<snapshot uuid>.dat"}. The next position reads the global state if the restore
  includes it, and otherwise goes to the index metadata of the requested indices.
\<close>

definition restore_read_snapshot_info ::
  "nat \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_read_snapshot_info key local shared local' shared' =
    (\<exists>run content.
       restore_reads local key = Some run
       \<and> restore_run_master run = Read_snapshot_info
       \<and> restore_read (Snapshot_info_blob (restore_run_snapshot run)) content shared shared'
       \<and> local' = local\<lparr>
           restore_reads := (restore_reads local)
             (key \<mapsto> run\<lparr>
                restore_run_master :=
                  (if restore_run_include_global_state run then Read_global_metadata
                   else Read_index_metadata (restore_run_indices run))
              \<rparr>)
         \<rparr>)"

text \<open>
  @{text getSnapshotGlobalMetadata} (@{text "BlobStoreRepository.java:2352-2370"}): read the root
  @{text "meta-<snapshot uuid>.dat"}.
\<close>

definition restore_read_global_metadata ::
  "nat \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_read_global_metadata key local shared local' shared' =
    (\<exists>run content.
       restore_reads local key = Some run
       \<and> restore_run_master run = Read_global_metadata
       \<and> restore_read (Global_metadata_blob (restore_run_snapshot run)) content shared shared'
       \<and> local' = local\<lparr>
           restore_reads := (restore_reads local)
             (key \<mapsto> run\<lparr>restore_run_master := Read_index_metadata (restore_run_indices run)\<rparr>)
         \<rparr>)"

text \<open>
  @{text getSnapshotIndexMetaData} (@{text "BlobStoreRepository.java:2373-2384"}): read
  @{text "indices/<index id>/meta-<blob id>.dat"}, where the blob is the one
  @{const index_meta_data_generations} maps the snapshot and the index to.
\<close>

definition restore_read_index_metadata ::
  "nat \<Rightarrow> index_id \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_read_index_metadata key index local shared local' shared' =
    (\<exists>run outstanding uuid content.
       restore_reads local key = Some run
       \<and> restore_run_master run = Read_index_metadata outstanding
       \<and> index \<in> outstanding
       \<and> index_meta_data_generations (restore_run_data run) (restore_run_snapshot run) index = Some uuid
       \<and> restore_read (Index_metadata_blob index uuid) content shared shared'
       \<and> local' = local\<lparr>
           restore_reads := (restore_reads local)
             (key \<mapsto> run\<lparr>restore_run_master := Read_index_metadata (outstanding - {index})\<rparr>)
         \<rparr>)"

text \<open>
  The marker task (@{text "RestoreService.RestoreSnapshotStateTask.execute"},
  @{text "RestoreService.java:2429-2689"}) after the master has read the metadata of every
  requested index: one cluster-state update adds the @{text RestoreInProgress} entry and creates the
  shards of the requested indices with a snapshot recovery source (@{text "RestoreService.java:2612,
  2640-2649"}), so the marker goes out in the same step and the data nodes that hold the shards start
  @{text restoreShard}, one record per shard. The read record leaves @{text restore_reads} and
  becomes an entry of @{const restore_runs}. The guard is RS-R1: the snapshot is restorable in the
  data the master read, which requires every blob a restore reads to be present, and the requested
  indices have a metadata blob there. The component does not decide whether the task may run on that
  data (the Java's task checks only that no delete of the snapshot is in the cluster state,
  @{text ensureSnapshotNotDeleted}, @{text "RestoreService.java:2452, 2712"}): the composition does
  (JAVA-9, the task's check), and the restorable guard is what it must imply.
\<close>

definition restore_marked_run :: "restore_run \<Rightarrow> restore_run"
  where "restore_marked_run run =
    run\<lparr>
      restore_run_master := Restoring_shards,
      restore_run_shards := (\<lambda>shard_key.
                               if shard_key \<in> restore_shard_keys run then Some Load_shard_snapshot else None)
    \<rparr>"

definition restore_start_shards ::
  "nat \<Rightarrow> nat \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_start_shards key run_key local shared local' shared' =
    (\<exists>run.
       restore_reads local key = Some run
       \<and> restore_run_master run = Read_index_metadata {}
       \<and> restorable_data (restore_store shared) (restore_run_data run) (restore_run_snapshot run)
       \<and> (\<forall>index \<in> restore_run_indices run.
              index_meta_data_generations (restore_run_data run) (restore_run_snapshot run) index \<noteq> None)
       \<and> restore_runs local run_key = None
       \<and> local' = local\<lparr>
         restore_reads := (restore_reads local)(key := None),
         restore_runs  := (restore_runs local)(run_key \<mapsto> restore_marked_run run)
       \<rparr>
       \<and> shared' = shared)"

text \<open>
  @{text loadShardSnapshot} (@{text "BlobStoreRepository.java:3925, 4207-4218"}): read the
  shard-level @{text "snap-<snapshot uuid>.dat"}. It lists the data files of the shard snapshot, and
  the stored ones are the blobs @{text restoreFiles} then reads.
\<close>

definition restore_read_shard_snapshot ::
  "nat \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow>
    restore_shared \<Rightarrow> bool"
  where "restore_read_shard_snapshot key index shard local shared local' shared' =
    (\<exists>run files.
       restore_runs local key = Some run
       \<and> restore_run_shards run (index, shard) = Some Load_shard_snapshot
       \<and> restore_read
             (Shard_snapshot_blob index shard (restore_run_snapshot run))
             (Shard_snapshot_content files)
             shared
             shared'
       \<and> local' = local\<lparr>
           restore_runs := (restore_runs local)
             (key \<mapsto> run\<lparr>
               restore_run_shards := (restore_run_shards run)
                                       ((index, shard) \<mapsto> Restore_files {uuid. Stored_file uuid \<in> files}),
               restore_run_named  := (restore_run_named run)((index, shard) := {uuid. Stored_file uuid \<in> files})
             \<rparr>)
         \<rparr>)"

text \<open>
  @{text restoreFiles} (@{text "BlobStoreRepository.java:3987"}): read one stored data blob
  @{text "__<uuid>"}. The reads of a shard run concurrently in any order, so each step reads one
  outstanding blob.
\<close>

definition restore_read_data_blob ::
  "nat \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow>
    restore_shared \<Rightarrow> bool"
  where "restore_read_data_blob key index shard uuid local shared local' shared' =
    (\<exists>run outstanding content.
       restore_runs local key = Some run
       \<and> restore_run_shards run (index, shard) = Some (Restore_files outstanding)
       \<and> uuid \<in> outstanding
       \<and> restore_read (Data_blob index shard uuid) content shared shared'
       \<and> local' = local\<lparr>
           restore_runs := (restore_runs local)
             (key \<mapsto> run\<lparr>
                restore_run_shards :=
                  (restore_run_shards run)((index, shard) \<mapsto> Restore_files (outstanding - {uuid}))
              \<rparr>)
         \<rparr>)"

text \<open>
  A read that fails (@{const read_blob_failed}): the next read of the run is of a blob that the
  store cannot return whole at that moment (an overwrite in progress, a version that changed under a
  resumed read, a blob that is missing). The Java fails the restore (@{text SnapshotMissingException}
  or @{text SnapshotException}) and nothing is written.
\<close>

definition restore_read_fails :: "restore_run \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_read_fails run shared =
    (\<exists>blob_name \<in> restore_run_next_reads run.
       (Read_failed, restore_store shared) \<in> read_blob_failed blob_name (restore_store shared))"

text \<open>
  A read of the master that fails (@{const restore_read_fails}) before the marker task: the request
  fails (@{text SnapshotMissingException}), no marker is set and no shard was created. The read
  record goes.
\<close>

definition restore_read_abandoned ::
  "nat \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_read_abandoned key local shared local' shared' =
    (\<exists>run.
       restore_reads local key = Some run
       \<and> restore_run_master run \<noteq> Restoring_shards
       \<and> restore_read_fails run shared
       \<and> local' = local\<lparr>restore_reads := (restore_reads local)(key := None)\<rparr>
       \<and> shared' = shared)"

text \<open>
  The restore ends when the master is done and every shard has read all its blobs (the listeners of
  @{text restoreShard} have completed), or when a read fails (@{const restore_read_fails}): the run
  stops where it is. The record goes and the marker is cleared; nothing else changes, so a failed
  restore only shrinks the footprint.
\<close>

definition restore_finish ::
  "nat \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_finish key local shared local' shared' =
    (\<exists>run.
       restore_runs local key = Some run
       \<and> ((restore_run_master run = Restoring_shards
           \<and> (\<forall>shard_key. restore_run_shards run shard_key = None
                          \<or> restore_run_shards run shard_key = Some (Restore_files {})))
          \<or> restore_read_fails run shared)
       \<and> local' = local\<lparr>restore_runs := (restore_runs local)(key := None)\<rparr>
       \<and> shared' = shared)"

text \<open>
  The labelled step: the marker task sends the marker of the snapshot, a finish clears it, and the
  start of a restore, the master's reads and the data nodes' reads are internal.
\<close>

definition restore_step ::
  "restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_event option \<Rightarrow> restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_step local shared event local' shared' =
    ((\<exists>key run_key run.
        restore_reads local key = Some run
        \<and> event = Some (Restore_marker_sent (Restore_in_use (restore_run_snapshot run)))
        \<and> restore_start_shards key run_key local shared local' shared')
     \<or> (\<exists>key snapshot.
          event = Some (Restore_marker_sent (Restore_finish snapshot))
          \<and> restore_finish key local shared local' shared'
          \<and> (\<exists>run. restore_runs local key = Some run \<and> restore_run_snapshot run = snapshot))
     \<or> (event = None
        \<and> ((\<exists>snapshot indices include_global_state expected.
               restore_start
                   snapshot
                   indices
                   include_global_state
                   expected
                   local
                   shared
                   local'
                   shared')
           \<or> (\<exists>key. restore_read_snapshot_info key local shared local' shared')
           \<or> (\<exists>key. restore_read_global_metadata key local shared local' shared')
           \<or> (\<exists>key index. restore_read_index_metadata key index local shared local' shared')
           \<or> (\<exists>key. restore_read_abandoned key local shared local' shared')
           \<or> (\<exists>key index shard. restore_read_shard_snapshot
                                    key
                                    index
                                    shard
                                    local
                                    shared
                                    local'
                                    shared')
           \<or> (\<exists>key index shard uuid.
                restore_read_data_blob key index shard uuid local shared local' shared'))))"

text \<open>Initially no restore is in flight. The blob container is arbitrary.\<close>

definition restore_initial :: "restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_initial local shared = (restore_runs local = Map.empty
                                         \<and> restore_reads local = Map.empty)"

subsection \<open>The rely\<close>

text \<open>
  The environment is every other component. What the restore assumes of it is a relation on the
  shared state, indexed by the local state, in two named conjuncts, both about the footprint
  @{const restore_protects}. Nothing is assumed about any other blob, so the environment may write
  and remove them freely, and may replace a metadata blob of a snapshot by another valid capture
  between two restores (RS-G5). The composition proves each conjunct (@{text System_Discharge}).

  The blobs a restore has still to read are present afterwards (RS-R3, and RS-R2: a snapshot that a
  restore uses is not deleted, SIP-G7, so no removal list names its blobs). Discharged by: the
  removal tails' DC-G2 with the footprint in the protected set, DC-G6 (what the removals list), SIP-G7
  (the in-use marker keeps a delete of the snapshot from starting while the restore is in flight,
  and the restore from starting while a delete covers it), and the write-once discipline of the
  writers (BC-G3).
\<close>

definition rely_restore_protected_present ::
  "restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "rely_restore_protected_present local shared shared' =
    (\<forall>blob_name \<in> restore_protects local shared. blob_name \<in> present_blobs (restore_store shared'))"

text \<open>
  The shard-level @{text "snap-"} blobs a restore has still to read keep their content: it names the
  data blobs the shard restore will read (A9: a blob is written once and read whole, RS-R4). Discharged
  by: BC-G3 and the no-overwrite guarantees of the writers (SH, FN, DC). The other blobs of the
  footprint may be replaced by another valid capture (RS-G5): the model gives their contents no
  structure, and a read returns whichever capture the store holds at that step.
\<close>

definition rely_restore_shard_snapshots_unchanged ::
  "restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "rely_restore_shard_snapshots_unchanged local shared shared' =
    (\<forall>blob_name \<in> restore_protects local shared.
       (\<exists>index shard snapshot. blob_name = Shard_snapshot_blob index shard snapshot)
       \<longrightarrow> restore_store shared' blob_name = restore_store shared blob_name)"

definition restore_rely :: "restore_local \<Rightarrow> restore_shared \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_rely local shared shared' =
    (rely_restore_protected_present local shared shared'
     \<and> rely_restore_shard_snapshots_unchanged local shared shared')"

interpretation restore: labelled_rely_guarantee restore_initial restore_step restore_rely .

subsection \<open>The guarantee\<close>

text \<open>
  The shape of a restore. Local. Each clause is kept by one step and is what the read-kind lemma
  (RS-G3) and the proofs about the positions need.

  \<^item> every requested index has a metadata blob in the data the master resolved (the start guard);
  \<^item> the indices still to read are requested ones;
  \<^item> no shard has a record before the master is done, and a shard with a record is a shard of the
    snapshot that belongs to a requested index;
  \<^item> the data blobs a shard still has to read are among those its shard-level @{text "snap-"} blob
    named when it was read.
\<close>

definition restore_run_wellformed :: "restore_run \<Rightarrow> bool"
  where "restore_run_wellformed run =
    ((\<forall>index \<in> restore_run_indices run.
        index_meta_data_generations (restore_run_data run) (restore_run_snapshot run) index \<noteq> None)
     \<and> (case restore_run_master run of
          Read_index_metadata outstanding \<Rightarrow> outstanding \<subseteq> restore_run_indices run
        | _ \<Rightarrow> True)
     \<and> (restore_run_master run \<noteq> Restoring_shards \<longrightarrow> (\<forall>key. restore_run_shards run key = None))
     \<and> (\<forall>key. restore_run_shards run key \<noteq> None \<longrightarrow> key \<in> restore_shard_keys run)
     \<and> (\<forall>key outstanding. restore_run_shards run key = Some (Restore_files outstanding)
          \<longrightarrow> outstanding \<subseteq> restore_run_named run key))"

definition restore_runs_wellformed :: "restore_local \<Rightarrow> bool"
  where "restore_runs_wellformed local =
    (\<forall>key run. restore_runs local key = Some run \<longrightarrow> restore_run_wellformed run)"

text \<open>
  Mixed (local and shared). Every blob a restore still relies on is present (RS-G2). The start guard
  establishes it, a step only reads and so only shrinks the footprint, and the rely keeps the blobs
  of the footprint present.
\<close>

definition restore_protects_present :: "restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_protects_present local shared =
    (restore_protects local shared \<subseteq> present_blobs (restore_store shared))"

definition restore_guarantee :: "restore_local \<Rightarrow> restore_shared \<Rightarrow> bool"
  where "restore_guarantee local shared =
    (restore_runs_wellformed local \<and> restore_protects_present local shared)"

end
