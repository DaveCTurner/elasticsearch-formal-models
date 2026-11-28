theory Shard_Snapshotter_Contract
  imports Contract_Events Boundary_Events Repository_Data_Cleanup
begin

section \<open>The shard snapshotter as a component: state, rules, rely and guarantee\<close>

text \<open>
  The shard snapshotter (SH, @{text "doc/contracts/shard-snapshotter.md"}) is a component with its
  own state types and its own rules. It imports only data-level theories: the blob container, the
  repository data and the boundary events.

  The local state is the data node's shard snapshots in flight (@{text shard_records}). The shared
  state (@{text shard_shared}) is the footprint of the rules: the blob store, the @{text INIT}
  markers the master has published for this data node, the UUID ghost and the overwrite ghost.
  Nothing else is read or written. The marker comes in as a boundary event
  (@{const Init_marker}): a marker in the shared set is a shard assigned to this data node, and the
  environment adds it. The result goes out as the boundary event @{const Shard_snapshot_result}.

  The rely is an abstract relation on the shared state, indexed by the local state, and the
  guarantee holds for every step that satisfies it.
\<close>

subsection \<open>The state\<close>

text \<open>
  The positions of one @{text snapshotShard} call, one per effect on a shared object
  (DESIGN.md section 3.1).

  \<^item> @{text Read_history}: about to read the previous shard generation blob;
  \<^item> @{text Write_generation}: holds the history, about to write the new shard generation blob;
  \<^item> @{text Upload_data}: has written the generation blob @{text new}, holds the files of the
    snapshot and the UUIDs of the data blobs still to upload;
  \<^item> @{text Report_result}: has written the shard-level @{text "snap-"} blob, about to report.
\<close>

datatype shard_snapshot =
    Read_history snapshot_id index_id shard_id uuid
  | Write_generation snapshot_id index_id shard_id shard_snapshot_files
  | Upload_data snapshot_id index_id shard_id uuid "data_file set" "uuid set"
  | Report_result snapshot_id index_id shard_id uuid

type_synonym shard_records = "index_id \<times> shard_id \<Rightarrow> shard_snapshot option"

primrec shard_snapshot_target :: "shard_snapshot \<Rightarrow> snapshot_id \<times> index_id \<times> shard_id"
  where "shard_snapshot_target (Read_history snapshot index shard previous) = (snapshot, index, shard)"
  | "shard_snapshot_target (Write_generation snapshot index shard history) = (snapshot, index, shard)"
  | "shard_snapshot_target (Upload_data snapshot index shard new files outstanding) =
    (snapshot, index, shard)"
  | "shard_snapshot_target (Report_result snapshot index shard new) = (snapshot, index, shard)"

text \<open>Positions after the shard-level @{text "snap-"} blob has been written.\<close>

primrec shard_snapshot_written :: "shard_snapshot \<Rightarrow> bool"
  where "shard_snapshot_written (Read_history snapshot index shard previous) = False"
  | "shard_snapshot_written (Write_generation snapshot index shard history) = False"
  | "shard_snapshot_written (Upload_data snapshot index shard new files outstanding) = False"
  | "shard_snapshot_written (Report_result snapshot index shard new) = True"

text \<open>
  The position at which @{text snapshotShard} begins, given the generation the marker supplied. A
  shard with no previous generation reads nothing: it begins at the write of the new generation
  blob with an empty history.
\<close>

primrec initial_shard_position ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_generation \<Rightarrow> shard_snapshot"
  where "initial_shard_position snapshot index shard New_shard_generation
         = Write_generation snapshot index shard Map.empty"
  | "initial_shard_position snapshot index shard (Shard_generation uuid)
     = Read_history snapshot index shard uuid"

lemma initial_shard_position_target:
  "shard_snapshot_target (initial_shard_position snapshot index shard previous)
    = (snapshot, index, shard)"
  by (cases previous) simp_all

text \<open>The UUIDs the data node has chosen and not yet written a blob for, or still names.\<close>

primrec shard_chosen_uuids :: "shard_snapshot \<Rightarrow> uuid set"
  where "shard_chosen_uuids (Read_history snapshot index shard previous) = {}"
  | "shard_chosen_uuids (Write_generation snapshot index shard history) = {}"
  | "shard_chosen_uuids (Upload_data snapshot index shard new files outstanding) =
    insert new outstanding"
  | "shard_chosen_uuids (Report_result snapshot index shard new) = {new}"

text \<open>
  The blobs a record names directly: the shard-level @{text "snap-"} blob it will write, the new
  generation blob once it has chosen it, and the data blobs it has still to upload. Each is in the
  container of the record's own shard.
\<close>

primrec shard_record_blobs :: "shard_snapshot \<Rightarrow> blob_name set"
  where "shard_record_blobs (Read_history snapshot index shard previous) =
    {Shard_snapshot_blob index shard snapshot}"
  | "shard_record_blobs (Write_generation snapshot index shard history) =
    {Shard_snapshot_blob index shard snapshot}"
  | "shard_record_blobs (Upload_data snapshot index shard new files outstanding) =
    {Shard_snapshot_blob index shard snapshot, Shard_generation_blob index shard new}
    \<union> Data_blob index shard ` outstanding"
  | "shard_record_blobs (Report_result snapshot index shard new) =
    {Shard_snapshot_blob index shard snapshot, Shard_generation_blob index shard new}"

definition shard_record_own_shard :: "index_id \<times> shard_id \<Rightarrow> shard_snapshot \<Rightarrow> bool"
  where "shard_record_own_shard key operation =
    (\<forall>blob_name \<in> shard_record_blobs operation. blob_shard blob_name = Some key)"

lemma shard_record_own_shard_target:
  "shard_snapshot_target operation = (snapshot, index, shard)
    \<Longrightarrow> shard_record_own_shard (index, shard) operation"
  by (cases operation) (auto simp: shard_record_own_shard_def)

lemma shard_record_own_shard_key:
  "shard_record_own_shard key operation \<Longrightarrow> shard_snapshot_target operation = (snapshot, index, shard)
    \<Longrightarrow> key = (index, shard)"
  by (cases operation) (auto simp: shard_record_own_shard_def)

text \<open>
  The shared state of the shard snapshotter. @{text shared_markers} holds the @{const Init_marker}s
  assigned to this data node: the master adds them and the data node's report removes the marker
  of the shard it answers. @{text shared_used_uuids} and @{text shared_overwritten} are the ghosts
  the rules read and write (the supply of fresh UUIDs, and whether a write replaced a blob).
\<close>

record shard_shared =
  shared_store :: repository_blob_store
  shared_markers :: "shard_marker set"
  shared_used_uuids :: "uuid set"
  shared_overwritten :: bool

primrec marker_target :: "shard_marker \<Rightarrow> snapshot_id \<times> index_id \<times> shard_id"
  where "marker_target (Init_marker snapshot index shard generation) = (snapshot, index, shard)"
  | "marker_target (Abort_marker snapshot index shard) = (snapshot, index, shard)"

text \<open>The shard is assigned to this data node, with some previous generation.\<close>

definition shard_assigned :: "shard_shared \<Rightarrow> snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> bool"
  where "shard_assigned shared snapshot index shard =
    (\<exists>previous. Init_marker snapshot index shard previous \<in> shared_markers shared)"

subsection \<open>The rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a blob-store call is
  one step, local computation merges into the neighbouring effect, and the failure of any blob
  effect is not modelled. The rules relate the records and the shared state before and after.
\<close>

text \<open>
  @{text SnapshotShardsService.startNewShards} (@{text "SnapshotShardsService.java:668-675"}): the
  data node finds a shard assigned to it by an @{text INIT} marker and calls @{text snapshotShard}
  with the generation the marker carries. A shard is started once: its marker leaves the shared
  set only when the data node reports.
\<close>

definition start_shard_snapshot ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "start_shard_snapshot records shared records' shared' =
    (\<exists>snapshot index shard previous.
       records (index, shard) = None
       \<and> Init_marker snapshot index shard previous \<in> shared_markers shared
       \<and> records' = records((index, shard) \<mapsto> initial_shard_position snapshot index shard previous)
       \<and> shared' = shared)"

text \<open>
  @{text buildBlobStoreIndexShardSnapshots} (@{text "BlobStoreRepository.java:4250-4358"}): a
  @{const read_blob} of the previous shard generation blob, which yields the history. The Java's
  recovery path for a missing blob is not modelled: a read that does not find the blob has no step.
\<close>

definition read_shard_generation_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "read_shard_generation_blob records shared records' shared' =
    (\<exists>snapshot index shard previous history repository_store'.
       records (index, shard) = Some (Read_history snapshot index shard previous)
       \<and> (Blob_content (Shard_generation_content history), repository_store') \<in>
           read_blob (Shard_generation_blob index shard previous) (shared_store shared)
       \<and> records' = records((index, shard) \<mapsto> Write_generation snapshot index shard history)
       \<and> shared' = shared\<lparr>shared_store := repository_store'\<rparr>)"

text \<open>
  The new @{text "index-<new generation>"} blob (@{text "BlobStoreRepository.java:3687-3716"}),
  written before any data blob. The diff of the commit's files against the history
  (@{text "BlobStoreRepository.java:3591-3659"}) is local and merges into this step: it chooses the
  files the snapshot uses and the data node chooses the new generation. Each file is either
  reused, a file of the history whose blob exists and is not written again, or new, with a fresh
  UUID, stored or virtual. The model lets any file of the history be reused, which includes every
  reuse the Java makes: whether the Java's comparison by name, size and checksum is sound is not
  modelled. The blob is the history with one entry added, for the snapshot's name
  (@{text "BlobStoreRepository.java:3683"}). The Java aborts when the history already holds the
  name: the rule has no such guard and replaces the entry, which the clause on markers makes
  unreachable (the snapshot id is fresh, SH-R3). Only stored new files are uploaded, so only they
  are outstanding.
\<close>

definition write_generation_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "write_generation_blob records shared records' shared' =
    (\<exists>snapshot index shard history new_generation reused new_files response repository_store'.
       records (index, shard) = Some (Write_generation snapshot index shard history)
       \<and> reused \<subseteq> listed_files history
       \<and> new_generation \<notin> shared_used_uuids shared
       \<and> data_file_uuid ` new_files \<inter> shared_used_uuids shared = {}
       \<and> new_generation \<notin> data_file_uuid ` new_files
       \<and> (response, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob index shard new_generation)
               (Shard_generation_content
                  (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files)))
               (shared_store shared)
       \<and> records' = records((index, shard) \<mapsto> Upload_data
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 (reused \<union> new_files)
                                                 {uuid. Stored_file uuid \<in> new_files})
       \<and> shared' = shared\<lparr>
         shared_store       := repository_store',
         shared_used_uuids  := shared_used_uuids shared
                               \<union> insert new_generation (data_file_uuid ` new_files),
         shared_overwritten := (shared_overwritten shared
                                \<or> shared_store shared (Shard_generation_blob
                                                           index
                                                           shard
                                                           new_generation) \<noteq> None)
       \<rparr>)"

text \<open>
  @{text snapshotFile} (@{text "BlobStoreRepository.java:4399-4468"}): the upload of one data blob
  @{text "__<uuid>"} with @{text "writeBlob(..., false)"} (@{text "line 4445"}). The uploads run
  concurrently in any order, so each step writes one blob of the outstanding set. Multi-part
  files and the verification read (@{text "line 4465"}) are not modelled.
\<close>

definition upload_data_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "upload_data_blob records shared records' shared' =
    (\<exists>snapshot index shard new_generation files outstanding uuid response repository_store'.
       records (index, shard) = Some (Upload_data
                                          snapshot
                                          index
                                          shard
                                          new_generation
                                          files
                                          outstanding)
       \<and> uuid \<in> outstanding
       \<and> (response, repository_store') \<in>
           write_blob False (Data_blob index shard uuid) Data_content (shared_store shared)
       \<and> records' = records((index, shard) \<mapsto> Upload_data
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 files
                                                 (outstanding - {uuid}))
       \<and> shared' = shared\<lparr>
         shared_store       := repository_store',
         shared_overwritten := (shared_overwritten shared
                                \<or> shared_store shared (Data_blob index shard uuid) \<noteq> None)
       \<rparr>)"

text \<open>
  The shard-level @{text "snap-<snapshot uuid>.dat"} blob (@{text "BlobStoreRepository.java:3799"}),
  written on the thread that finished the last upload, so once every data blob is written. It
  lists all the data files of this snapshot, the reused ones and the new ones.
\<close>

definition write_shard_snapshot_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "write_shard_snapshot_blob records shared records' shared' =
    (\<exists>snapshot index shard new_generation files response repository_store'.
       records (index, shard) = Some (Upload_data snapshot index shard new_generation files {})
       \<and> (response, repository_store') \<in>
           write_blob
               False
               (Shard_snapshot_blob index shard snapshot)
               (Shard_snapshot_content files)
               (shared_store shared)
       \<and> records' = records((index, shard) \<mapsto> Report_result snapshot index shard new_generation)
       \<and> shared' = shared\<lparr>
         shared_store       := repository_store',
         shared_overwritten := (shared_overwritten shared
                                \<or> shared_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None)
       \<rparr>)"

text \<open>
  @{text SnapshotShardsService.notifySuccessfulSnapshotShard}
  (@{text "SnapshotShardsService.java:836-848"}): the data node reports the new generation to the
  master and its operation ends. It is the event @{const Shard_snapshot_result}, shared with the
  snapshots-in-progress machine. The data node's own side removes the record and answers the
  marker (the shard is no longer assigned to it). The report writes no blob. The failure report is
  not modelled.
\<close>

definition report_shard_result ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "report_shard_result snapshot index shard new records shared records' shared' =
    (records (index, shard) = Some (Report_result snapshot index shard new)
     \<and> records' = records((index, shard) := None)
     \<and> shared' = shared\<lparr>shared_markers := {marker \<in> shared_markers shared. marker_target marker \<noteq> (snapshot, index, shard)}\<rparr>)"

subsection \<open>The labelled step and the initial states\<close>

definition shard_snapshotter_step ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_snapshot_result option \<Rightarrow> shard_records \<Rightarrow>
    shard_shared \<Rightarrow> bool"
  where "shard_snapshotter_step records shared event records' shared' =
    ((event = None
      \<and> (start_shard_snapshot records shared records' shared'
         \<or> read_shard_generation_blob records shared records' shared'
         \<or> write_generation_blob records shared records' shared'
         \<or> upload_data_blob records shared records' shared'
         \<or> write_shard_snapshot_blob records shared records' shared'))
     \<or> (\<exists>snapshot index shard new.
          event = Some (Shard_snapshot_result
                            snapshot
                            index
                            shard
                            (Shard_snapshot_success (Shard_generation new)))
          \<and> report_shard_result snapshot index shard new records shared records' shared'))"

definition shard_initial :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_initial records shared =
    (records = Map.empty
     \<and> shared_store shared = Map.empty
     \<and> shared_markers shared = {}
     \<and> shared_used_uuids shared = {}
     \<and> \<not> shared_overwritten shared)"

subsection \<open>The rely\<close>

text \<open>
  The blobs a record relies on, given the store: the shard generation blob it reads with the data
  blobs it lists, the data blobs of the history it holds, the new generation blob it has written
  with the data blobs it lists, and the shard-level @{text "snap-"} blob with its data blobs once
  written. Blobs not yet written are absent, and the rely keeps present blobs present only.
\<close>

primrec record_relied_blobs :: "repository_blob_store \<Rightarrow> shard_snapshot \<Rightarrow> blob_name set"
  where "record_relied_blobs store (Read_history snapshot index shard previous) =
    insert (Shard_generation_blob index shard previous)
      (blob_children store (Shard_generation_blob index shard previous))"
  | "record_relied_blobs store (Write_generation snapshot index shard history)
     = stored_data_blobs index shard (listed_files history)"
  | "record_relied_blobs store (Upload_data snapshot index shard new files outstanding) =
    insert (Shard_generation_blob index shard new)
      (blob_children store (Shard_generation_blob index shard new))"
  | "record_relied_blobs store (Report_result snapshot index shard new) =
    {Shard_generation_blob index shard new, Shard_snapshot_blob index shard snapshot}
    \<union> blob_children store (Shard_generation_blob index shard new)
    \<union> blob_children store (Shard_snapshot_blob index shard snapshot)"

text \<open>
  SH-R1 (history stays): the environment does not remove a blob that a record relies on, from the
  start of the shard snapshot until its result is accepted, which removes the record.
\<close>

definition rely_history_stays :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_history_stays records shared shared' =
    (\<forall>key operation. records key = Some operation \<longrightarrow>
       (\<forall>blob_name \<in> record_relied_blobs (shared_store shared) operation.
          shared_store shared blob_name \<noteq> None \<longrightarrow> shared_store shared' blob_name \<noteq> None))"

text \<open>
  SH-R3 for the blobs, and SH-G2 and SH-G4 seen from outside: the environment never writes inside
  a shard container. It may remove a blob there (a cleanup of old shard generation blobs), and what
  stays has its content. The shard snapshots of every shard are the data node's records, so the
  writes of other shard snapshots are local steps and not the environment's.
\<close>

definition rely_confined :: "shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_confined shared shared' =
    (\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
       shared_store shared' blob_name = shared_store shared blob_name
       \<or> shared_store shared' blob_name = None)"

text \<open>
  What the environment does to the markers (SH-R2, SH-R3 and the hand-over of SIP-G2). A marker
  that is new names a shard whose snapshot has written no shard-level blob there (the id is fresh).
  The marker of a shard with a record stays until the record reports, which removes it. Every
  marker names a previous generation whose blob is intact.
\<close>

definition rely_markers :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_markers records shared shared' =
    ((\<forall>snapshot index shard previous.
        Init_marker snapshot index shard previous \<in> shared_markers shared'
        \<longrightarrow> Init_marker snapshot index shard previous \<notin> shared_markers shared
        \<longrightarrow> shared_store shared' (Shard_snapshot_blob index shard snapshot) = None)
     \<and> (\<forall>key operation snapshot index shard previous.
          records key = Some operation \<longrightarrow> shard_snapshot_target operation = (snapshot, index, shard)
          \<longrightarrow> Init_marker snapshot index shard previous \<in> shared_markers shared
          \<longrightarrow> Init_marker snapshot index shard previous \<in> shared_markers shared')
     \<and> (\<forall>snapshot index shard uuid.
          Init_marker snapshot index shard (Shard_generation uuid) \<in> shared_markers shared'
          \<longrightarrow> shard_generation_blob_ok (shared_store shared') index shard uuid))"

text \<open>
  SH-R5 (UUID freshness): the supply of used UUIDs only grows, and the environment does not
  overwrite a blob (the overwrite ghost stays false).
\<close>

definition rely_fresh :: "shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_fresh shared shared' =
    (shared_used_uuids shared \<subseteq> shared_used_uuids shared'
     \<and> (shared_overwritten shared' \<longrightarrow> shared_overwritten shared))"

definition shard_rely :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_rely records shared shared' =
    (rely_history_stays records shared shared'
     \<and> rely_confined shared shared'
     \<and> rely_markers records shared shared'
     \<and> rely_fresh shared shared')"

interpretation shard_snapshotter:
  labelled_rely_guarantee shard_initial shard_snapshotter_step shard_rely .

subsection \<open>The guarantee\<close>

text \<open>
  The snapshot-level @{text "snap-"} blob of a shard that is still assigned is absent, unless the
  record of that shard has written it (SH-G2: the write of @{text "snap-S"} never overwrites, and
  SH-R3: no other actor writes it). Mixed: the records and the shared state.
\<close>

definition pending_snapshot_blobs_owned :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "pending_snapshot_blobs_owned records shared =
    (\<forall>snapshot index shard previous.
       Init_marker snapshot index shard previous \<in> shared_markers shared
       \<longrightarrow> shared_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None
       \<longrightarrow> (\<exists>operation. records (index, shard) = Some operation
                      \<and> shard_snapshot_target operation = (snapshot, index, shard)
                      \<and> shard_snapshot_written operation))"

text \<open>A marker names a previous generation whose blob and data are present.\<close>

definition pending_generations_ok :: "shard_shared \<Rightarrow> bool"
  where "pending_generations_ok shared =
    (\<forall>snapshot index shard uuid.
       Init_marker snapshot index shard (Shard_generation uuid) \<in> shared_markers shared
       \<longrightarrow> shard_generation_blob_ok (shared_store shared) index shard uuid)"

text \<open>Every blob in a shard container with a UUID in its name has a used UUID.\<close>

definition shard_blobs_uuids_used :: "shard_shared \<Rightarrow> bool"
  where "shard_blobs_uuids_used shared =
    (\<forall>blob_name uuid. shared_store shared blob_name \<noteq> None \<longrightarrow> blob_shard blob_name \<noteq> None
       \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> shared_used_uuids shared)"

text \<open>
  The shard snapshot at each position, for one record (SH-G1). At every position the shard is
  still assigned. Before the new generation blob is written, the history it will list is present,
  as is the previous generation blob when it is read. After it is written, the blob lists the files
  of the history and those of the snapshot, reused and new, and every stored data blob it lists is
  present or still outstanding. Only the new files are outstanding, and they are absent, so the
  uploads create blobs and never replace one. When the shard snapshot is complete, both the new
  generation blob and the shard-level @{text "snap-"} blob are complete.
\<close>

primrec shard_position_ok :: "shard_shared \<Rightarrow> shard_snapshot \<Rightarrow> bool"
  where "shard_position_ok shared (Read_history snapshot index shard previous) =
    (shard_assigned shared snapshot index shard
     \<and> shard_generation_blob_ok (shared_store shared) index shard previous)"
  | "shard_position_ok shared (Write_generation snapshot index shard history) =
    (shard_assigned shared snapshot index shard
     \<and> stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shared_store shared))"
  | "shard_position_ok shared (Upload_data snapshot index shard new files outstanding) =
    (shard_assigned shared snapshot index shard
     \<and> (\<exists>entries. shared_store shared (Shard_generation_blob index shard new)
                 = Some (Shard_generation_content entries)
                  \<and> files \<subseteq> listed_files entries
                  \<and> stored_data_blobs index shard (listed_files entries)
                    \<subseteq> present_blobs (shared_store shared) \<union> Data_blob index shard ` outstanding)
     \<and> (\<forall>uuid \<in> outstanding. shared_store shared (Data_blob index shard uuid) = None))"
  | "shard_position_ok shared (Report_result snapshot index shard new) =
    (shard_assigned shared snapshot index shard
     \<and> shard_generation_blob_ok (shared_store shared) index shard new
     \<and> shard_snapshot_blob_ok (shared_store shared) index shard snapshot)"

text \<open>
  Where a record has written the generation blob (position @{const Upload_data}), the blob has
  the entry of the snapshot's name with the record's files. Where it has written the shard-level
  blob too (position @{const Report_result}), that entry is the set of files the shard-level blob
  lists.
\<close>

primrec record_entries_agree :: "repository_blob_store \<Rightarrow> shard_snapshot \<Rightarrow> bool"
  where "record_entries_agree store (Read_history snapshot index shard previous) = True"
  | "record_entries_agree store (Write_generation snapshot index shard history) = True"
  | "record_entries_agree store (Upload_data snapshot index shard new files outstanding) =
    (\<exists>entries. store (Shard_generation_blob index shard new) = Some (Shard_generation_content entries)
               \<and> entries (snapshot_name_of snapshot) = Some files)"
  | "record_entries_agree store (Report_result snapshot index shard new) =
    (\<exists>entries files.
       store (Shard_generation_blob index shard new) = Some (Shard_generation_content entries)
       \<and> store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)
       \<and> entries (snapshot_name_of snapshot) = Some files)"

text \<open>
  The clause of one record at its key: it names blobs of its own shard container, its position is
  sound, and the UUIDs it has chosen are used.
\<close>

definition shard_record_sound :: "index_id \<times> shard_id \<Rightarrow> shard_snapshot \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_record_sound key operation shared =
    (shard_record_own_shard key operation
     \<and> shard_position_ok shared operation
     \<and> record_entries_agree (shared_store shared) operation
     \<and> shard_chosen_uuids operation \<subseteq> shared_used_uuids shared)"

definition shard_guarantee :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_guarantee records shared =
    ((\<forall>key operation. records key = Some operation \<longrightarrow> shard_record_sound key operation shared)
     \<and> pending_snapshot_blobs_owned records shared
     \<and> pending_generations_ok shared
     \<and> shard_blobs_uuids_used shared
     \<and> \<not> shared_overwritten shared)"

lemma shard_guarantee_sound:
  "shard_guarantee records shared \<Longrightarrow> records key = Some operation
    \<Longrightarrow> shard_record_sound key operation shared"
  by (cases key) (auto simp: shard_guarantee_def)

subsection \<open>The environment keeps the guarantee\<close>

text \<open>
  A shard generation blob that the environment does not remove, and whose data blobs it does not
  remove, is still complete. The environment writes nothing in a shard container, so what stays
  has its content.
\<close>

lemma generation_ok_after_rely:
  assumes "shard_generation_blob_ok store index shard uuid"
    and "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
           store' blob_name = store blob_name \<or> store' blob_name = None"
    and "\<forall>blob_name \<in> insert (Shard_generation_blob index shard uuid)
                              (blob_children store (Shard_generation_blob index shard uuid)).
           store blob_name \<noteq> None \<longrightarrow> store' blob_name \<noteq> None"
  shows "shard_generation_blob_ok store' index shard uuid"
proof -
  from assms(1) obtain entries where
    content: "store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)"
    and present: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs store"
    by (auto simp: shard_generation_blob_ok_def)
  have children: "blob_children store (Shard_generation_blob index shard uuid)
                  = stored_data_blobs index shard (listed_files entries)"
    using content by (simp add: blob_children_def)
  have kept: "store' (Shard_generation_blob index shard uuid)
                = store (Shard_generation_blob index shard uuid)"
  proof -
    have "store' (Shard_generation_blob index shard uuid) = store (Shard_generation_blob
                                                                       index
                                                                       shard
                                                                       uuid)
          \<or> store' (Shard_generation_blob index shard uuid) = None"
      using assms(2) by simp
    moreover have "store' (Shard_generation_blob index shard uuid) \<noteq> None"
      using assms(3) content by simp
    ultimately show ?thesis by simp
  qed
  have "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs store'"
  proof
    fix blob_name
    assume member: "blob_name \<in> stored_data_blobs index shard (listed_files entries)"
    with present have "store blob_name \<noteq> None" by (auto simp: present_blobs_def)
    with member assms(3) children show "blob_name \<in> present_blobs store'"
      by (auto simp: present_blobs_def)
  qed
  with kept content show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

lemma snapshot_ok_after_rely:
  assumes "shard_snapshot_blob_ok store index shard snapshot"
    and "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
           store' blob_name = store blob_name \<or> store' blob_name = None"
    and "\<forall>blob_name \<in> insert (Shard_snapshot_blob index shard snapshot)
                              (blob_children store (Shard_snapshot_blob index shard snapshot)).
           store blob_name \<noteq> None \<longrightarrow> store' blob_name \<noteq> None"
  shows "shard_snapshot_blob_ok store' index shard snapshot"
proof -
  from assms(1) obtain files where
    content: "store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs store"
    by (auto simp: shard_snapshot_blob_ok_def)
  have children: "blob_children store (Shard_snapshot_blob index shard snapshot)
                  = stored_data_blobs index shard files"
    using content by (simp add: blob_children_def)
  have kept: "store' (Shard_snapshot_blob index shard snapshot)
                = store (Shard_snapshot_blob index shard snapshot)"
  proof -
    have "store' (Shard_snapshot_blob index shard snapshot) = store (Shard_snapshot_blob
                                                                         index
                                                                         shard
                                                                         snapshot)
          \<or> store' (Shard_snapshot_blob index shard snapshot) = None"
      using assms(2) by simp
    moreover have "store' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
      using assms(3) content by simp
    ultimately show ?thesis by simp
  qed
  have "stored_data_blobs index shard files \<subseteq> present_blobs store'"
  proof
    fix blob_name
    assume member: "blob_name \<in> stored_data_blobs index shard files"
    with present have "store blob_name \<noteq> None" by (auto simp: present_blobs_def)
    with member assms(3) children show "blob_name \<in> present_blobs store'"
      by (auto simp: present_blobs_def)
  qed
  with kept content show ?thesis by (auto simp: shard_snapshot_blob_ok_def)
qed

lemma rely_kept:
  assumes "rely_confined shared shared'" and "blob_shard blob_name \<noteq> None"
    and "shared_store shared' blob_name \<noteq> None"
  shows "shared_store shared' blob_name = shared_store shared blob_name"
  using assms unfolding rely_confined_def by metis

text \<open>
  The clause of a record's position is kept by a rely step: the marker stays, and the blobs the
  record relies on stay, with their content.
\<close>

lemma position_after_rely:
  assumes "shard_position_ok shared operation"
    and "rely_history_stays records shared shared'" and "rely_confined shared shared'"
    and "rely_markers records shared shared'"
    and "records key = Some operation"
  shows "shard_position_ok shared' operation"
proof -
  have conf: "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
      shared_store shared' blob_name = shared_store shared blob_name
      \<or> shared_store shared' blob_name = None"
    using assms(3) by (simp add: rely_confined_def)
  have stays: "\<forall>blob_name \<in> record_relied_blobs (shared_store shared) operation.
      shared_store shared blob_name \<noteq> None \<longrightarrow> shared_store shared' blob_name \<noteq> None"
    using assms(2,5) unfolding rely_history_stays_def by blast
  have assigned: "\<And>snapshot index shard. shard_snapshot_target operation = (snapshot, index, shard)
      \<Longrightarrow> shard_assigned shared snapshot index shard \<Longrightarrow> shard_assigned shared' snapshot index shard"
    using assms(4,5) unfolding rely_markers_def shard_assigned_def by blast
  show ?thesis
  proof (cases operation)
    case (Read_history snapshot index shard previous)
    with assms(1) have ok: "shard_generation_blob_ok (shared_store shared) index shard previous"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Read_history have "shard_assigned shared' snapshot index shard" by simp
    moreover have "shard_generation_blob_ok (shared_store shared') index shard previous"
      using generation_ok_after_rely[OF ok conf] stays Read_history by simp
    ultimately show ?thesis using Read_history by simp
  next
    case (Write_generation snapshot index shard history)
    with assms(1) have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (shared_store shared)"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Write_generation have "shard_assigned shared' snapshot index shard" by simp
    moreover have "stored_data_blobs index shard (listed_files history)
                     \<subseteq> present_blobs (shared_store shared')"
      using present stays Write_generation by (auto simp: present_blobs_def)
    ultimately show ?thesis using Write_generation by simp
  next
    case (Upload_data snapshot index shard new files outstanding)
    from assms(1) Upload_data obtain entries where
      pend: "shard_assigned shared snapshot index shard"
      and content: "shared_store shared (Shard_generation_blob index shard new)
                    = Some (Shard_generation_content entries)"
      and files: "files \<subseteq> listed_files entries"
      and covered: "stored_data_blobs index shard (listed_files entries)
                    \<subseteq> present_blobs (shared_store shared) \<union> Data_blob index shard ` outstanding"
      and absent: "\<forall>uuid \<in> outstanding. shared_store shared (Data_blob index shard uuid) = None"
      by auto
    have children: "blob_children (shared_store shared) (Shard_generation_blob index shard new)
                    = stored_data_blobs index shard (listed_files entries)"
      using content by (simp add: blob_children_def)
    have kept: "shared_store shared' (Shard_generation_blob index shard new)
                  = shared_store shared (Shard_generation_blob index shard new)"
    proof -
      have "shared_store shared' (Shard_generation_blob index shard new)
            = shared_store shared (Shard_generation_blob index shard new)
            \<or> shared_store shared' (Shard_generation_blob index shard new) = None"
        using conf by simp
      moreover have "shared_store shared' (Shard_generation_blob index shard new) \<noteq> None"
        using stays content Upload_data by simp
      ultimately show ?thesis by simp
    qed
    have covered': "stored_data_blobs index shard (listed_files entries)
                    \<subseteq> present_blobs (shared_store shared') \<union> Data_blob index shard ` outstanding"
    proof
      fix blob_name
      assume member: "blob_name \<in> stored_data_blobs index shard (listed_files entries)"
      show "blob_name \<in> present_blobs (shared_store shared') \<union> Data_blob index shard ` outstanding"
      proof (cases "shared_store shared blob_name = None")
        case True
        with member covered show ?thesis by (auto simp: present_blobs_def)
      next
        case False
        with member stays children Upload_data show ?thesis by (auto simp: present_blobs_def)
      qed
    qed
    have absent': "\<forall>uuid \<in> outstanding. shared_store shared' (Data_blob index shard uuid) = None"
    proof
      fix uuid
      assume "uuid \<in> outstanding"
      with absent have "shared_store shared (Data_blob index shard uuid) = None" by blast
      with conf[rule_format, of "Data_blob index shard uuid"]
      show "shared_store shared' (Data_blob index shard uuid) = None" by simp
    qed
    from assigned[OF _ pend] Upload_data have "shard_assigned shared' snapshot index shard" by simp
    with Upload_data kept content files covered' absent'
    show ?thesis by auto
  next
    case (Report_result snapshot index shard new)
    with assms(1) have gen_ok: "shard_generation_blob_ok (shared_store shared) index shard new"
      and snapshot_ok: "shard_snapshot_blob_ok (shared_store shared) index shard snapshot"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Report_result have "shard_assigned shared' snapshot index shard" by simp
    moreover have "shard_generation_blob_ok (shared_store shared') index shard new"
      using generation_ok_after_rely[OF gen_ok conf] stays Report_result by auto
    moreover have "shard_snapshot_blob_ok (shared_store shared') index shard snapshot"
      using snapshot_ok_after_rely[OF snapshot_ok conf] stays Report_result by auto
    ultimately show ?thesis using Report_result by simp
  qed
qed

lemma entries_agree_after_rely:
  assumes "record_entries_agree (shared_store shared) operation"
    and "rely_history_stays records shared shared'" and "rely_confined shared shared'"
    and "records key = Some operation"
  shows "record_entries_agree (shared_store shared') operation"
proof -
  have stays: "\<forall>blob_name \<in> record_relied_blobs (shared_store shared) operation.
      shared_store shared blob_name \<noteq> None \<longrightarrow> shared_store shared' blob_name \<noteq> None"
    using assms(2,4) unfolding rely_history_stays_def by blast
  show ?thesis
  proof (cases operation)
    case (Upload_data snapshot index shard new files outstanding)
    with assms(1) obtain entries where
      content: "shared_store shared (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)"
      and entry: "entries (snapshot_name_of snapshot) = Some files" by auto
    from stays Upload_data content
    have "shared_store shared' (Shard_generation_blob index shard new) \<noteq> None" by simp
    from rely_kept[OF assms(3) _ this] content entry Upload_data
    show ?thesis by auto
  next
    case (Report_result snapshot index shard new)
    with assms(1) obtain entries files where
      content: "shared_store shared (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)"
      and written: "shared_store shared (Shard_snapshot_blob index shard snapshot)
                    = Some (Shard_snapshot_content files)"
      and entry: "entries (snapshot_name_of snapshot) = Some files" by auto
    from stays Report_result content written
    have gen_present: "shared_store shared' (Shard_generation_blob index shard new) \<noteq> None"
      and written_present: "shared_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
      by simp_all
    from rely_kept[OF assms(3) _ gen_present] rely_kept[OF assms(3) _ written_present]
      content written entry Report_result show ?thesis by auto
  qed simp_all
qed

text \<open>
  The environment obligation: every step that satisfies the rely keeps the guarantee, for any such
  step, whatever the other components are. The statement does not need the state to be reachable.
\<close>

lemma shard_guarantee_after_rely:
  assumes "shard_guarantee records shared" and "shard_rely records shared shared'"
  shows "shard_guarantee records shared'"
proof -
  from assms(1) have sound: "\<And>key operation. records key = Some operation
        \<Longrightarrow> shard_record_sound key operation shared"
    by (rule shard_guarantee_sound)
  from assms(1) have owned: "pending_snapshot_blobs_owned records shared"
    and uuids: "shard_blobs_uuids_used shared"
    and no_overwrite: "\<not> shared_overwritten shared"
    by (simp_all add: shard_guarantee_def)
  from assms(2) have history: "rely_history_stays records shared shared'"
    and confined: "rely_confined shared shared'"
    and markers: "rely_markers records shared shared'"
    and fresh: "rely_fresh shared shared'"
    by (simp_all add: shard_rely_def)
  have sound': "\<And>key operation. records key = Some operation
        \<Longrightarrow> shard_record_sound key operation shared'"
  proof -
    fix key operation
    assume key: "records key = Some operation"
    from sound[OF key] have own: "shard_record_own_shard key operation"
      and position: "shard_position_ok shared operation"
      and entries: "record_entries_agree (shared_store shared) operation"
      and chosen: "shard_chosen_uuids operation \<subseteq> shared_used_uuids shared"
      by (simp_all add: shard_record_sound_def)
    from fresh chosen have "shard_chosen_uuids operation \<subseteq> shared_used_uuids shared'"
      by (auto simp: rely_fresh_def)
    with own position_after_rely[OF position history confined markers key]
      entries_agree_after_rely[OF entries history confined key]
    show "shard_record_sound key operation shared'" by (simp add: shard_record_sound_def)
  qed
  have owned': "pending_snapshot_blobs_owned records shared'"
    unfolding pending_snapshot_blobs_owned_def
  proof (intro allI impI)
    fix snapshot index shard previous
    assume marker': "Init_marker snapshot index shard previous \<in> shared_markers shared'"
      and present': "shared_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    show "\<exists>operation. records (index, shard) = Some operation
                      \<and> shard_snapshot_target operation = (snapshot, index, shard)
                      \<and> shard_snapshot_written operation"
    proof (cases "Init_marker snapshot index shard previous \<in> shared_markers shared")
      case True
      moreover from rely_kept[OF confined _ present'] present'
      have "shared_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None" by simp
      ultimately show ?thesis
        using owned unfolding pending_snapshot_blobs_owned_def by blast
    next
      case False
      with markers marker' have "shared_store shared' (Shard_snapshot_blob index shard snapshot) = None"
        unfolding rely_markers_def by blast
      with present' show ?thesis by simp
    qed
  qed
  have generations': "pending_generations_ok shared'"
    using markers unfolding pending_generations_ok_def rely_markers_def by blast
  have uuids': "shard_blobs_uuids_used shared'"
    unfolding shard_blobs_uuids_used_def
  proof (intro allI impI)
    fix blob_name uuid
    assume present': "shared_store shared' blob_name \<noteq> None"
      and shard: "blob_shard blob_name \<noteq> None" and named: "blob_uuid blob_name = Some uuid"
    from rely_kept[OF confined shard present'] present'
    have "shared_store shared blob_name \<noteq> None" by simp
    with uuids shard named have "uuid \<in> shared_used_uuids shared"
      by (auto simp: shard_blobs_uuids_used_def)
    with fresh show "uuid \<in> shared_used_uuids shared'" by (auto simp: rely_fresh_def)
  qed
  from fresh no_overwrite have "\<not> shared_overwritten shared'" by (auto simp: rely_fresh_def)
  with sound' owned' generations' uuids' show ?thesis by (auto simp: shard_guarantee_def)
qed

end
