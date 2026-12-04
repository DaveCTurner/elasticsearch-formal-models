theory Shard_Snapshotter_Contract
  imports Contract_Events Boundary_Events Repository_Data_Cleanup Repository_Ghosts
begin

section \<open>The shard snapshotter as a component: state, rules, rely and guarantee\<close>

text \<open>
  The shard snapshotter (SH, @{text "doc/contracts/shard-snapshotter.md"}) is a component with its
  own state types and its own rules. It imports only data-level theories: the blob container, the
  repository data and the boundary events.

  The local state is the data node's shard snapshots in flight (@{text shard_records}). The shared
  state (@{text shard_shared}) is the footprint of the rules: the blob store, the @{text INIT}
  statuses the master has published for this data node, the UUID ghost and the overwrite ghost.
  Nothing else is read or written. The status comes in as a boundary event
  (@{const Init_shard_snapshot_status}): a status in the shared set is a shard assigned to this data node, and the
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

  The last two positions also hold the history that the shard snapshot read (the entries of the
  previous generation blob), a ghost: the Java does not keep it, the proofs use it to say that the
  new generation blob is the history with one entry added (SH-G6).

  The clone of a shard (@{text "BlobStoreRepository.cloneShardSnapshot"}) is a shard snapshot that
  writes no data blob and writes the shard-level blob first. It has two more positions, both holding
  the history and the files of the snapshot it copies:

  \<^item> @{text Clone_write_snapshot}: has read the history and the source's shard-level blob, about to
    write the target's shard-level @{text "snap-"} blob;
  \<^item> @{text Clone_write_generation}: has written it, about to write the new generation blob. The
    next position is @{text Report_result}.
\<close>

datatype shard_snapshot =
    Read_history snapshot_id index_id shard_id uuid
  | Write_generation snapshot_id index_id shard_id shard_snapshot_files
  | Upload_data snapshot_id index_id shard_id uuid "data_file set" "uuid set" shard_snapshot_files
  | Report_result snapshot_id index_id shard_id uuid shard_snapshot_files
  | Clone_write_snapshot snapshot_id index_id shard_id shard_snapshot_files "data_file set"
  | Clone_write_generation snapshot_id index_id shard_id shard_snapshot_files "data_file set"

type_synonym shard_records = "index_id \<times> shard_id \<Rightarrow> shard_snapshot option"

primrec shard_position_target :: "shard_snapshot \<Rightarrow> snapshot_id \<times> index_id \<times> shard_id"
  where "shard_position_target (Read_history snapshot index shard previous) = (snapshot, index, shard)"
  | "shard_position_target (Write_generation snapshot index shard history) = (snapshot, index, shard)"
  | "shard_position_target (Upload_data snapshot index shard new files outstanding history) =
    (snapshot, index, shard)"
  | "shard_position_target (Report_result snapshot index shard new history) = (snapshot, index, shard)"
  | "shard_position_target (Clone_write_snapshot snapshot index shard history files) = (snapshot, index, shard)"
  | "shard_position_target (Clone_write_generation snapshot index shard history files) = (snapshot, index, shard)"

text \<open>Positions after the shard-level @{text "snap-"} blob has been written.\<close>

primrec shard_position_written :: "shard_snapshot \<Rightarrow> bool"
  where "shard_position_written (Read_history snapshot index shard previous) = False"
  | "shard_position_written (Write_generation snapshot index shard history) = False"
  | "shard_position_written (Upload_data snapshot index shard new files outstanding history) = False"
  | "shard_position_written (Report_result snapshot index shard new history) = True"
  | "shard_position_written (Clone_write_snapshot snapshot index shard history files) = False"
  | "shard_position_written (Clone_write_generation snapshot index shard history files) = True"

text \<open>
  The position at which @{text snapshotShard} begins, given the generation the status supplied. A
  shard with no previous generation reads nothing: it begins at the write of the new generation
  blob with an empty history.
\<close>

primrec shard_start_position ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_generation \<Rightarrow> shard_snapshot"
  where "shard_start_position snapshot index shard New_shard_generation
         = Write_generation snapshot index shard Map.empty"
  | "shard_start_position snapshot index shard (Shard_generation uuid)
     = Read_history snapshot index shard uuid"

lemma shard_start_position_target:
  "shard_position_target (shard_start_position snapshot index shard previous)
    = (snapshot, index, shard)"
  by (cases previous) simp_all

text \<open>The UUIDs the data node has chosen and not yet written a blob for, or still names.\<close>

primrec shard_position_uuids :: "shard_snapshot \<Rightarrow> uuid set"
  where "shard_position_uuids (Read_history snapshot index shard previous) = {}"
  | "shard_position_uuids (Write_generation snapshot index shard history) = {}"
  | "shard_position_uuids (Upload_data snapshot index shard new files outstanding history) =
    insert new outstanding"
  | "shard_position_uuids (Report_result snapshot index shard new history) = {new}"
  | "shard_position_uuids (Clone_write_snapshot snapshot index shard history files) = {}"
  | "shard_position_uuids (Clone_write_generation snapshot index shard history files) = {}"

text \<open>
  The blobs a record names directly: the shard-level @{text "snap-"} blob it will write, the new
  generation blob once it has chosen it, and the data blobs it has still to upload. Each is in the
  container of the record's own shard.
\<close>

primrec shard_position_blobs :: "shard_snapshot \<Rightarrow> blob_name set"
  where "shard_position_blobs (Read_history snapshot index shard previous) =
    {Shard_snapshot_blob index shard snapshot}"
  | "shard_position_blobs (Write_generation snapshot index shard history) =
    {Shard_snapshot_blob index shard snapshot}"
  | "shard_position_blobs (Upload_data snapshot index shard new files outstanding history) =
    {Shard_snapshot_blob index shard snapshot, Shard_generation_blob index shard new}
    \<union> Data_blob index shard ` outstanding"
  | "shard_position_blobs (Report_result snapshot index shard new history) =
    {Shard_snapshot_blob index shard snapshot, Shard_generation_blob index shard new}"
  | "shard_position_blobs (Clone_write_snapshot snapshot index shard history files) =
    {Shard_snapshot_blob index shard snapshot}"
  | "shard_position_blobs (Clone_write_generation snapshot index shard history files) =
    {Shard_snapshot_blob index shard snapshot}"

definition shard_record_matches_key :: "index_id \<times> shard_id \<Rightarrow> shard_snapshot \<Rightarrow> bool"
  where "shard_record_matches_key key operation =
    (\<forall>blob_name \<in> shard_position_blobs operation. blob_shard blob_name = Some key)"

lemma shard_record_matches_key_target:
  "shard_position_target operation = (snapshot, index, shard)
    \<Longrightarrow> shard_record_matches_key (index, shard) operation"
  by (cases operation) (auto simp: shard_record_matches_key_def)

lemma shard_record_matches_key_key:
  "shard_record_matches_key key operation \<Longrightarrow> shard_position_target operation = (snapshot, index, shard)
    \<Longrightarrow> key = (index, shard)"
  by (cases operation) (auto simp: shard_record_matches_key_def)

text \<open>
  The shared state of the shard snapshotter. @{text shard_snapshot_statuses} holds the @{const Init_shard_snapshot_status}s
  assigned to this data node: the master adds them and the data node's report removes the status
  of the shard it answers. @{text chosen_uuids} and @{text overwrote_blob} (from @{text repository_ghosts}) are the ghosts
  the rules read and write (the supply of fresh UUIDs, and whether a write replaced a blob).
\<close>

record shard_shared = repository_ghosts +
  shard_store :: repository_blob_store
  shard_snapshot_statuses :: "data_node_status set"

primrec snapshot_status_target :: "data_node_status \<Rightarrow> snapshot_id \<times> index_id \<times> shard_id"
  where "snapshot_status_target (Init_shard_snapshot_status snapshot index shard generation) = (snapshot, index, shard)"
  | "snapshot_status_target (Abort_shard_snapshot_status snapshot index shard) = (snapshot, index, shard)"
  | "snapshot_status_target (Clone_shard_status snapshot source index shard) = (snapshot, index, shard)"

text \<open>The shard is assigned to this data node, with some previous generation.\<close>

definition shard_assigned :: "shard_shared \<Rightarrow> snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> bool"
  where "shard_assigned shared snapshot index shard =
    (\<exists>previous. Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared)"

subsection \<open>The rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a blob-store call is
  one step, local computation merges into the neighbouring effect, and the failure of a blob
  effect ends the shard snapshot (@{text fail_shard_snapshot}). The rules relate the records and the shared state before and after.
\<close>

text \<open>
  @{text SnapshotShardsService.startNewShards} (@{text "SnapshotShardsService.java:668-675"}): the
  data node finds a shard assigned to it by an @{text INIT} status and calls @{text snapshotShard}
  with the generation the status carries. A shard is started once: its status leaves the shared
  set only when the data node reports.
\<close>

definition start_shard_snapshot ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "start_shard_snapshot records shared records' shared' =
    (\<exists>snapshot index shard previous.
       records (index, shard) = None
       \<and> Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared
       \<and> (\<forall>source. Clone_shard_status snapshot source index shard \<notin> shard_snapshot_statuses shared)
       \<and> records' = records((index, shard) \<mapsto> shard_start_position snapshot index shard previous)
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
           read_blob (Shard_generation_blob index shard previous) (shard_store shared)
       \<and> records' = records((index, shard) \<mapsto> Write_generation snapshot index shard history)
       \<and> shared' = shared\<lparr>shard_store := repository_store'\<rparr>)"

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
  name (a duplicate snapshot name), and so does the rule: it has no step then. The new position keeps the history, a ghost (SH-G6).
  Only stored new files are uploaded, so only they are outstanding.
\<close>

definition write_generation_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "write_generation_blob records shared records' shared' =
    (\<exists>snapshot index shard history new_generation reused new_files repository_store'.
       records (index, shard) = Some (Write_generation snapshot index shard history)
       \<and> history (snapshot_name_of snapshot) = None
       \<and> reused \<subseteq> listed_files history
       \<and> new_generation \<notin> chosen_uuids shared
       \<and> data_file_uuid ` new_files \<inter> chosen_uuids shared = {}
       \<and> new_generation \<notin> data_file_uuid ` new_files
       \<and> (Write_succeeded, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob index shard new_generation)
               (Shard_generation_content
                  (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files)))
               (shard_store shared)
       \<and> records' = records((index, shard) \<mapsto> Upload_data
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 (reused \<union> new_files)
                                                 {uuid. Stored_file uuid \<in> new_files}
                                                 history)
       \<and> shared' = shared\<lparr>
         shard_store    := repository_store',
         chosen_uuids   := chosen_uuids shared
                                \<union> insert new_generation (data_file_uuid ` new_files),
         overwrote_blob := (overwrote_blob shared
                            \<or> shard_store shared (Shard_generation_blob index shard new_generation) \<noteq> None)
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
    (\<exists>snapshot index shard new_generation files outstanding history uuid repository_store'.
       records (index, shard) = Some (Upload_data
                                          snapshot
                                          index
                                          shard
                                          new_generation
                                          files
                                          outstanding
                                          history)
       \<and> uuid \<in> outstanding
       \<and> (Write_succeeded, repository_store') \<in>
           write_blob False (Data_blob index shard uuid) Data_content (shard_store shared)
       \<and> records' = records((index, shard) \<mapsto> Upload_data
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 files
                                                 (outstanding - {uuid})
                                                 history)
       \<and> shared' = shared\<lparr>
         shard_store    := repository_store',
         overwrote_blob := (overwrote_blob shared
                            \<or> shard_store shared (Data_blob index shard uuid) \<noteq> None)
       \<rparr>)"

text \<open>
  The shard-level @{text "snap-<snapshot uuid>.dat"} blob (@{text "BlobStoreRepository.java:3799"}),
  written on the thread that finished the last upload, so once every data blob is written. It
  lists all the data files of this snapshot, the reused ones and the new ones.
\<close>

definition write_shard_level_snapshot_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "write_shard_level_snapshot_blob records shared records' shared' =
    (\<exists>snapshot index shard new_generation files history repository_store'.
       records (index, shard) = Some (Upload_data
                                          snapshot
                                          index
                                          shard
                                          new_generation
                                          files
                                          {}
                                          history)
       \<and> (Write_succeeded, repository_store') \<in>
           write_blob
               False
               (Shard_snapshot_blob index shard snapshot)
               (Shard_snapshot_content files)
               (shard_store shared)
       \<and> records' = records((index, shard) \<mapsto> Report_result
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 history)
       \<and> shared' = shared\<lparr>
         shard_store    := repository_store',
         overwrote_blob := (overwrote_blob shared
                            \<or> shard_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None)
       \<rparr>)"

text \<open>
  The start of the clone of a shard (@{text SnapshotsService.runReadyShardClone} and the first part of
  @{text "BlobStoreRepository.cloneShardSnapshot"}, @{text "BlobStoreRepository.java:652-736"}). The
  master finds a shard of a clone entry started (the @{text INIT} status with its @{const Clone_shard_status}
  companion), reads the shard generation blob the status names, the history, finds the source's entry in
  it, and reads the source's shard-level blob (@{text loadShardSnapshot}). The two reads are one step:
  nothing removes either while the entry of the clone exists (the source cannot be deleted, SIP-G7), and
  the removal of one of them by the environment would only make the clone fail, which the abandonment
  covers at every position. The start has no record and a read that finds nothing has no step: the
  clone of that shard fails, a status answered with no blob effect (@{text abandon_shard_snapshot}).
  The Java also fails when the target is already in the history, or returns the existing generation
  when the entry is the same (the retry of a clone whose generation blob landed: unreachable when the
  generation is a UUID, which the history of the status's generation cannot name). The file list of the
  source's shard-level blob is the entry of the source in the history (SH-G1: a shard-level blob lists
  what the generation blob lists for the snapshot); the Java takes the history's entry for the new
  generation blob and the blob's list for the target's shard-level blob, and the rule requires the two to
  be the same, which is what the Java relies on.
\<close>

definition start_shard_clone ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "start_shard_clone records shared records' shared' =
    (\<exists>snapshot source index shard previous history files store_after_history store_after_source.
       records (index, shard) = None
       \<and> Init_shard_snapshot_status snapshot index shard (Shard_generation previous)
           \<in> shard_snapshot_statuses shared
       \<and> Clone_shard_status snapshot source index shard \<in> shard_snapshot_statuses shared
       \<and> (Blob_content (Shard_generation_content history), store_after_history) \<in>
           read_blob (Shard_generation_blob index shard previous) (shard_store shared)
       \<and> history (snapshot_name_of source) = Some files
       \<and> history (snapshot_name_of snapshot) = None
       \<and> (Blob_content (Shard_snapshot_content files), store_after_source) \<in>
           read_blob (Shard_snapshot_blob index shard source) store_after_history
       \<and> records' = records((index, shard) \<mapsto> Clone_write_snapshot snapshot index shard history files)
       \<and> shared' = shared\<lparr>shard_store := store_after_source\<rparr>)"

lemma start_shard_clone_shared:
  assumes "start_shard_clone records shared records' shared'"
  shows "shared' = shared"
proof -
  from assms obtain index shard previous history files source store_after_history store_after_source where
    "shared' = shared\<lparr>shard_store := store_after_source\<rparr>"
    and "(Blob_content (Shard_generation_content history), store_after_history) \<in>
           read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    and "(Blob_content (Shard_snapshot_content files), store_after_source) \<in>
           read_blob (Shard_snapshot_blob index shard source) store_after_history"
    unfolding start_shard_clone_def by blast
  then show ?thesis using read_blob_store by (metis shard_shared.surjective shard_shared.update_convs(1))
qed

text \<open>
  The write of the target's shard-level @{text "snap-<target uuid>.dat"} blob (@{text "BlobStoreRepository.java:737-742"}),
  the source's blob with the target's name: the same file list, and no data blob is written. It comes
  BEFORE the new generation blob.
\<close>

definition write_clone_snapshot_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "write_clone_snapshot_blob records shared records' shared' =
    (\<exists>snapshot index shard history files repository_store'.
       records (index, shard) = Some (Clone_write_snapshot snapshot index shard history files)
       \<and> (Write_succeeded, repository_store') \<in>
           write_blob
               False
               (Shard_snapshot_blob index shard snapshot)
               (Shard_snapshot_content files)
               (shard_store shared)
       \<and> records' = records((index, shard) \<mapsto> Clone_write_generation
                                                 snapshot
                                                 index
                                                 shard
                                                 history
                                                 files)
       \<and> shared' = shared\<lparr>
         shard_store    := repository_store',
         overwrote_blob := (overwrote_blob shared
                            \<or> shard_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None)
       \<rparr>)"

text \<open>
  The write of the new generation blob @{text "index-<new generation>"} (@{text "BlobStoreRepository.java:744-745"}):
  the history with the target's entry, which lists the source's files (@{text withClone}). The new generation
  is a fresh UUID. The clone's result is the new generation, reported as for a shard snapshot.
\<close>

definition write_clone_generation_blob ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "write_clone_generation_blob records shared records' shared' =
    (\<exists>snapshot index shard history files new_generation repository_store'.
       records (index, shard) = Some (Clone_write_generation snapshot index shard history files)
       \<and> new_generation \<notin> chosen_uuids shared
       \<and> (Write_succeeded, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob index shard new_generation)
               (Shard_generation_content (with_added_snapshot
                                              history
                                              (snapshot_name_of snapshot)
                                              files))
               (shard_store shared)
       \<and> records' = records((index, shard) \<mapsto> Report_result
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 history)
       \<and> shared' = shared\<lparr>
         shard_store    := repository_store',
         chosen_uuids   := insert new_generation (chosen_uuids shared),
         overwrote_blob := (overwrote_blob shared
                            \<or> shard_store shared (Shard_generation_blob index shard new_generation) \<noteq> None)
       \<rparr>)"

text \<open>
  @{text SnapshotShardsService.notifySuccessfulSnapshotShard}
  (@{text "SnapshotShardsService.java:836-848"}): the data node reports the new generation to the
  master and its operation ends. It is the event @{const Shard_snapshot_result}, shared with the
  snapshots-in-progress machine. The data node's own side removes the record and answers the
  status (the shard is no longer assigned to it). The report writes no blob.
\<close>

definition report_shard_result ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "report_shard_result snapshot index shard new records shared records' shared' =
    ((\<exists>history. records (index, shard) = Some (Report_result snapshot index shard new history))
     \<and> records' = records((index, shard) := None)
     \<and> shared' = shared\<lparr>shard_snapshot_statuses := {status \<in> shard_snapshot_statuses
                                                                 shared.
                                                                 snapshot_status_target
                                                                 status \<noteq> (snapshot, index, shard)}\<rparr>)"

text \<open>
  The data node's side of a report ends the shard snapshot: the record is removed and the status
  the master assigned is answered, so the shard is no longer assigned to this data node.
\<close>

definition answer_shard_status :: "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_shared \<Rightarrow> shard_shared"
  where "answer_shard_status snapshot index shard shared =
    shared\<lparr>shard_snapshot_statuses := {status \<in> shard_snapshot_statuses
                                                    shared.
                                                    snapshot_status_target
                                                    status \<noteq> (snapshot, index, shard)}\<rparr>"

text \<open>
  SH-G3, the failure of a shard snapshot (@{text SnapshotShardsService.snapshot}, the listener's
  @{text onFailure}, and @{text notifyUnsuccessfulSnapshotShard}, @{text "SnapshotShardsService.java:592-615"}).
  Any blob effect of @{text snapshotShard} may fail: the read of the previous generation blob, the
  write of the new generation blob, the upload of a data blob, the write of the shard-level
  @{text "snap-"} blob. The shard snapshot then ends with the failure report. It records no
  generation: the blobs it wrote stay in the store as orphans, and a write that failed may have left
  its blob, complete or partial (JAVA-4), or none. The uploads run concurrently, so the other
  uploads of the failed shard snapshot are abandoned with the record (their blobs, if any, are
  orphans too). A failed write that chooses a UUID uses it up.
\<close>

definition fail_read_history ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "fail_read_history snapshot index shard records shared records' shared' =
    ((\<exists>previous. records (index, shard) = Some (Read_history snapshot index shard previous))
     \<and> records' = records((index, shard) := None)
     \<and> shared' = answer_shard_status snapshot index shard shared)"

definition fail_write_generation ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "fail_write_generation snapshot index shard records shared records' shared' =
    (\<exists>history new_generation reused new_files repository_store'.
       records (index, shard) = Some (Write_generation snapshot index shard history)
       \<and> history (snapshot_name_of snapshot) = None
       \<and> reused \<subseteq> listed_files history
       \<and> new_generation \<notin> chosen_uuids shared
       \<and> data_file_uuid ` new_files \<inter> chosen_uuids shared = {}
       \<and> new_generation \<notin> data_file_uuid ` new_files
       \<and> (Write_failed, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob index shard new_generation)
               (Shard_generation_content
                  (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files)))
               (shard_store shared)
       \<and> records' = records((index, shard) := None)
       \<and> shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         chosen_uuids   := chosen_uuids shared
                                                \<union> insert new_generation (data_file_uuid ` new_files),
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_generation_blob
                                                                      index
                                                                      shard
                                                                      new_generation) \<noteq> None)
                       \<rparr>))"

definition fail_upload_data ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "fail_upload_data snapshot index shard records shared records' shared' =
    (\<exists>new_generation files outstanding history uuid repository_store'.
       records (index, shard) = Some (Upload_data
                                          snapshot
                                          index
                                          shard
                                          new_generation
                                          files
                                          outstanding
                                          history)
       \<and> uuid \<in> outstanding
       \<and> (Write_failed, repository_store') \<in>
           write_blob False (Data_blob index shard uuid) Data_content (shard_store shared)
       \<and> records' = records((index, shard) := None)
       \<and> shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Data_blob index shard uuid) \<noteq> None)
                       \<rparr>))"

definition fail_write_shard_level_snapshot_blob ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "fail_write_shard_level_snapshot_blob snapshot index shard records shared records' shared' =
    (\<exists>new_generation files history repository_store'.
       records (index, shard) = Some (Upload_data
                                          snapshot
                                          index
                                          shard
                                          new_generation
                                          files
                                          {}
                                          history)
       \<and> (Write_failed, repository_store') \<in>
           write_blob
               False
               (Shard_snapshot_blob index shard snapshot)
               (Shard_snapshot_content files)
               (shard_store shared)
       \<and> records' = records((index, shard) := None)
       \<and> shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_snapshot_blob
                                                                      index
                                                                      shard
                                                                      snapshot) \<noteq> None)
                       \<rparr>))"

definition fail_write_clone_snapshot_blob ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "fail_write_clone_snapshot_blob snapshot index shard records shared records' shared' =
    (\<exists>history files repository_store'.
       records (index, shard) = Some (Clone_write_snapshot snapshot index shard history files)
       \<and> (Write_failed, repository_store') \<in>
           write_blob
               False
               (Shard_snapshot_blob index shard snapshot)
               (Shard_snapshot_content files)
               (shard_store shared)
       \<and> records' = records((index, shard) := None)
       \<and> shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_snapshot_blob
                                                                      index
                                                                      shard
                                                                      snapshot) \<noteq> None)
                       \<rparr>))"

definition fail_write_clone_generation_blob ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "fail_write_clone_generation_blob snapshot index shard records shared records' shared' =
    (\<exists>history files new_generation repository_store'.
       records (index, shard) = Some (Clone_write_generation snapshot index shard history files)
       \<and> new_generation \<notin> chosen_uuids shared
       \<and> (Write_failed, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob index shard new_generation)
               (Shard_generation_content (with_added_snapshot
                                              history
                                              (snapshot_name_of snapshot)
                                              files))
               (shard_store shared)
       \<and> records' = records((index, shard) := None)
       \<and> shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         chosen_uuids   := insert new_generation (chosen_uuids shared),
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_generation_blob
                                                                      index
                                                                      shard
                                                                      new_generation) \<noteq> None)
                       \<rparr>))"

text \<open>
  The departure of the data node (@{text SnapshotsServiceUtils.processWaitingShardsAndRemovedNodes}: the
  master finds the node of a non-completed shard gone and fails the shard, "node left the cluster during
  snapshot"). The data node's shard snapshot, wherever it is, is no longer the master's: its record ends
  without a blob effect and its published status is answered. The node, if it still runs (a zombie data
  node), may go on writing blobs; the blobs of the ended record stay as orphans, and nothing names them,
  because the report that would is rejected (the master's status is completed). A shard whose status the
  node has not picked up yet has no record, and the abandonment changes only the published status.

  The same step is the pause of a shard whose node is shutting down
  (@{text SnapshotShardsService.pauseShardSnapshots}, @{text notifyUnsuccessfulSnapshotShard} with
  @{text PAUSED_FOR_NODE_REMOVAL}): the local record ends with no blob effect and a node that reported the
  pause never reports that shard snapshot's success. The master's entry keeps the active status (the
  distinct @{text PAUSED_FOR_NODE_REMOVAL} status is not represented) and the resume on the new primary is the master
  publishing the status again with the same generation, after which a record starts from it.
\<close>

definition abandon_shard_snapshot ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "abandon_shard_snapshot snapshot index shard records shared records' shared' =
    ((\<forall>operation. records (index, shard) = Some operation
        \<longrightarrow> shard_position_target operation = (snapshot, index, shard))
     \<and> records' = records((index, shard) := None)
     \<and> shared' = answer_shard_status snapshot index shard shared)"

definition fail_shard_snapshot ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow>
    shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "fail_shard_snapshot snapshot index shard records shared records' shared' =
    (fail_read_history snapshot index shard records shared records' shared'
     \<or> fail_write_generation snapshot index shard records shared records' shared'
     \<or> fail_upload_data snapshot index shard records shared records' shared'
     \<or> fail_write_shard_level_snapshot_blob snapshot index shard records shared records' shared'
     \<or> fail_write_clone_snapshot_blob snapshot index shard records shared records' shared'
     \<or> fail_write_clone_generation_blob snapshot index shard records shared records' shared'
     \<or> abandon_shard_snapshot snapshot index shard records shared records' shared')"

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
         \<or> write_shard_level_snapshot_blob records shared records' shared'
         \<or> start_shard_clone records shared records' shared'
         \<or> write_clone_snapshot_blob records shared records' shared'
         \<or> write_clone_generation_blob records shared records' shared'))
     \<or> (\<exists>snapshot index shard new.
          event = Some (Shard_snapshot_result
                            snapshot
                            index
                            shard
                            (Shard_snapshot_success (Shard_generation new)))
          \<and> report_shard_result snapshot index shard new records shared records' shared')
     \<or> (\<exists>snapshot index shard.
          event = Some (Shard_snapshot_result snapshot index shard Shard_snapshot_failure)
          \<and> fail_shard_snapshot snapshot index shard records shared records' shared'))"

definition shard_initial :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_initial records shared =
    (records = Map.empty
     \<and> shard_store shared = Map.empty
     \<and> shard_snapshot_statuses shared = {}
     \<and> chosen_uuids shared = {}
     \<and> \<not> overwrote_blob shared)"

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
  | "record_relied_blobs store (Upload_data snapshot index shard new files outstanding history) =
    insert (Shard_generation_blob index shard new)
      (blob_children store (Shard_generation_blob index shard new))"
  | "record_relied_blobs store (Report_result snapshot index shard new history) =
    {Shard_generation_blob index shard new, Shard_snapshot_blob index shard snapshot}
    \<union> blob_children store (Shard_generation_blob index shard new)
    \<union> blob_children store (Shard_snapshot_blob index shard snapshot)"
  | "record_relied_blobs store (Clone_write_snapshot snapshot index shard history files)
     = stored_data_blobs index shard (listed_files history)"
  | "record_relied_blobs store (Clone_write_generation snapshot index shard history files) =
    insert (Shard_snapshot_blob index shard snapshot)
      (stored_data_blobs index shard (listed_files history)
       \<union> blob_children store (Shard_snapshot_blob index shard snapshot))"

text \<open>
  SH-R1 (history stays): the environment does not remove a blob that a record relies on, from the
  start of the shard snapshot until its result is accepted, which removes the record.
\<close>

definition rely_shard_history_stays :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_shard_history_stays records shared shared' =
    (\<forall>key operation. records key = Some operation \<longrightarrow>
       (\<forall>blob_name \<in> record_relied_blobs (shard_store shared) operation.
          shard_store shared blob_name \<noteq> None \<longrightarrow> shard_store shared' blob_name \<noteq> None))"

text \<open>
  The blobs of a record whose content the footprint reads: the shard generation blob and the shard
  snapshot blob the record relies on, from which the data blobs it lists are found.
\<close>

primrec record_read_blobs :: "shard_snapshot \<Rightarrow> blob_name set"
  where "record_read_blobs (Read_history snapshot index shard previous) =
    {Shard_generation_blob index shard previous}"
  | "record_read_blobs (Write_generation snapshot index shard history) = {}"
  | "record_read_blobs (Upload_data snapshot index shard new files outstanding history) =
    {Shard_generation_blob index shard new}"
  | "record_read_blobs (Report_result snapshot index shard new history) =
    {Shard_generation_blob index shard new, Shard_snapshot_blob index shard snapshot}"
  | "record_read_blobs (Clone_write_snapshot snapshot index shard history files) = {}"
  | "record_read_blobs (Clone_write_generation snapshot index shard history files) =
    {Shard_snapshot_blob index shard snapshot}"

text \<open>
  SH-R3 for the blobs, and SH-G2 and SH-G4 seen from outside: the environment does not write a
  snapshot blob or a data blob inside a shard container, and does not write over any blob there.
  It may remove a blob (a cleanup of old shard generation blobs), and what stays has its content.
  The one thing it may add is a shard generation blob of a fresh UUID (the delete rewrites the
  generation of a shard it removes snapshots from), never a blob that a record reads, and the UUID
  is then used. The shard snapshots of every shard are the data node's records, so the writes of
  other shard snapshots are local steps and not the environment's.
\<close>

definition rely_shard_confined ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_shard_confined records shared shared' =
    (\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
       shard_store shared' blob_name = shard_store shared blob_name
       \<or> shard_store shared' blob_name = None
       \<or> (shard_store shared blob_name = None
          \<and> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                \<and> uuid \<in> chosen_uuids shared')
          \<and> (\<forall>key operation. records key = Some operation
               \<longrightarrow> blob_name \<notin> record_read_blobs operation)))"

text \<open>
  What the environment does to the statuses (SH-R2, SH-R3 and the hand-over of SIP-G2). A status
  that is new names a shard whose snapshot has written no shard-level blob there (the id is fresh).
  The status of a shard with a record stays until the record reports, which removes it. Every
  status names a previous generation whose blob is intact.
\<close>

definition rely_shard_snapshot_statuses :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_shard_snapshot_statuses records shared shared' =
    ((\<forall>snapshot index shard previous.
        Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared'
        \<longrightarrow> Init_shard_snapshot_status snapshot index shard previous \<notin> shard_snapshot_statuses shared
        \<longrightarrow> shard_store shared' (Shard_snapshot_blob index shard snapshot) = None)
     \<and> (\<forall>key operation snapshot index shard previous.
          records key = Some operation \<longrightarrow> shard_position_target operation = (snapshot, index, shard)
          \<longrightarrow> Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared
          \<longrightarrow> Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared')
     \<and> (\<forall>snapshot index shard uuid.
          Init_shard_snapshot_status snapshot index shard (Shard_generation uuid) \<in> shard_snapshot_statuses shared'
          \<longrightarrow> shard_generation_blob_ok (shard_store shared') index shard uuid))"

text \<open>
  SH-R5 (UUID freshness): the supply of used UUIDs only grows, and the environment does not
  overwrite a blob (the overwrite ghost stays false).
\<close>

definition rely_shard_fresh :: "shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_shard_fresh shared shared' =
    (chosen_uuids shared \<subseteq> chosen_uuids shared'
     \<and> (overwrote_blob shared' \<longrightarrow> overwrote_blob shared))"

definition shard_rely :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_rely records shared shared' =
    (rely_shard_history_stays records shared shared'
     \<and> rely_shard_confined records shared shared'
     \<and> rely_shard_snapshot_statuses records shared shared'
     \<and> rely_shard_fresh shared shared')"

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
       Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared
       \<longrightarrow> shard_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None
       \<longrightarrow> (\<exists>operation. records (index, shard) = Some operation
                      \<and> shard_position_target operation = (snapshot, index, shard)
                      \<and> shard_position_written operation))"

text \<open>A status names a previous generation whose blob and data are present.\<close>

definition pending_generations_ok :: "shard_shared \<Rightarrow> bool"
  where "pending_generations_ok shared =
    (\<forall>snapshot index shard uuid.
       Init_shard_snapshot_status snapshot index shard (Shard_generation uuid) \<in> shard_snapshot_statuses shared
       \<longrightarrow> shard_generation_blob_ok (shard_store shared) index shard uuid)"

text \<open>Every blob in a shard container with a UUID in its name has a used UUID.\<close>

definition shard_blobs_uuids_used :: "shard_shared \<Rightarrow> bool"
  where "shard_blobs_uuids_used shared =
    (\<forall>blob_name uuid. shard_store shared blob_name \<noteq> None \<longrightarrow> blob_shard blob_name \<noteq> None
       \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared)"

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
     \<and> shard_generation_blob_ok (shard_store shared) index shard previous)"
  | "shard_position_ok shared (Write_generation snapshot index shard history) =
    (shard_assigned shared snapshot index shard
     \<and> stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared))"
  | "shard_position_ok shared (Upload_data snapshot index shard new files outstanding history) =
    (shard_assigned shared snapshot index shard
     \<and> (\<exists>entries. shard_store shared (Shard_generation_blob index shard new)
                 = Some (Shard_generation_content entries)
                  \<and> files \<subseteq> listed_files entries
                  \<and> stored_data_blobs index shard (listed_files entries)
                    \<subseteq> present_blobs (shard_store shared) \<union> Data_blob index shard ` outstanding)
     \<and> (\<forall>uuid \<in> outstanding. shard_store shared (Data_blob index shard uuid) = None))"
  | "shard_position_ok shared (Report_result snapshot index shard new history) =
    (shard_assigned shared snapshot index shard
     \<and> shard_generation_blob_ok (shard_store shared) index shard new
     \<and> shard_snapshot_blob_ok (shard_store shared) index shard snapshot)"
  | "shard_position_ok shared (Clone_write_snapshot snapshot index shard history files) =
    (shard_assigned shared snapshot index shard
     \<and> stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared))"
  | "shard_position_ok shared (Clone_write_generation snapshot index shard history files) =
    (shard_assigned shared snapshot index shard
     \<and> stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared)
     \<and> shard_snapshot_blob_ok (shard_store shared) index shard snapshot)"

text \<open>
  Where a record has written the generation blob (position @{const Upload_data}), the blob has
  the entry of the snapshot's name with the record's files. Where it has written the shard-level
  blob too (position @{const Report_result}), that entry is the set of files the shard-level blob
  lists. SH-G6, the history half of SH-G1: from the generation blob written, the blob is exactly
  the history that the record read with that one entry added, and the history had no entry of the
  name.
\<close>

primrec record_entries_agree :: "repository_blob_store \<Rightarrow> shard_snapshot \<Rightarrow> bool"
  where "record_entries_agree store (Read_history snapshot index shard previous) = True"
  | "record_entries_agree store (Write_generation snapshot index shard history) = True"
  | "record_entries_agree store (Upload_data snapshot index shard new files outstanding history) =
    (\<exists>entries. store (Shard_generation_blob index shard new) = Some (Shard_generation_content entries)
               \<and> entries (snapshot_name_of snapshot) = Some files
               \<and> entries = with_added_snapshot history (snapshot_name_of snapshot) files
               \<and> history (snapshot_name_of snapshot) = None)"
  | "record_entries_agree store (Report_result snapshot index shard new history) =
    (\<exists>entries files.
       store (Shard_generation_blob index shard new) = Some (Shard_generation_content entries)
       \<and> store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)
       \<and> entries (snapshot_name_of snapshot) = Some files
       \<and> entries = with_added_snapshot history (snapshot_name_of snapshot) files
       \<and> history (snapshot_name_of snapshot) = None)"
  | "record_entries_agree store (Clone_write_snapshot snapshot index shard history files) =
    (files \<subseteq> listed_files history \<and> history (snapshot_name_of snapshot) = None)"
  | "record_entries_agree store (Clone_write_generation snapshot index shard history files) =
    (store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)
     \<and> files \<subseteq> listed_files history
     \<and> history (snapshot_name_of snapshot) = None)"

text \<open>
  The clause of one record at its key: it names blobs of its own shard container, its position is
  sound, and the UUIDs it has chosen are used.
\<close>

definition shard_record_sound :: "index_id \<times> shard_id \<Rightarrow> shard_snapshot \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_record_sound key operation shared =
    (shard_record_matches_key key operation
     \<and> shard_position_ok shared operation
     \<and> record_entries_agree (shard_store shared) operation
     \<and> shard_position_uuids operation \<subseteq> chosen_uuids shared)"

definition shard_guarantee :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_guarantee records shared =
    ((\<forall>key operation. records key = Some operation \<longrightarrow> shard_record_sound key operation shared)
     \<and> pending_snapshot_blobs_owned records shared
     \<and> pending_generations_ok shared
     \<and> shard_blobs_uuids_used shared
     \<and> \<not> overwrote_blob shared)"

lemma shard_guarantee_sound:
  "shard_guarantee records shared \<Longrightarrow> records key = Some operation
    \<Longrightarrow> shard_record_sound key operation shared"
  by (cases key) (auto simp: shard_guarantee_def)

end
