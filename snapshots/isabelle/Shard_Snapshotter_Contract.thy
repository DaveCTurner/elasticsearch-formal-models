theory Shard_Snapshotter_Contract
  imports Contract_Events Boundary_Events Integrity_Snapshot_Shard
begin

section \<open>The shard snapshotter as a contract: view, rely and guarantee\<close>

text \<open>
  The shard snapshotter (SH, @{text "doc/contracts/shard-snapshotter.md"}) is extracted from the
  monolithic model as a view of its state. The local state is the data node's records, the map
  @{const shard_in_flight}. The shared state is the footprint of the shard rules: the blob store,
  the cluster-state statuses the shard reports into, the UUID ghost and the overwrite ghost.
  Nothing else of the monolithic state is read or written by a shard rule
  (@{text shard_step_footprint}). The local step is the shard rules seen through the view, with the
  report as the one event, and the initial states are the monolith's.

  The rely is an abstract relation on the footprint, indexed by the data node's records. The
  monolith is not changed: its other rules are shown to satisfy the rely in
  @{text Shard_Snapshotter_Rely}.
\<close>

subsection \<open>The footprint and the view\<close>

type_synonym shard_records = "index_id \<times> shard_id \<Rightarrow> snapshot_shard option"

text \<open>
  The shared state of the shard snapshotter: what a shard rule reads or writes besides the
  records. @{text shared_in_progress} is the cluster-state statuses (the shard snapshotter reads
  the status of its shard and the report changes it), @{text shared_used_uuids} and
  @{text shared_overwritten} are the ghosts that the rules read and write.
\<close>

record shard_shared =
  shared_store :: repository_blob_store
  shared_in_progress :: "snapshot_id \<Rightarrow> shard_statuses option"
  shared_used_uuids :: "uuid set"
  shared_overwritten :: bool

definition shared_of :: "repository_state \<Rightarrow> shard_shared"
  where "shared_of state =
    \<lparr>
      shared_store       = blob_store state,
      shared_in_progress = snapshots_in_progress state,
      shared_used_uuids  = used_uuids state,
      shared_overwritten = blob_overwritten state
    \<rparr>"

text \<open>
  A monolithic state with the footprint given and every other component at its initial value. The
  clauses of the monolith that read only the footprint (@{const shard_position_integrity}) are
  applied to it.
\<close>

definition footprint_state :: "shard_shared \<Rightarrow> repository_state"
  where "footprint_state shared =
    \<lparr>
      blob_store                  = shared_store shared,
      repository_metadata         = initial_repository_metadata,
      snapshots_in_progress       = shared_in_progress shared,
      shard_in_flight             = Map.empty,
      in_flight                   = None,
      cleanup_in_flight           = {},
      finalized                   = {},
      restore_snapshots_in_flight = {},
      restore_shards_in_flight    = {},
      delete_started              = {},
      index_blob_written_twice    = False,
      blob_overwritten            = shared_overwritten shared,
      used_uuids                  = shared_used_uuids shared,
      written_repository_data     = Map.empty,
      finalization_generations    = Map.empty
    \<rparr>"

lemma shared_of_footprint_state: "shared_of (footprint_state shared) = shared"
  by (simp add: shared_of_def footprint_state_def)

lemma shard_position_integrity_footprint:
  "shard_position_integrity (footprint_state (shared_of state)) operation
    = shard_position_integrity state operation"
  by (cases operation)
    (simp_all add: shard_pending_def footprint_state_def shared_of_def)

text \<open>
  A shard step changes the data node's records and the footprint, and no other component of the
  state. This is the footprint of the shard snapshotter: its real interface.
\<close>

lemma shard_step_footprint:
  assumes "shard_step state state'"
  shows "repository_metadata state' = repository_metadata state
         \<and> in_flight state' = in_flight state
         \<and> cleanup_in_flight state' = cleanup_in_flight state
         \<and> finalized state' = finalized state
         \<and> restore_snapshots_in_flight state' = restore_snapshots_in_flight state
         \<and> restore_shards_in_flight state' = restore_shards_in_flight state
         \<and> delete_started state' = delete_started state
         \<and> index_blob_written_twice state' = index_blob_written_twice state
         \<and> written_repository_data state' = written_repository_data state
         \<and> finalization_generations state' = finalization_generations state"
  using assms unfolding shard_step_def start_snapshot_shard_def read_shard_generation_def
    write_shard_generation_blob_def write_data_blob_def write_shard_snapshot_blob_def
    report_shard_generation_def
  by auto

subsection \<open>The local step\<close>

text \<open>
  The shard rules seen through the view. Every rule but the report is internal. The report is
  @{text report_shard_generation}, the event @{const Shard_snapshot_result} with the outcome
  @{const Shard_snapshot_success} and the generation that the record holds. The data node's own
  side of the report removes the record, and the cluster-state side changes the status. The
  @{text INIT} marker is not an event of the step: the start of a shard snapshot reads the status
  it finds, so the marker is the status.
\<close>

definition shard_snapshotter_step ::
  "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_snapshot_result option \<Rightarrow> shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_snapshotter_step records shared event records' shared' =
    (\<exists>state state'.
       shard_in_flight state = records
       \<and> shared_of state = shared
       \<and> shard_in_flight state' = records'
       \<and> shared_of state' = shared'
       \<and> ((event = None
           \<and> (start_snapshot_shard state state'
              \<or> read_shard_generation state state'
              \<or> write_shard_generation_blob state state'
              \<or> write_data_blob state state'
              \<or> write_shard_snapshot_blob state state'))
          \<or> (\<exists>snapshot index shard new.
               event = Some (Shard_snapshot_result
                                 snapshot
                                 index
                                 shard
                                 (Shard_snapshot_success (Shard_generation new)))
               \<and> records (index, shard) = Some (Report_shard_generation snapshot index shard new)
               \<and> report_shard_generation state state')))"

definition shard_initial :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_initial records shared =
    (\<exists>state. initial_state state \<and> shard_in_flight state = records \<and> shared_of state = shared)"

subsection \<open>The rely\<close>

text \<open>
  The blobs a record of a shard snapshot relies on, given the store: the shard generation blob it
  reads (position @{const Read_shard_generation}) with the data blobs it lists, the data blobs of
  the history it holds, the new generation blob it has written with the data blobs it lists, and
  the shard-level @{text "snap-"} blob with its data blobs once written. Blobs not yet written are
  absent, and the rely keeps present blobs present only.
\<close>

primrec record_relied_blobs :: "repository_blob_store \<Rightarrow> snapshot_shard \<Rightarrow> blob_name set"
  where "record_relied_blobs store (Read_shard_generation snapshot index shard previous) =
    insert (Shard_generation_blob index shard previous)
      (blob_children store (Shard_generation_blob index shard previous))"
  | "record_relied_blobs store (Write_shard_generation_blob snapshot index shard history)
     = stored_data_blobs index shard (listed_files history)"
  | "record_relied_blobs store (Write_data_blobs snapshot index shard new files outstanding) =
    insert (Shard_generation_blob index shard new)
      (blob_children store (Shard_generation_blob index shard new))"
  | "record_relied_blobs store (Report_shard_generation snapshot index shard new) =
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
  SH-G2 and SH-G4 seen from outside, and SH-R3 for the blobs: the environment never writes inside a
  shard container. It may remove a blob there (a cleanup of old shard generation blobs), and what
  stays has its content. The shard snapshots of every shard are the data node's records, so the
  writes of other shard snapshots are local steps and not the environment's.
\<close>

definition rely_confined :: "shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_confined shared shared' =
    (\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
       shared_store shared' blob_name = shared_store shared blob_name
       \<or> shared_store shared' blob_name = None)"

text \<open>
  What the environment does to the statuses (SH-R2, SH-R3 and the hand-over of SIP-G2). A snapshot
  already in progress gets no new @{const Shard_init} status. A snapshot that enters is a fresh
  id: it has no shard-level @{text "snap-"} blob. A shard with a record stays assigned, with the
  generation it was assigned, until the record reports. Every @{const Shard_init} status names a
  generation whose blob is intact.
\<close>

definition rely_statuses :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "rely_statuses records shared shared' =
    ((\<forall>snapshot statuses'. shared_in_progress shared' snapshot = Some statuses' \<longrightarrow>
        (\<exists>statuses. shared_in_progress shared snapshot = Some statuses
                    \<and> (\<forall>key previous. statuses' key = Some (Shard_init previous)
                         \<longrightarrow> statuses key = Some (Shard_init previous)))
        \<or> (shared_in_progress shared snapshot = None
           \<and> (\<forall>index shard.
                shared_store shared' (Shard_snapshot_blob index shard snapshot) = None)))
     \<and> (\<forall>key operation snapshot index shard statuses previous.
          records key = Some operation \<longrightarrow> shard_snapshot_target operation = (snapshot, index, shard)
          \<longrightarrow> shared_in_progress shared snapshot = Some statuses
          \<longrightarrow> statuses (index, shard) = Some (Shard_init previous)
          \<longrightarrow> (\<exists>statuses'. shared_in_progress shared' snapshot = Some statuses'
                         \<and> statuses' (index, shard) = Some (Shard_init previous)))
     \<and> (\<forall>snapshot statuses' index shard uuid.
          shared_in_progress shared' snapshot = Some statuses'
          \<longrightarrow> statuses' (index, shard) = Some (Shard_init (Shard_generation uuid))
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
     \<and> rely_statuses records shared shared'
     \<and> rely_fresh shared shared')"

interpretation shard_snapshotter:
  labelled_rely_guarantee shard_initial shard_snapshotter_step shard_rely .

subsection \<open>The guarantee\<close>

text \<open>
  The snapshot-level @{text "snap-"} blob of a shard whose status is still @{const Shard_init} is
  absent, unless the record of that shard has written it (SH-G2: the write of @{text "snap-S"} never
  overwrites, and SH-R3: no other actor writes it). Mixed: the records and the footprint.
\<close>

definition pending_snapshot_blobs_owned :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "pending_snapshot_blobs_owned records shared =
    (\<forall>snapshot statuses index shard previous.
       shared_in_progress shared snapshot = Some statuses
       \<longrightarrow> statuses (index, shard) = Some (Shard_init previous)
       \<longrightarrow> shared_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None
       \<longrightarrow> (\<exists>operation. records (index, shard) = Some operation
                      \<and> shard_snapshot_target operation = (snapshot, index, shard)
                      \<and> shard_snapshot_written operation))"

text \<open>An @{const Shard_init} status names a generation whose blob and data are present.\<close>

definition pending_generations_ok :: "shard_shared \<Rightarrow> bool"
  where "pending_generations_ok shared =
    (\<forall>snapshot statuses index shard uuid.
       shared_in_progress shared snapshot = Some statuses
       \<longrightarrow> statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
       \<longrightarrow> shard_generation_blob_ok (shared_store shared) index shard uuid)"

text \<open>Every blob in a shard container with a UUID in its name has a used UUID.\<close>

definition shard_blobs_uuids_used :: "shard_shared \<Rightarrow> bool"
  where "shard_blobs_uuids_used shared =
    (\<forall>blob_name uuid. shared_store shared blob_name \<noteq> None \<longrightarrow> blob_shard blob_name \<noteq> None
       \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> shared_used_uuids shared)"

text \<open>
  Where a record has written the generation blob and the shard-level blob (position
  @{const Report_shard_generation}), the entry of the snapshot's name in the generation blob is the
  set of files the shard-level blob lists. At the position before, the generation blob has that
  entry with the record's files.
\<close>

primrec record_entries_agree :: "repository_blob_store \<Rightarrow> snapshot_shard \<Rightarrow> bool"
  where "record_entries_agree store (Read_shard_generation snapshot index shard previous) = True"
  | "record_entries_agree store (Write_shard_generation_blob snapshot index shard history) = True"
  | "record_entries_agree store (Write_data_blobs snapshot index shard new files outstanding) =
    (\<exists>entries. store (Shard_generation_blob index shard new) = Some (Shard_generation_content entries)
               \<and> entries (snapshot_name_of snapshot) = Some files)"
  | "record_entries_agree store (Report_shard_generation snapshot index shard new) =
    (\<exists>entries files.
       store (Shard_generation_blob index shard new) = Some (Shard_generation_content entries)
       \<and> store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)
       \<and> entries (snapshot_name_of snapshot) = Some files)"

text \<open>
  The clause of one record at its key. The record names blobs of its own shard container. At its
  position the shard is assigned and the blobs written so far are complete, the data blobs it will
  write are absent (SH-G1, SH-G2). The UUIDs it has chosen are used.
\<close>

definition shard_record_sound :: "index_id \<times> shard_id \<Rightarrow> snapshot_shard \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_record_sound key operation shared =
    (shard_record_own_shard key operation
     \<and> shard_position_integrity (footprint_state shared) operation
     \<and> record_entries_agree (shared_store shared) operation
     \<and> shard_chosen_uuids operation \<subseteq> shared_used_uuids shared)"

definition shard_guarantee :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> bool"
  where "shard_guarantee records shared =
    ((\<forall>key operation. records key = Some operation \<longrightarrow> shard_record_sound key operation shared)
     \<and> pending_snapshot_blobs_owned records shared
     \<and> pending_generations_ok shared
     \<and> shard_blobs_uuids_used shared
     \<and> \<not> shared_overwritten shared)"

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

lemma shard_pending_footprint:
  "shard_pending (footprint_state shared) snapshot index shard
    = (\<exists>statuses previous. shared_in_progress shared snapshot = Some statuses
                           \<and> statuses (index, shard) = Some (Shard_init previous))"
  by (simp add: shard_pending_def footprint_state_def)

lemma pending_after_rely:
  assumes "rely_statuses records shared shared'"
    and "records key = Some operation"
    and "shard_snapshot_target operation = (snapshot, index, shard)"
    and "shard_pending (footprint_state shared) snapshot index shard"
  shows "shard_pending (footprint_state shared') snapshot index shard"
  using assms unfolding shard_pending_footprint rely_statuses_def by blast

text \<open>
  The clause of a record's position is kept by a rely step: the status stays, and the blobs the
  record relies on stay, with their content.
\<close>

lemma footprint_state_simps [simp]:
  "blob_store (footprint_state shared) = shared_store shared"
  "snapshots_in_progress (footprint_state shared) = shared_in_progress shared"
  "used_uuids (footprint_state shared) = shared_used_uuids shared"
  "blob_overwritten (footprint_state shared) = shared_overwritten shared"
  by (simp_all add: footprint_state_def)

lemma position_after_rely:
  assumes "shard_position_integrity (footprint_state shared) operation"
    and "rely_history_stays records shared shared'" and "rely_confined shared shared'"
    and "rely_statuses records shared shared'"
    and "records key = Some operation"
  shows "shard_position_integrity (footprint_state shared') operation"
proof -
  have conf: "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
      shared_store shared' blob_name = shared_store shared blob_name
      \<or> shared_store shared' blob_name = None"
    using assms(3) by (simp add: rely_confined_def)
  have stays: "\<forall>blob_name \<in> record_relied_blobs (shared_store shared) operation.
      shared_store shared blob_name \<noteq> None \<longrightarrow> shared_store shared' blob_name \<noteq> None"
    using assms(2,5) unfolding rely_history_stays_def by blast
  have pending: "\<And>snapshot index shard. shard_snapshot_target operation = (snapshot, index, shard)
      \<Longrightarrow> shard_pending (footprint_state shared) snapshot index shard
      \<Longrightarrow> shard_pending (footprint_state shared') snapshot index shard"
    using pending_after_rely[OF assms(4) assms(5)] by blast
  show ?thesis
  proof (cases operation)
    case (Read_shard_generation snapshot index shard previous)
    with assms(1) have ok: "shard_generation_blob_ok (shared_store shared) index shard previous"
      and pend: "shard_pending (footprint_state shared) snapshot index shard" by simp_all
    from pending[OF _ pend] Read_shard_generation
    have "shard_pending (footprint_state shared') snapshot index shard" by simp
    moreover have "shard_generation_blob_ok (shared_store shared') index shard previous"
      using generation_ok_after_rely[OF ok conf] stays Read_shard_generation by simp
    ultimately show ?thesis using Read_shard_generation by simp
  next
    case (Write_shard_generation_blob snapshot index shard history)
    with assms(1) have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (shared_store shared)"
      and pend: "shard_pending (footprint_state shared) snapshot index shard" by simp_all
    from pending[OF _ pend] Write_shard_generation_blob
    have "shard_pending (footprint_state shared') snapshot index shard" by simp
    moreover have "stored_data_blobs index shard (listed_files history)
                     \<subseteq> present_blobs (shared_store shared')"
      using present stays Write_shard_generation_blob by (auto simp: present_blobs_def)
    ultimately show ?thesis using Write_shard_generation_blob by simp
  next
    case (Write_data_blobs snapshot index shard new files outstanding)
    from assms(1) Write_data_blobs obtain entries where
      pend: "shard_pending (footprint_state shared) snapshot index shard"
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
      using stays content Write_data_blobs by simp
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
        with member stays children Write_data_blobs
        show ?thesis by (auto simp: present_blobs_def)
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
    from pending[OF _ pend] Write_data_blobs
    have "shard_pending (footprint_state shared') snapshot index shard" by simp
    with Write_data_blobs kept content files covered' absent'
    show ?thesis by auto
  next
    case (Report_shard_generation snapshot index shard new)
    with assms(1) have gen_ok: "shard_generation_blob_ok (shared_store shared) index shard new"
      and snapshot_ok: "shard_snapshot_blob_ok (shared_store shared) index shard snapshot"
      and pend: "shard_pending (footprint_state shared) snapshot index shard" by simp_all
    from pending[OF _ pend] Report_shard_generation
    have "shard_pending (footprint_state shared') snapshot index shard" by simp
    moreover have "shard_generation_blob_ok (shared_store shared') index shard new"
      using generation_ok_after_rely[OF gen_ok conf] stays Report_shard_generation by auto
    moreover have "shard_snapshot_blob_ok (shared_store shared') index shard snapshot"
      using snapshot_ok_after_rely[OF snapshot_ok conf] stays Report_shard_generation by auto
    ultimately show ?thesis using Report_shard_generation by simp
  qed
qed

lemma rely_kept:
  assumes "rely_confined shared shared'" and "blob_shard blob_name \<noteq> None"
    and "shared_store shared' blob_name \<noteq> None"
  shows "shared_store shared' blob_name = shared_store shared blob_name"
  using assms unfolding rely_confined_def by metis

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
    case (Write_data_blobs snapshot index shard new files outstanding)
    with assms(1) obtain entries where
      content: "shared_store shared (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)"
      and entry: "entries (snapshot_name_of snapshot) = Some files" by auto
    from stays Write_data_blobs content
    have "shared_store shared' (Shard_generation_blob index shard new) \<noteq> None" by simp
    from rely_kept[OF assms(3) _ this] content entry Write_data_blobs
    show ?thesis by auto
  next
    case (Report_shard_generation snapshot index shard new)
    with assms(1) obtain entries files where
      content: "shared_store shared (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)"
      and written: "shared_store shared (Shard_snapshot_blob index shard snapshot)
                    = Some (Shard_snapshot_content files)"
      and entry: "entries (snapshot_name_of snapshot) = Some files" by auto
    from stays Report_shard_generation content written
    have gen_present: "shared_store shared' (Shard_generation_blob index shard new) \<noteq> None"
      and written_present: "shared_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
      by simp_all
    from rely_kept[OF assms(3) _ gen_present] rely_kept[OF assms(3) _ written_present]
      content written entry Report_shard_generation show ?thesis by auto
  qed simp_all
qed

text \<open>
  The environment obligation: every step that satisfies the rely keeps the guarantee. The
  statement does not need the state to be reachable.
\<close>

lemma shard_guarantee_sound:
  "shard_guarantee records shared \<Longrightarrow> records key = Some operation
    \<Longrightarrow> shard_record_sound key operation shared"
  by (cases key) (auto simp: shard_guarantee_def)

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
    and statuses: "rely_statuses records shared shared'"
    and fresh: "rely_fresh shared shared'"
    by (simp_all add: shard_rely_def)
  have sound': "\<And>key operation. records key = Some operation
        \<Longrightarrow> shard_record_sound key operation shared'"
  proof -
    fix key operation
    assume key: "records key = Some operation"
    from sound[OF key] have own: "shard_record_own_shard key operation"
      and position: "shard_position_integrity (footprint_state shared) operation"
      and entries: "record_entries_agree (shared_store shared) operation"
      and chosen: "shard_chosen_uuids operation \<subseteq> shared_used_uuids shared"
      by (simp_all add: shard_record_sound_def)
    from fresh chosen have "shard_chosen_uuids operation \<subseteq> shared_used_uuids shared'"
      by (auto simp: rely_fresh_def)
    with own position_after_rely[OF position history confined statuses key]
      entries_agree_after_rely[OF entries history confined key]
    show "shard_record_sound key operation shared'" by (simp add: shard_record_sound_def)
  qed
  have owned': "pending_snapshot_blobs_owned records shared'"
    unfolding pending_snapshot_blobs_owned_def
  proof (intro allI impI)
    fix snapshot statuses' index shard previous
    assume in_progress': "shared_in_progress shared' snapshot = Some statuses'"
      and status': "statuses' (index, shard) = Some (Shard_init previous)"
      and present': "shared_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    from statuses in_progress' have
      "(\<exists>statuses. shared_in_progress shared snapshot = Some statuses
                   \<and> (\<forall>key previous. statuses' key = Some (Shard_init previous)
                        \<longrightarrow> statuses key = Some (Shard_init previous)))
       \<or> (shared_in_progress shared snapshot = None
          \<and> (\<forall>index shard.
               shared_store shared' (Shard_snapshot_blob index shard snapshot) = None))"
      by (simp add: rely_statuses_def)
    then show "\<exists>operation. records (index, shard) = Some operation
                           \<and> shard_snapshot_target operation = (snapshot, index, shard)
                           \<and> shard_snapshot_written operation"
    proof
      assume "\<exists>statuses. shared_in_progress shared snapshot = Some statuses
                         \<and> (\<forall>key previous. statuses' key = Some (Shard_init previous)
                              \<longrightarrow> statuses key = Some (Shard_init previous))"
      then obtain statuses where in_progress: "shared_in_progress shared snapshot = Some statuses"
        and same: "\<forall>key previous. statuses' key = Some (Shard_init previous)
               \<longrightarrow> statuses key = Some (Shard_init previous)" by blast
      from same status' have "statuses (index, shard) = Some (Shard_init previous)" by blast
      moreover from rely_kept[OF confined _ present'] present'
      have "shared_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None" by simp
      ultimately show ?thesis
        using owned in_progress unfolding pending_snapshot_blobs_owned_def by blast
    next
      assume "shared_in_progress shared snapshot = None
              \<and> (\<forall>index shard. shared_store shared' (Shard_snapshot_blob index shard snapshot) = None)"
      then have "shared_store shared' (Shard_snapshot_blob index shard snapshot) = None"
        by (elim conjE allE)
      with present' show ?thesis by simp
    qed
  qed
  have generations': "pending_generations_ok shared'"
    using statuses unfolding pending_generations_ok_def rely_statuses_def by blast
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
