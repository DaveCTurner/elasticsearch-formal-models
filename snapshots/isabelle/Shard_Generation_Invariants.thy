theory Shard_Generation_Invariants
  imports Repository_Data_Consistency Generation_Preservation
begin

section \<open>Sound shard generation blobs\<close>

text \<open>
  A shard generation blob @{text "indices/<index id>/<shard id>/index-<shard generation>"} has one
  entry for each snapshot of the shard, keyed by the snapshot's name, which lists the snapshot's
  data files (@{text BlobStoreIndexShardSnapshots}). The data node writes it in step 7 of
  @{text snapshotShard}, before it uploads the data blobs it lists and before the master finalizes
  the snapshot (steps/M0-java-notes.md section 1). So a shard generation blob in the store need not
  be one the repository data references, and one that it does reference is not exact: it may list
  more than the data's own snapshots. The invariant is the weak one of DESIGN.md section 15.

  A shard generation blob that a @{type repository_data} references is sound:

  \<^enum> (lower bound) it has an entry for every snapshot the data records for that shard, and the
    entry lists at least the data files of that snapshot's shard snapshot;
  \<^enum> (danger bound) every data blob it lists is present, so a later snapshot that reuses a blob
    from it reuses a blob that exists;
  \<^enum> the entries it has beyond the data's own snapshots, and the files it lists beyond those of
    the data's snapshots, need not be restorable, and nothing below requires them to be.

  The lower bound is per snapshot and by name: the name of each recorded snapshot is the key of an
  entry, and the entry includes the files of the snapshot's shard-level @{text "snap-"} blob. The
  bound is an inclusion in both respects (an entry for each recorded snapshot, at least its
  files), never an equality. No definition, clause or proof in this family or in the theories
  before it needs equality between the entries a shard generation blob has and the data's
  snapshots. The operations that would make the inclusion strict, none of which the model has, are a
  snapshot delete that rewrites the blob without the removed snapshot's entry (the blob may then
  have entries of snapshots the data no longer records until the next write), a failed shard
  snapshot whose generation blob was written but never reported, and a write of the blob whose
  outcome is ambiguous. Restore, snapshot, finalize and delete must work against such a blob
  exactly as against an exact one, which is why every clause below is an inclusion.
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
  The lower bound. The entries have, for the name of every snapshot the data records for the
  shard, an entry that includes the files of that snapshot's shard-level @{text "snap-"} blob, and
  each of those blobs is present. More entries and more files are allowed: nothing says the entries
  are exactly those. The model cannot make the inclusion strict, because it has no delete and no
  failed shard. The operations that would are a delete that rewrites the blob without the removed
  snapshot's entry, a shard snapshot that fails after writing its generation blob, and a write of
  the blob whose outcome is ambiguous. The operations that follow must work against such a blob as
  against an exact one, which is why the clause is an inclusion and never an equality.
\<close>

definition shard_snapshots_listed ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_snapshot_files
    \<Rightarrow> bool"
  where "shard_snapshots_listed repository_store repository_data index shard entries =
    (\<forall>snapshot \<in> snapshots repository_data.
       (index, shard) \<in> snapshot_shards repository_data snapshot
       \<longrightarrow> (\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                     = Some (Shard_snapshot_content files)
                  \<and> entry_includes entries (snapshot_name_of snapshot) files))"

text \<open>
  The names of the entries are the names of snapshots the data records for the shard. This is the
  statement that a blob holds no entry for a snapshot the data has not recorded; it is what makes
  the Java's check that the history already holds the new snapshot's name unreachable. It is an
  upper bound on the names only: the files an entry lists are still bounded from below only. The
  operations that the model does not have (a delete that leaves the blob listing a snapshot the
  data no longer records, a failed shard snapshot whose blob was written but never reported)
  would break this clause, and are where it must be relaxed.
\<close>

definition shard_names_recorded ::
  "repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_snapshot_files \<Rightarrow> bool"
  where "shard_names_recorded repository_data index shard entries =
    (\<forall>name. entries name \<noteq> None
       \<longrightarrow> (\<exists>snapshot \<in> snapshots repository_data.
              (index, shard) \<in> snapshot_shards repository_data snapshot
              \<and> snapshot_name_of snapshot = name))"

text \<open>
  A shard generation blob is sound for the data: it is present, it satisfies the lower bound
  (@{const shard_snapshots_listed}), the danger bound (every stored data blob it lists is
  present) and the bound on the names (@{const shard_names_recorded}).
\<close>

definition shard_generation_sound ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "shard_generation_sound repository_store repository_data index shard uuid =
    (\<exists>entries. repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content entries)
               \<and> shard_snapshots_listed repository_store repository_data index shard entries
               \<and> stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs repository_store
               \<and> shard_names_recorded repository_data index shard entries)"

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

text \<open>
  The shard generations the data records are real generations (not the marker for a shard that has
  none) whose UUIDs were chosen.
\<close>

definition data_uuids_used :: "uuid set \<Rightarrow> repository_data \<Rightarrow> bool"
  where "data_uuids_used used repository_data =
    (\<forall>index shard current.
       shard_generations repository_data index shard = Some current
       \<longrightarrow> (\<exists>uuid. current = Shard_generation uuid \<and> uuid \<in> used))"

text \<open>
  A shard that has reported: the generation blob it wrote has an entry, under the snapshot's name,
  that lists the files of its own shard snapshot, and satisfies the lower bound for the data the
  snapshot builds on. Its other entries have names the data recorded for the shard.
\<close>

definition reported_shard_sound ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "reported_shard_sound repository_store repository_data snapshot index shard uuid =
    (\<exists>entries files.
       repository_store (Shard_generation_blob index shard uuid)
         = Some (Shard_generation_content entries)
       \<and> repository_store (Shard_snapshot_blob index shard snapshot)
         = Some (Shard_snapshot_content files)
       \<and> entry_includes entries (snapshot_name_of snapshot) files
       \<and> shard_snapshots_listed repository_store repository_data index shard entries
       \<and> shard_names_recorded
             repository_data
             index
             shard
             (entries(snapshot_name_of snapshot := None)))"

subsection \<open>Data-level facts\<close>

text \<open>
  A shard the data has no generation for is recorded by no snapshot, since the data is consistent,
  so the empty entries satisfy the lower bound.
\<close>

lemma shard_snapshots_listed_new:
  assumes "repository_data_consistent repository_data"
    and "shard_generations repository_data index shard = None"
  shows "shard_snapshots_listed repository_store repository_data index shard Map.empty"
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
  Adding a snapshot keeps the lower bound for the shard's entries, if the snapshot itself, when it
  records the shard, has its entry there: the shard snapshot blob of the snapshot is present and
  the entry under its name includes its files. The other snapshots keep their shards.
\<close>

lemma shard_snapshots_listed_add_snapshot:
  assumes "shard_snapshots_listed repository_store existing index shard entries"
    and "generations (index, shard) \<noteq> None
           \<Longrightarrow> \<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                       = Some (Shard_snapshot_content files)
                     \<and> entry_includes entries (snapshot_name_of snapshot) files"
  shows "shard_snapshots_listed
             repository_store
             (add_snapshot snapshot generations metas existing)
             index
             shard
             entries"
  unfolding shard_snapshots_listed_def
proof (intro ballI impI)
  fix other
  assume member: "other \<in> snapshots (add_snapshot snapshot generations metas existing)"
    and recorded: "(index, shard) \<in> snapshot_shards
                                       (add_snapshot snapshot generations metas existing) other"
  show "\<exists>files. repository_store (Shard_snapshot_blob index shard other)
                  = Some (Shard_snapshot_content files)
                \<and> entry_includes entries (snapshot_name_of other) files"
  proof (cases "other = snapshot")
    case True
    with recorded assms(2) show ?thesis by (auto simp: add_snapshot_def)
  next
    case False
    with member recorded assms(1) show ?thesis
      by (auto simp: add_snapshot_def shard_snapshots_listed_def)
  qed
qed

lemma shard_names_recorded_empty [simp]: "shard_names_recorded repository_data index shard Map.empty"
  by (simp add: shard_names_recorded_def)

lemma shard_names_recorded_no_entries [simp]:
  "shard_names_recorded repository_data index shard (\<lambda>name. None)"
  by (simp add: shard_names_recorded_def)

text \<open>
  Adding a snapshot keeps the names bound. If the snapshot records the shard, the blob it reports
  may name the snapshot itself, and otherwise only names the existing data recorded. If it does
  not, the blob is unchanged and the existing snapshots keep their shards.
\<close>

lemma shard_names_recorded_add_snapshot_covered:
  assumes "shard_names_recorded existing index shard (entries(snapshot_name_of snapshot := None))"
    and "snapshot \<notin> snapshots existing"
    and "generations (index, shard) \<noteq> None"
  shows "shard_names_recorded (add_snapshot snapshot generations metas existing) index shard entries"
  unfolding shard_names_recorded_def
proof (intro allI impI)
  fix name
  assume present: "entries name \<noteq> None"
  show "\<exists>other \<in> snapshots (add_snapshot snapshot generations metas existing).
          (index, shard) \<in> snapshot_shards (add_snapshot snapshot generations metas existing) other
          \<and> snapshot_name_of other = name"
  proof (cases "name = snapshot_name_of snapshot")
    case True
    with assms(3) show ?thesis by (intro bexI[of _ snapshot]) (auto simp: add_snapshot_def)
  next
    case False
    from assms(1)[unfolded shard_names_recorded_def, rule_format, of name] present False
    obtain other where
      "other \<in> snapshots existing" "(index, shard) \<in> snapshot_shards existing other"
      "snapshot_name_of other = name"
      by auto
    with assms(2) show ?thesis by (intro bexI[of _ other]) (auto simp: add_snapshot_def)
  qed
qed

lemma shard_names_recorded_add_snapshot_uncovered:
  assumes "shard_names_recorded existing index shard entries"
    and "snapshot \<notin> snapshots existing"
  shows "shard_names_recorded (add_snapshot snapshot generations metas existing) index shard entries"
  unfolding shard_names_recorded_def
proof (intro allI impI)
  fix name
  assume present: "entries name \<noteq> None"
  from assms(1)[unfolded shard_names_recorded_def, rule_format, of name] present
  obtain other where
    "other \<in> snapshots existing" "(index, shard) \<in> snapshot_shards existing other"
    "snapshot_name_of other = name"
    by auto
  with assms(2) show "\<exists>other \<in> snapshots (add_snapshot snapshot generations metas existing).
          (index, shard) \<in> snapshot_shards (add_snapshot snapshot generations metas existing) other
          \<and> snapshot_name_of other = name"
    by (intro bexI[of _ other]) (auto simp: add_snapshot_def)
qed

text \<open>
  A shard snapshot that reports a generation blob satisfying the lower bound for the existing data
  makes the data that adds the snapshot sound, if the existing data was. A shard the snapshot does
  not cover keeps the generation the existing data records, whose blob is sound by assumption. A
  shard it covers has the reported blob, which has an entry for the snapshot's own shard snapshot
  and, by the lower bound for the existing data, one for every earlier snapshot of the shard. The
  snapshot is new, so adding it leaves the shards of the existing snapshots as they were.
\<close>

lemma add_snapshot_generations_sound:
  assumes "data_shard_generations_sound repository_store existing"
    and "snapshot \<notin> snapshots existing"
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
    from assms(3)[OF generated] have
      reported_sound: "reported_shard_sound repository_store existing snapshot index shard uuid"
      and ok: "shard_generation_blob_ok repository_store index shard uuid"
      by blast+
    from reported_sound obtain entries files where
      content: "repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content entries)"
      and snap: "repository_store (Shard_snapshot_blob index shard snapshot)
                 = Some (Shard_snapshot_content files)"
      and files: "entry_includes entries (snapshot_name_of snapshot) files"
      and earlier: "shard_snapshots_listed repository_store existing index shard entries"
      and names: "shard_names_recorded
                      existing
                      index
                      shard
                      (entries(snapshot_name_of snapshot := None))"
      by (auto simp: reported_shard_sound_def)
    from ok content have danger: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs repository_store"
      by (auto simp: shard_generation_blob_ok_def)
    have lower: "shard_snapshots_listed
                     repository_store
                     (add_snapshot snapshot generations metas existing)
                     index
                     shard
                     entries"
      by (rule shard_snapshots_listed_add_snapshot[OF earlier]) (use snap files in blast)
    have upper: "shard_names_recorded
                     (add_snapshot snapshot generations metas existing)
                     index
                     shard
                     entries"
      by (rule shard_names_recorded_add_snapshot_covered[OF names assms(2)]) (use Some in simp)
    from lower upper content danger show ?thesis by (auto simp: shard_generation_sound_def)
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
    then obtain entries where
      content: "repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content entries)"
      and earlier: "shard_snapshots_listed repository_store existing index shard entries"
      and danger: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs repository_store"
      and names: "shard_names_recorded existing index shard entries"
      by (auto simp: shard_generation_sound_def)
    have lower: "shard_snapshots_listed
                     repository_store
                     (add_snapshot snapshot generations metas existing)
                     index
                     shard
                     entries"
      by (rule shard_snapshots_listed_add_snapshot[OF earlier]) (use None in simp)
    have upper: "shard_names_recorded
                     (add_snapshot snapshot generations metas existing)
                     index
                     shard
                     entries"
      by (rule shard_names_recorded_add_snapshot_uncovered[OF names assms(2)])
    from lower upper content danger show ?thesis by (auto simp: shard_generation_sound_def)
  qed
qed

text \<open>
  The generations the data that adds a snapshot records are those of the old data and those the
  shards reported.
\<close>

lemma add_snapshot_uuids_used:
  assumes "data_uuids_used used existing"
    and "\<And>index shard reported. generations (index, shard) = Some reported
           \<Longrightarrow> \<exists>uuid. reported = Shard_generation uuid \<and> uuid \<in> used"
  shows "data_uuids_used used (add_snapshot snapshot generations metas existing)"
  using assms
  by (auto simp: data_uuids_used_def add_snapshot_def split: option.splits)

subsection \<open>The invariants the proofs rest on\<close>

text \<open>
  The families before this one, joined: every proof in this family assumes them, and each of them is
  preserved by every step.
\<close>

definition base_invariant :: "system_state \<Rightarrow> bool"
  where "base_invariant state =
    (generation_invariant state
     \<and> integrity_invariant state
     \<and> protection_invariant state
     \<and> restore_invariant state
     \<and> data_consistency_invariant state)"

lemma base_invariantE:
  assumes "base_invariant state"
  obtains "generation_invariant state" "integrity_invariant state" "protection_invariant state"
    "restore_invariant state" "data_consistency_invariant state"
  using assms by (simp add: base_invariant_def)

lemma base_invariant_initial: "initial_state state \<Longrightarrow> base_invariant state"
  by (simp add: base_invariant_def generation_invariant_initial integrity_invariant_initial
      protection_invariant_initial restore_invariant_initial data_consistency_invariant_initial)

lemma system_step_preserves_base_invariant:
  assumes "base_invariant state"
    and "system_step state state'"
  shows "base_invariant state'"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and integrity: "integrity_invariant state" and protection: "protection_invariant state"
    and restore: "restore_invariant state" and consistency: "data_consistency_invariant state"
    by (rule base_invariantE)
  from system_step_preserves_generation_invariant[OF generation_inv assms(2)]
    system_step_preserves_integrity_invariant[OF generation_inv integrity protection assms(2)]
    system_step_preserves_protection_invariant[OF generation_inv integrity protection assms(2)]
    system_step_preserves_restore_invariant[OF generation_inv integrity protection restore assms(2)]
    system_step_preserves_data_consistency[OF generation_inv integrity restore consistency assms(2)]
  show ?thesis by (simp add: base_invariant_def)
qed

subsection \<open>The clauses\<close>

text \<open>
  The repository data of the safe generation, which is the data a new snapshot builds on, and
  against which the shard generation blobs of the snapshot in progress are measured. It is the
  empty data for the empty generation.
\<close>

definition safe_data :: "system_state \<Rightarrow> repository_data"
  where "safe_data state =
    existing_repository_data (blob_store state) (generation (repository_metadata state))"

lemma safe_data_read:
  "repository_data_at (blob_store state) (generation (repository_metadata state)) = Some repository_data
    \<Longrightarrow> safe_data state = repository_data"
  by (simp add: safe_data_def existing_repository_data_def)

text \<open>
  The shard generation blobs the data of every written generation references are sound if present,
  and name chosen UUIDs.
\<close>

definition written_shard_generations_sound :: "system_state \<Rightarrow> bool"
  where "written_shard_generations_sound state =
    (\<forall>root_generation repository_data.
       written_repository_data state root_generation = Some repository_data
       \<longrightarrow> data_shard_generations_sound (blob_store state) repository_data)"

definition written_data_uuids_used :: "system_state \<Rightarrow> bool"
  where "written_data_uuids_used state =
    (\<forall>root_generation repository_data.
       written_repository_data state root_generation = Some repository_data
       \<longrightarrow> data_uuids_used (used_uuids state) repository_data)"

text \<open>
  The data the root-blob protocol is writing for a finalize in flight satisfies the same: its
  shard generation blobs are sound if present, which is what makes the root blob, once written,
  sound.
\<close>

primrec finalize_data_sound :: "system_state \<Rightarrow> finalize_snapshot \<Rightarrow> bool"
  where "finalize_data_sound state (Get_repository_data snapshot generations expected) = True"
  | "finalize_data_sound state (Write_metadata_blobs
                                    snapshot
                                    generations
                                    expected
                                    existing
                                    metas
                                    outstanding)
     =
      True"
  | "finalize_data_sound state (Write_index_gen snapshot protocol) =
    (\<forall>repository_data. operation_repository_data protocol = Some repository_data
       \<longrightarrow> data_shard_generations_sound (blob_store state) repository_data
         \<and> data_uuids_used (used_uuids state) repository_data)"

definition operation_data_sound :: "system_state \<Rightarrow> bool"
  where "operation_data_sound state =
    (\<forall>operation. in_flight state = Some operation \<longrightarrow> finalize_data_sound state operation)"

text \<open>
  The generation a shard of a snapshot in progress is assigned is the one the data of the safe
  generation records for it, or the new-shard marker if it records none. The data of the safe
  generation does not change while the snapshot is in progress, because only one finalize is
  running and it is the snapshot's own.
\<close>

definition init_statuses_recorded :: "system_state \<Rightarrow> bool"
  where "init_statuses_recorded state =
    (\<forall>snapshot statuses index shard previous.
       snapshots_in_progress state snapshot = Some statuses
       \<longrightarrow> statuses (index, shard) = Some (Shard_init previous)
       \<longrightarrow> previous = recorded_shard_generation (safe_data state) index shard)"

text \<open>
  A shard snapshot record at each position, in terms of the lower bound on the shard generation
  blob it will write or has written, measured against the data of the safe generation. The history
  the data node read has an entry for every snapshot the data records for the shard; the new
  generation blob is the history with an entry, under the snapshot's name, for the snapshot's
  files; when the shard-level @{text "snap-"} blob is written the record has the pair that the
  report hands to the master.
\<close>

primrec shard_record_listed :: "system_state \<Rightarrow> snapshot_shard \<Rightarrow> bool"
  where "shard_record_listed state (Read_shard_generation snapshot index shard previous) =
    (\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                \<and> statuses (index, shard) = Some (Shard_init (Shard_generation previous)))"
  | "shard_record_listed state (Write_shard_generation_blob snapshot index shard history)
     = (shard_snapshots_listed (blob_store state) (safe_data state) index shard history
        \<and> shard_names_recorded (safe_data state) index shard history)"
  | "shard_record_listed state (Write_data_blobs snapshot index shard new files outstanding) =
    (\<exists>entries. blob_store state (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)
               \<and> entry_includes entries (snapshot_name_of snapshot) files
               \<and> shard_snapshots_listed (blob_store state) (safe_data state) index shard entries
               \<and> shard_names_recorded
                     (safe_data state)
                     index
                     shard
                     (entries(snapshot_name_of snapshot := None)))"
  | "shard_record_listed state (Report_shard_generation snapshot index shard new)
     = reported_shard_sound (blob_store state) (safe_data state) snapshot index shard new"

definition shard_records_listed :: "system_state \<Rightarrow> bool"
  where "shard_records_listed state =
    (\<forall>key record. shard_in_flight state key = Some record \<longrightarrow> shard_record_listed state record)"

text \<open>A shard that has reported success reported a real generation whose blob is sound.\<close>

definition reported_statuses_sound :: "system_state \<Rightarrow> bool"
  where "reported_statuses_sound state =
    (\<forall>snapshot statuses index shard reported.
       snapshots_in_progress state snapshot = Some statuses
       \<longrightarrow> statuses (index, shard) = Some (Shard_success reported)
       \<longrightarrow> (\<exists>uuid. reported = Shard_generation uuid
                 \<and> reported_shard_sound
                       (blob_store state)
                       (safe_data state)
                       snapshot
                       index
                       shard
                       uuid))"

definition shard_generation_invariant :: "system_state \<Rightarrow> bool"
  where "shard_generation_invariant state =
    (written_shard_generations_sound state
     \<and> written_data_uuids_used state
     \<and> operation_data_sound state
     \<and> init_statuses_recorded state
     \<and> shard_records_listed state
     \<and> reported_statuses_sound state)"

lemma shard_generation_invariantE:
  assumes "shard_generation_invariant state"
  obtains "written_shard_generations_sound state" "written_data_uuids_used state"
    "operation_data_sound state" "init_statuses_recorded state" "shard_records_listed state"
    "reported_statuses_sound state"
  using assms by (simp add: shard_generation_invariant_def)

lemma shard_generation_invariantI:
  "written_shard_generations_sound state \<Longrightarrow> written_data_uuids_used state
    \<Longrightarrow> operation_data_sound state \<Longrightarrow> init_statuses_recorded state
    \<Longrightarrow> shard_records_listed state \<Longrightarrow> reported_statuses_sound state
    \<Longrightarrow> shard_generation_invariant state"
  by (simp add: shard_generation_invariant_def)

lemma shard_generation_invariant_initial:
  "initial_state state \<Longrightarrow> shard_generation_invariant state"
  by (simp add: initial_state_def shard_generation_invariant_def written_shard_generations_sound_def
      written_data_uuids_used_def operation_data_sound_def init_statuses_recorded_def
      shard_records_listed_def reported_statuses_sound_def)

end
