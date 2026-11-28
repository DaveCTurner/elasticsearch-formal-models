theory Shard_Snapshotter_Steps
  imports Shard_Snapshotter_Contract
begin

section \<open>The shard rules keep the guarantee\<close>

text \<open>
  The local-step obligation of the shard snapshotter's contract. A shard rule changes one record,
  the blobs of that shard's container and, for the report, that shard's status. The lemmas below
  say what the guarantee needs of such a change, once, and each rule supplies it.
\<close>

subsection \<open>The change of one record\<close>

lemma entries_agree_extends:
  assumes "record_entries_agree store operation" and "store_extends store store'"
  shows "record_entries_agree store' operation"
  using assms by (cases operation) (auto simp: store_extends_def)

text \<open>
  The clause of a record that a step does not move. The step only creates blobs outside the blobs
  the record names, keeps the record's shard assigned, and uses more UUIDs.
\<close>

lemma record_sound_extends:
  assumes "shard_record_sound key operation shared"
    and "store_extends (shared_store shared) (shared_store shared')"
    and "shared_used_uuids shared \<subseteq> shared_used_uuids shared'"
    and "\<And>snapshot index shard. shard_snapshot_target operation = (snapshot, index, shard)
           \<Longrightarrow> shard_pending (footprint_state shared) snapshot index shard
           \<Longrightarrow> shard_pending (footprint_state shared') snapshot index shard"
    and "\<And>blob_name. shared_store shared blob_name = None \<Longrightarrow> shared_store shared' blob_name \<noteq> None
           \<Longrightarrow> blob_name \<notin> shard_record_blobs operation"
  shows "shard_record_sound key operation shared'"
proof -
  from assms(1) have own: "shard_record_own_shard key operation"
    and position: "shard_position_integrity (footprint_state shared) operation"
    and entries: "record_entries_agree (shared_store shared) operation"
    and chosen: "shard_chosen_uuids operation \<subseteq> shared_used_uuids shared"
    by (simp_all add: shard_record_sound_def)
  have "shard_position_integrity (footprint_state shared') operation"
    by (rule shard_position_integrity_extends[OF position]) (use assms(2,4,5) in simp_all)
  with own entries_agree_extends[OF entries assms(2)] chosen assms(3)
  show ?thesis by (auto simp: shard_record_sound_def)
qed

text \<open>
  A step that sets the record at one key, creates blobs only in that key's container, leaves the
  statuses alone and only uses more UUIDs keeps the whole guarantee, given the clause of the new
  record. The new blob names and the written @{text "snap-"} blob are the rule's own business.
\<close>

lemma guarantee_after_record_step:
  assumes "shard_guarantee records shared"
    and "records' = records(key \<mapsto> new)"
    and "store_extends (shared_store shared) (shared_store shared')"
    and "shared_used_uuids shared \<subseteq> shared_used_uuids shared'"
    and "shared_in_progress shared' = shared_in_progress shared"
    and "\<not> shared_overwritten shared'"
    and "\<And>blob_name. shared_store shared blob_name = None \<Longrightarrow> shared_store shared' blob_name \<noteq> None
           \<Longrightarrow> blob_shard blob_name = Some key"
    and "\<And>blob_name uuid. shared_store shared blob_name = None \<Longrightarrow> shared_store shared' blob_name \<noteq> None
           \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> shared_used_uuids shared'"
    and "shard_record_sound key new shared'"
    and "\<And>old. records key = Some old \<Longrightarrow> shard_snapshot_target new = shard_snapshot_target old
                                        \<and> (shard_snapshot_written old \<longrightarrow> shard_snapshot_written new)"
    and "\<And>snapshot index shard.
           shared_store shared (Shard_snapshot_blob index shard snapshot) = None
           \<Longrightarrow> shared_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None
           \<Longrightarrow> shard_snapshot_target new = (snapshot, index, shard)
             \<and> shard_snapshot_written new
             \<and> key = (index, shard)"
  shows "shard_guarantee records' shared'"
proof -
  from assms(1) have owned: "pending_snapshot_blobs_owned records shared"
    and generations: "pending_generations_ok shared"
    and uuids: "shard_blobs_uuids_used shared"
    by (simp_all add: shard_guarantee_def)
  have sound': "\<And>other operation. records' other = Some operation
        \<Longrightarrow> shard_record_sound other operation shared'"
  proof -
    fix other operation
    assume other: "records' other = Some operation"
    show "shard_record_sound other operation shared'"
    proof (cases "other = key")
      case True
      with other assms(2) have "operation = new" by simp
      with True assms(9) show ?thesis by simp
    next
      case False
      with other assms(2) have old: "records other = Some operation" by simp
      from shard_guarantee_sound[OF assms(1) old] have sound: "shard_record_sound
                                                                   other
                                                                   operation
                                                                   shared" .
      then have own: "shard_record_own_shard other operation" by (simp add: shard_record_sound_def)
      show ?thesis
      proof (rule record_sound_extends[OF sound assms(3,4)])
        fix snapshot index shard
        assume "shard_pending (footprint_state shared) snapshot index shard"
        then show "shard_pending (footprint_state shared') snapshot index shard"
          using assms(5) by (simp add: shard_pending_def)
      next
        fix blob_name
        assume "shared_store shared blob_name = None" "shared_store shared' blob_name \<noteq> None"
        from assms(7)[OF this] False own show "blob_name \<notin> shard_record_blobs operation"
          by (auto simp: shard_record_own_shard_def)
      qed
    qed
  qed
  have owned': "pending_snapshot_blobs_owned records' shared'"
    unfolding pending_snapshot_blobs_owned_def
  proof (intro allI impI)
    fix snapshot statuses index shard previous
    assume in_progress: "shared_in_progress shared' snapshot = Some statuses"
      and status: "statuses (index, shard) = Some (Shard_init previous)"
      and present': "shared_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    show "\<exists>operation. records' (index, shard) = Some operation
                      \<and> shard_snapshot_target operation = (snapshot, index, shard)
                      \<and> shard_snapshot_written operation"
    proof (cases "shared_store shared (Shard_snapshot_blob index shard snapshot) = None")
      case True
      from assms(11)[OF True present'] show ?thesis using assms(2) by auto
    next
      case False
      from in_progress assms(5) have in_progress0: "shared_in_progress shared snapshot = Some statuses"
        by simp
      from owned in_progress0 status False obtain old where
        old: "records (index, shard) = Some old"
        and target: "shard_snapshot_target old = (snapshot, index, shard)"
        and written: "shard_snapshot_written old"
        unfolding pending_snapshot_blobs_owned_def by blast
      show ?thesis
      proof (cases "(index, shard) = key")
        case True
        with old assms(10) target written have "shard_snapshot_target new = (snapshot, index, shard)
                                                \<and> shard_snapshot_written new" by auto
        with True assms(2) show ?thesis by auto
      next
        case False
        with old assms(2) target written show ?thesis by auto
      qed
    qed
  qed
  have generations': "pending_generations_ok shared'"
    using generations shard_generation_blob_ok_extends[OF assms(3)] assms(5)
    unfolding pending_generations_ok_def by auto
  have uuids': "shard_blobs_uuids_used shared'"
    unfolding shard_blobs_uuids_used_def
  proof (intro allI impI)
    fix blob_name uuid
    assume present': "shared_store shared' blob_name \<noteq> None"
      and shard: "blob_shard blob_name \<noteq> None" and named: "blob_uuid blob_name = Some uuid"
    show "uuid \<in> shared_used_uuids shared'"
    proof (cases "shared_store shared blob_name = None")
      case True
      from assms(8)[OF True present' named] show ?thesis .
    next
      case False
      with uuids shard named have "uuid \<in> shared_used_uuids shared"
        unfolding shard_blobs_uuids_used_def by blast
      with assms(4) show ?thesis by blast
    qed
  qed
  from sound' owned' generations' uuids' assms(6) show ?thesis
    by (auto simp: shard_guarantee_def)
qed

text \<open>A step that only replaces one record, with the footprint unchanged.\<close>

lemma guarantee_after_record_only:
  assumes "shard_guarantee records shared" and "shard_record_sound key new shared"
    and "\<And>old. records key = Some old \<Longrightarrow> shard_snapshot_target new = shard_snapshot_target old
                                        \<and> (shard_snapshot_written old \<longrightarrow> shard_snapshot_written new)"
  shows "shard_guarantee (records(key \<mapsto> new)) shared"
proof -
  from assms(1) have "\<not> shared_overwritten shared" by (simp add: shard_guarantee_def)
  from guarantee_after_record_step[OF assms(1) refl store_extends_refl order_refl refl this _ _ assms(2,3)]
  show ?thesis by simp
qed

subsection \<open>One lemma per rule\<close>

text \<open>
  Each lemma is stated on the monolithic states, through the view: the guarantee of the view of
  the state before is the guarantee of the view of the state after. The proofs use only the
  clauses of the guarantee (the monolith's global invariant is not available to the view).
\<close>

abbreviation view_guarantee :: "repository_state \<Rightarrow> bool"
  where "view_guarantee state \<equiv> shard_guarantee (shard_in_flight state) (shared_of state)"

text \<open>
  @{text startNewShards}: the record starts at its first position. The shard is assigned (the
  status is @{const Shard_init}), and a previous generation blob is complete by the clause on
  assigned generations.
\<close>

lemma start_snapshot_shard_guarantee:
  assumes "view_guarantee state" and "start_snapshot_shard state state'"
  shows "view_guarantee state'"
proof -
  from assms(2) obtain snapshot index shard statuses previous where
    no_shard: "shard_in_flight state (index, shard) = None"
    and entry: "snapshots_in_progress state snapshot = Some statuses"
    and status: "statuses (index, shard) = Some (Shard_init previous)"
    and state': "state' = state\<lparr>
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> initial_shard_position snapshot index shard previous)\<rparr>"
    by (auto simp: start_snapshot_shard_def)
  have shared': "shared_of state' = shared_of state" using state' by (simp add: shared_of_def)
  have pending: "shard_pending (footprint_state (shared_of state)) snapshot index shard"
    using entry status by (auto simp: shard_pending_footprint shared_of_def)
  have position: "shard_position_integrity (footprint_state (shared_of state))
                    (initial_shard_position snapshot index shard previous)"
  proof (cases previous)
    case New_shard_generation
    with pending show ?thesis by (simp add: stored_data_blobs_def)
  next
    case (Shard_generation uuid)
    from assms(1) have "pending_generations_ok (shared_of state)" by (simp add: shard_guarantee_def)
    with entry status Shard_generation pending show ?thesis
      by (auto simp: pending_generations_ok_def shared_of_def)
  qed
  have own: "shard_record_own_shard (index, shard) (initial_shard_position
                                                        snapshot
                                                        index
                                                        shard
                                                        previous)"
    by (rule shard_record_own_shard_target[OF initial_shard_position_target])
  have sound: "shard_record_sound
                   (index, shard)
                   (initial_shard_position snapshot index shard previous)
                   (shared_of state)"
    unfolding shard_record_sound_def using own position by (cases previous) simp_all
  have "shard_guarantee ((shard_in_flight state)
                           ((index, shard) \<mapsto> initial_shard_position snapshot index shard previous))
                        (shared_of state)"
    using guarantee_after_record_only[OF assms(1) sound] no_shard by simp
  with state' shared' show ?thesis by simp
qed

text \<open>
  The read of the shard generation blob: the history it returns is the content of a blob whose data
  blobs are present, because the clause of the position says the blob is complete.
\<close>

lemma read_shard_generation_guarantee:
  assumes "view_guarantee state" and "read_shard_generation state state'"
  shows "view_guarantee state'"
proof -
  from assms(2) obtain snapshot index shard previous history repository_store' where
    current: "shard_in_flight state (index, shard) = Some (Read_shard_generation
                                                               snapshot
                                                               index
                                                               shard
                                                               previous)"
    and read: "(Blob_content (Shard_generation_content history), repository_store') \<in>
        read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := repository_store',
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> Write_shard_generation_blob
                                                 snapshot
                                                 index
                                                 shard
                                                 history)
    \<rparr>"
    unfolding read_shard_generation_def by blast
  from read_blob_store[OF read] have store': "repository_store' = blob_store state" .
  from read have content: "blob_store state (Shard_generation_blob index shard previous)
                            = Some (Shard_generation_content history)"
    by (cases "blob_store state (Shard_generation_blob index shard previous)")
      (auto simp: read_blob_def)
  have shared': "shared_of state' = shared_of state"
    using state' store' by (simp add: shared_of_def)
  from shard_guarantee_sound[OF assms(1) current] have old: "shard_record_sound
                                                                 (index, shard)
                                                                 (Read_shard_generation
                                                                      snapshot
                                                                      index
                                                                      shard
                                                                      previous)
                                                                 (shared_of state)" .
  then have own: "shard_record_own_shard (index, shard)
                    (Read_shard_generation snapshot index shard previous)"
    and pending: "shard_pending (footprint_state (shared_of state)) snapshot index shard"
    and ok: "shard_generation_blob_ok (blob_store state) index shard previous"
    by (simp_all add: shard_record_sound_def shared_of_def)
  from ok content have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (blob_store state)"
    by (auto simp: shard_generation_blob_ok_def)
  have sound: "shard_record_sound
                   (index, shard)
                   (Write_shard_generation_blob snapshot index shard history)
                   (shared_of state)"
    using own pending present
    by (auto simp: shard_record_sound_def shard_record_own_shard_def shared_of_def)
  have "shard_guarantee ((shard_in_flight state)
          ((index, shard) \<mapsto> Write_shard_generation_blob snapshot index shard history))
        (shared_of state)"
    using guarantee_after_record_only[OF assms(1) sound] current by simp
  with state' shared' show ?thesis by simp
qed

text \<open>
  The write of the new shard generation blob (@{text doSnapshotShard}, before any data blob). Its
  name has a fresh UUID, so no blob is overwritten, and the data blobs it lists are present
  (reused) or outstanding (new, and absent because their UUIDs are fresh).
\<close>

lemma write_shard_generation_blob_guarantee:
  assumes "view_guarantee state" and "write_shard_generation_blob state state'"
  shows "view_guarantee state'"
proof -
  from assms(2) obtain snapshot index shard history new_generation reused new_files response
    repository_store' where
    current: "shard_in_flight state (index, shard)
              = Some (Write_shard_generation_blob snapshot index shard history)"
    and reused: "reused \<subseteq> listed_files history"
    and fresh_generation: "new_generation \<notin> used_uuids state"
    and fresh_files: "data_file_uuid ` new_files \<inter> used_uuids state = {}"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
            (Shard_generation_content
               (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files)))
            (blob_store state)"
    and state': "state' = state\<lparr>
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
                           \<or> blob_store state (Shard_generation_blob index shard new_generation) \<noteq> None),
      used_uuids       := used_uuids state \<union> insert new_generation (data_file_uuid ` new_files)
    \<rparr>"
    unfolding write_shard_generation_blob_def by blast
  define entries where "entries = with_added_snapshot
                                      history
                                      (snapshot_name_of snapshot)
                                      (reused \<union> new_files)"
  define outstanding where "outstanding = {uuid. Stored_file uuid \<in> new_files}"
  define new where "new = Write_data_blobs
                              snapshot
                              index
                              shard
                              new_generation
                              (reused \<union> new_files)
                              outstanding"
  from write_blob_overwrite[OF written] have store':
    "repository_store' = (blob_store state)
        (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries)"
    by (simp add: entries_def)
  from assms(1) have uuids: "shard_blobs_uuids_used (shared_of state)"
    and "\<not> shared_overwritten (shared_of state)"
    by (simp_all add: shard_guarantee_def)
  then have no_overwrite: "\<not> blob_overwritten state" by (simp add: shared_of_def)
  have absent_generation: "blob_store state (Shard_generation_blob index shard new_generation) = None"
  proof (rule ccontr)
    assume "blob_store state (Shard_generation_blob index shard new_generation) \<noteq> None"
    with uuids fresh_generation show False
      by (auto simp: shard_blobs_uuids_used_def shared_of_def)
  qed
  have absent_data: "\<And>uuid. uuid \<in> outstanding \<Longrightarrow> blob_store state (Data_blob index shard uuid) = None"
  proof (rule ccontr)
    fix uuid
    assume member: "uuid \<in> outstanding" and present: "blob_store state (Data_blob index shard uuid) \<noteq> None"
    from uuids present have "uuid \<in> used_uuids state"
      by (auto simp: shard_blobs_uuids_used_def shared_of_def)
    moreover from member have "uuid \<in> data_file_uuid ` new_files"
      unfolding outstanding_def by (auto intro: image_eqI[of uuid data_file_uuid "Stored_file uuid"])
    ultimately show False using fresh_files by blast
  qed
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Write_shard_generation_blob snapshot index shard history)
         (shared_of state)" .
  then have pending: "shard_pending (footprint_state (shared_of state)) snapshot index shard"
    and present: "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (blob_store state)"
    by (simp_all add: shard_record_sound_def shared_of_def)
  have shared': "shared_of state' =
      \<lparr>
        shared_store       = (blob_store state)
                  (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries),
        shared_in_progress = snapshots_in_progress state,
        shared_used_uuids  = used_uuids state \<union> insert new_generation (data_file_uuid ` new_files),
        shared_overwritten = blob_overwritten state
      \<rparr>"
    using state' store' absent_generation no_overwrite by (simp add: shared_of_def)
  have pending': "shard_pending (footprint_state (shared_of state')) snapshot index shard"
    using pending shared' by (simp add: shard_pending_footprint shared_of_def)
  have entries_name: "entries (snapshot_name_of snapshot) = Some (reused \<union> new_files)"
    by (simp add: entries_def with_added_snapshot_def)
  have listed: "listed_files entries \<subseteq> listed_files history \<union> (reused \<union> new_files)"
    unfolding entries_def by (rule listed_files_with_added_snapshot_subset)
  have covered: "stored_data_blobs index shard (listed_files entries)
      \<subseteq> present_blobs ((blob_store state)
            (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries))
         \<union> Data_blob index shard ` outstanding"
  proof
    fix blob_name
    assume "blob_name \<in> stored_data_blobs index shard (listed_files entries)"
    then obtain uuid where name: "blob_name = Data_blob index shard uuid"
      and member: "Stored_file uuid \<in> listed_files entries" by (auto simp: stored_data_blobs_def)
    with listed have "Stored_file uuid \<in> listed_files history
                      \<or> Stored_file uuid \<in> reused
                      \<or> Stored_file uuid \<in> new_files" by auto
    then show "blob_name \<in> present_blobs ((blob_store state)
        (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries))
        \<union> Data_blob index shard ` outstanding"
    proof (elim disjE)
      assume "Stored_file uuid \<in> listed_files history"
      with present name show ?thesis by (auto simp: stored_data_blobs_def present_blobs_def)
    next
      assume "Stored_file uuid \<in> reused"
      with reused present name show ?thesis by (auto simp: stored_data_blobs_def present_blobs_def)
    next
      assume "Stored_file uuid \<in> new_files"
      with name show ?thesis by (auto simp: outstanding_def)
    qed
  qed
  have absent_outstanding: "\<forall>uuid \<in> outstanding. ((blob_store state)
      (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries))
        (Data_blob index shard uuid) = None"
    using absent_data by simp
  have store_state': "shared_store (shared_of state') = (blob_store state)
      (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries)"
    using shared' by simp
  have files_listed: "reused \<union> new_files \<subseteq> listed_files entries"
    unfolding entries_def by (rule listed_files_with_added_snapshot_files)
  have position: "shard_position_integrity (footprint_state (shared_of state')) new"
    unfolding new_def shard_position_integrity.simps footprint_state_simps
  proof (intro conjI)
    show "shard_pending (footprint_state (shared_of state')) snapshot index shard" by (rule pending')
    show "\<exists>entries'. shared_store (shared_of state') (Shard_generation_blob
                                                          index
                                                          shard
                                                          new_generation)
                     =
                      Some (Shard_generation_content entries')
                     \<and> reused \<union> new_files \<subseteq> listed_files entries'
                     \<and> stored_data_blobs index shard (listed_files entries')
                       \<subseteq> present_blobs (shared_store (shared_of state')) \<union> Data_blob index shard ` outstanding"
      using store_state' files_listed covered by (intro exI[of _ entries]) simp
    show "\<forall>uuid \<in> outstanding. shared_store (shared_of state') (Data_blob index shard uuid) = None"
      using store_state' absent_outstanding by simp
  qed
  have chosen: "shard_chosen_uuids new \<subseteq> shared_used_uuids (shared_of state')"
  proof -
    have "outstanding \<subseteq> data_file_uuid ` new_files"
      unfolding outstanding_def by (auto intro: image_eqI[of _ data_file_uuid "Stored_file _"])
    then show ?thesis unfolding new_def using shared' by auto
  qed
  have own: "shard_record_own_shard (index, shard) new"
    by (rule shard_record_own_shard_target) (simp add: new_def)
  have entries_agree: "record_entries_agree (shared_store (shared_of state')) new"
    unfolding new_def using shared' entries_name by auto
  have sound: "shard_record_sound (index, shard) new (shared_of state')"
    using own position chosen entries_agree by (simp add: shard_record_sound_def)
  have records': "shard_in_flight state' = (shard_in_flight state)((index, shard) \<mapsto> new)"
    using state' by (simp add: new_def outstanding_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'])
    show "store_extends (shared_store (shared_of state)) (shared_store (shared_of state'))"
      using shared' absent_generation by (simp add: shared_of_def store_extends_write)
    show "shared_used_uuids (shared_of state) \<subseteq> shared_used_uuids (shared_of state')"
      using shared' by (auto simp: shared_of_def)
    show "shared_in_progress (shared_of state') = shared_in_progress (shared_of state)"
      using shared' by (simp add: shared_of_def)
    show "\<not> shared_overwritten (shared_of state')" using shared' no_overwrite by simp
    show "\<And>blob_name. shared_store (shared_of state) blob_name = None
            \<Longrightarrow> shared_store (shared_of state') blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"
      using shared' by (auto simp: shared_of_def split: if_splits)
    show "\<And>blob_name uuid. shared_store (shared_of state) blob_name = None
            \<Longrightarrow> shared_store (shared_of state') blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid
            \<Longrightarrow> uuid \<in> shared_used_uuids (shared_of state')"
      using shared' by (auto simp: shared_of_def split: if_splits)
    show "shard_record_sound (index, shard) new (shared_of state')" by (rule sound)
    show "\<And>old. shard_in_flight state (index, shard) = Some old
            \<Longrightarrow> shard_snapshot_target new = shard_snapshot_target old
              \<and> (shard_snapshot_written old \<longrightarrow> shard_snapshot_written new)"
      using current by (simp add: new_def)
    show "\<And>other_snapshot other_index other_shard.
            shared_store (shared_of state) (Shard_snapshot_blob
                                                other_index
                                                other_shard
                                                other_snapshot)
            =
             None
            \<Longrightarrow> shared_store (shared_of state')
                  (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None
            \<Longrightarrow> shard_snapshot_target new = (other_snapshot, other_index, other_shard)
              \<and> shard_snapshot_written new
              \<and> (index, shard) = (other_index, other_shard)"
      using shared' by (auto simp: shared_of_def split: if_splits)
  qed
qed

text \<open>
  The upload of one data blob (@{text snapshotFile}). The blob is outstanding, so absent, and the
  UUID in its name is one the record has chosen, hence used.
\<close>

lemma write_data_blob_guarantee:
  assumes "view_guarantee state" and "write_data_blob state state'"
  shows "view_guarantee state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files outstanding uuid response repository_store' where
    current: "shard_in_flight state (index, shard)
              = Some (Write_data_blobs snapshot index shard new_generation files outstanding)"
    and member: "uuid \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (blob_store state)"
    and state': "state' = state\<lparr>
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
    \<rparr>"
    unfolding write_data_blob_def by blast
  from write_blob_overwrite[OF written] have store':
    "repository_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)" by simp
  define new where "new = Write_data_blobs
                              snapshot
                              index
                              shard
                              new_generation
                              files
                              (outstanding - {uuid})"
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Write_data_blobs snapshot index shard new_generation files outstanding)
         (shared_of state)" .
  then obtain entries where
    pending: "shard_pending (footprint_state (shared_of state)) snapshot index shard"
    and content: "blob_store state (Shard_generation_blob index shard new_generation)
                  = Some (Shard_generation_content entries)"
    and listed: "files \<subseteq> listed_files entries"
    and covered: "stored_data_blobs index shard (listed_files entries)
                  \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding"
    and absent: "\<forall>uuid \<in> outstanding. blob_store state (Data_blob index shard uuid) = None"
    and chosen: "insert new_generation outstanding \<subseteq> used_uuids state"
    unfolding shard_record_sound_def by (auto simp: shared_of_def)
  from old obtain entries' where entries_agree:
    "blob_store state (Shard_generation_blob index shard new_generation) = Some (Shard_generation_content entries')
     \<and> entries' (snapshot_name_of snapshot) = Some files"
    unfolding shard_record_sound_def by (auto simp: shared_of_def)
  from old have own: "shard_record_own_shard (index, shard)
                       (Write_data_blobs snapshot index shard new_generation files outstanding)"
    by (simp add: shard_record_sound_def)
  from assms(1) have "\<not> shared_overwritten (shared_of state)" by (simp add: shard_guarantee_def)
  then have not_overwritten: "\<not> blob_overwritten state" by (simp add: shared_of_def)
  from absent member have absent_uuid: "blob_store state (Data_blob index shard uuid) = None" by blast
  have shared': "shared_of state' =
      \<lparr>
        shared_store       = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content),
        shared_in_progress = snapshots_in_progress state,
        shared_used_uuids  = used_uuids state,
        shared_overwritten = blob_overwritten state
      \<rparr>"
    using state' store' absent_uuid not_overwritten by (simp add: shared_of_def)
  have store_state': "shared_store (shared_of state')
      = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)" using shared' by simp
  have pending': "shard_pending (footprint_state (shared_of state')) snapshot index shard"
    using pending shared' by (simp add: shard_pending_footprint shared_of_def)
  have position: "shard_position_integrity (footprint_state (shared_of state')) new"
    unfolding new_def shard_position_integrity.simps footprint_state_simps
  proof (intro conjI)
    show "shard_pending (footprint_state (shared_of state')) snapshot index shard" by (rule pending')
    show "\<exists>entries. shared_store (shared_of state') (Shard_generation_blob
                                                         index
                                                         shard
                                                         new_generation)
                    =
                     Some (Shard_generation_content entries)
                    \<and> files \<subseteq> listed_files entries
                    \<and> stored_data_blobs index shard (listed_files entries)
                      \<subseteq> present_blobs (shared_store (shared_of state'))
                        \<union> Data_blob index shard ` (outstanding - {uuid})"
      using store_state' content listed covered
      by (intro exI[of _ entries]) (auto simp: present_blobs_def)
    show "\<forall>uuid' \<in> outstanding - {uuid}.
            shared_store (shared_of state') (Data_blob index shard uuid') = None"
      using store_state' absent by auto
  qed
  have entries_agree': "record_entries_agree (shared_store (shared_of state')) new"
    unfolding new_def using store_state' entries_agree by auto
  have sound: "shard_record_sound (index, shard) new (shared_of state')"
    using own position entries_agree' chosen shared'
    by (auto simp: shard_record_sound_def new_def shard_record_own_shard_def)
  have records': "shard_in_flight state' = (shard_in_flight state)((index, shard) \<mapsto> new)"
    using state' by (simp add: new_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'])
    show "store_extends (shared_store (shared_of state)) (shared_store (shared_of state'))"
      using shared' absent_uuid by (simp add: shared_of_def store_extends_write)
    show "shared_used_uuids (shared_of state) \<subseteq> shared_used_uuids (shared_of state')"
      using shared' by (simp add: shared_of_def)
    show "shared_in_progress (shared_of state') = shared_in_progress (shared_of state)"
      using shared' by (simp add: shared_of_def)
    show "\<not> shared_overwritten (shared_of state')" using shared' not_overwritten by simp
    show "\<And>blob_name. shared_store (shared_of state) blob_name = None
            \<Longrightarrow> shared_store (shared_of state') blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"
      using shared' by (auto simp: shared_of_def split: if_splits)
    show "\<And>blob_name uuid'. shared_store (shared_of state) blob_name = None
            \<Longrightarrow> shared_store (shared_of state') blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid'
            \<Longrightarrow> uuid' \<in> shared_used_uuids (shared_of state')"
      using shared' chosen member by (auto simp: shared_of_def split: if_splits)
    show "shard_record_sound (index, shard) new (shared_of state')" by (rule sound)
    show "\<And>old. shard_in_flight state (index, shard) = Some old
            \<Longrightarrow> shard_snapshot_target new = shard_snapshot_target old
              \<and> (shard_snapshot_written old \<longrightarrow> shard_snapshot_written new)"
      using current by (simp add: new_def)
    show "\<And>other_snapshot other_index other_shard.
            shared_store (shared_of state) (Shard_snapshot_blob
                                                other_index
                                                other_shard
                                                other_snapshot)
            =
             None
            \<Longrightarrow> shared_store (shared_of state')
                  (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None
            \<Longrightarrow> shard_snapshot_target new = (other_snapshot, other_index, other_shard)
              \<and> shard_snapshot_written new
              \<and> (index, shard) = (other_index, other_shard)"
      using shared' by (auto simp: shared_of_def split: if_splits)
  qed
qed

text \<open>
  The shard-level @{text "snap-"} blob, once every data blob is written. The blob is absent: the
  status is still @{const Shard_init} and the record has not written it. It lists the files of the
  snapshot, all present.
\<close>

lemma write_shard_snapshot_blob_guarantee:
  assumes "view_guarantee state" and "write_shard_snapshot_blob state state'"
  shows "view_guarantee state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files response repository_store' where
    current: "shard_in_flight state (index, shard)
              = Some (Write_data_blobs snapshot index shard new_generation files {})"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Report_shard_generation
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    unfolding write_shard_snapshot_blob_def by blast
  from write_blob_overwrite[OF written] have store':
    "repository_store' = (blob_store state)
        (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)" by simp
  define moved where "moved = Report_shard_generation snapshot index shard new_generation"
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Write_data_blobs snapshot index shard new_generation files {})
         (shared_of state)" .
  then obtain entries where
    pending: "shard_pending (footprint_state (shared_of state)) snapshot index shard"
    and content: "blob_store state (Shard_generation_blob index shard new_generation)
                  = Some (Shard_generation_content entries)"
    and listed: "files \<subseteq> listed_files entries"
    and covered: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs (blob_store state)"
    and chosen: "new_generation \<in> used_uuids state"
    unfolding shard_record_sound_def by (auto simp: shared_of_def)
  from old obtain entries' where entries_agree:
    "blob_store state (Shard_generation_blob index shard new_generation)
       = Some (Shard_generation_content entries')
     \<and> entries' (snapshot_name_of snapshot) = Some files"
    unfolding shard_record_sound_def by (auto simp: shared_of_def)
  from old have own: "shard_record_own_shard (index, shard)
                       (Write_data_blobs snapshot index shard new_generation files {})"
    by (simp add: shard_record_sound_def)
  from assms(1) have owned: "pending_snapshot_blobs_owned (shard_in_flight state) (shared_of state)"
    and "\<not> shared_overwritten (shared_of state)"
    by (simp_all add: shard_guarantee_def)
  then have not_overwritten: "\<not> blob_overwritten state" by (simp add: shared_of_def)
  have absent_snapshot: "blob_store state (Shard_snapshot_blob index shard snapshot) = None"
  proof (rule ccontr)
    assume present: "blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    from pending obtain statuses previous where
      in_progress: "shared_in_progress (shared_of state) snapshot = Some statuses"
      and status: "statuses (index, shard) = Some (Shard_init previous)"
      by (auto simp: shard_pending_footprint)
    from present have present': "shared_store (shared_of state)
                                   (Shard_snapshot_blob index shard snapshot) \<noteq> None"
      by (simp add: shared_of_def)
    from owned[unfolded pending_snapshot_blobs_owned_def, rule_format, OF in_progress status present']
      current show False by (auto simp: shared_of_def)
  qed
  have shared': "shared_of state' =
      \<lparr>
        shared_store       = (blob_store state)
                  (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files),
        shared_in_progress = snapshots_in_progress state,
        shared_used_uuids  = used_uuids state,
        shared_overwritten = blob_overwritten state
      \<rparr>"
    using state' store' absent_snapshot not_overwritten by (simp add: shared_of_def)
  have store_state': "shared_store (shared_of state')
      = (blob_store state)(Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    using shared' by simp
  have pending': "shard_pending (footprint_state (shared_of state')) snapshot index shard"
    using pending shared' by (simp add: shard_pending_footprint shared_of_def)
  have position: "shard_position_integrity (footprint_state (shared_of state')) moved"
    unfolding moved_def shard_position_integrity.simps footprint_state_simps
  proof (intro conjI)
    show "shard_pending (footprint_state (shared_of state')) snapshot index shard" by (rule pending')
    show "shard_generation_blob_ok (shared_store (shared_of state')) index shard new_generation"
      using store_state' content covered
      by (auto simp: shard_generation_blob_ok_def present_blobs_def)
    show "shard_snapshot_blob_ok (shared_store (shared_of state')) index shard snapshot"
    proof -
      have "stored_data_blobs index shard files \<subseteq> stored_data_blobs
                                                      index
                                                      shard
                                                      (listed_files entries)"
        using listed by (auto simp: stored_data_blobs_def)
      with covered show ?thesis
        using store_state' by (auto simp: shard_snapshot_blob_ok_def present_blobs_def)
    qed
  qed
  have entries_agree': "record_entries_agree (shared_store (shared_of state')) moved"
    unfolding moved_def using store_state' entries_agree by auto
  have sound: "shard_record_sound (index, shard) moved (shared_of state')"
    using own position entries_agree' chosen shared'
    by (auto simp: shard_record_sound_def moved_def shard_record_own_shard_def)
  have records': "shard_in_flight state' = (shard_in_flight state)((index, shard) \<mapsto> moved)"
    using state' by (simp add: moved_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'])
    show "store_extends (shared_store (shared_of state)) (shared_store (shared_of state'))"
      using shared' absent_snapshot by (simp add: shared_of_def store_extends_write)
    show "shared_used_uuids (shared_of state) \<subseteq> shared_used_uuids (shared_of state')"
      using shared' by (simp add: shared_of_def)
    show "shared_in_progress (shared_of state') = shared_in_progress (shared_of state)"
      using shared' by (simp add: shared_of_def)
    show "\<not> shared_overwritten (shared_of state')" using shared' not_overwritten by simp
    show "\<And>blob_name. shared_store (shared_of state) blob_name = None
            \<Longrightarrow> shared_store (shared_of state') blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"
      using shared' by (auto simp: shared_of_def split: if_splits)
    show "\<And>blob_name uuid. shared_store (shared_of state) blob_name = None
            \<Longrightarrow> shared_store (shared_of state') blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid
            \<Longrightarrow> uuid \<in> shared_used_uuids (shared_of state')"
      using shared' by (auto simp: shared_of_def split: if_splits)
    show "shard_record_sound (index, shard) moved (shared_of state')" by (rule sound)
    show "\<And>old. shard_in_flight state (index, shard) = Some old
            \<Longrightarrow> shard_snapshot_target moved = shard_snapshot_target old
              \<and> (shard_snapshot_written old \<longrightarrow> shard_snapshot_written moved)"
      using current by (simp add: moved_def)
    show "\<And>other_snapshot other_index other_shard.
            shared_store (shared_of state) (Shard_snapshot_blob
                                                other_index
                                                other_shard
                                                other_snapshot)
            =
             None
            \<Longrightarrow> shared_store (shared_of state')
                  (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None
            \<Longrightarrow> shard_snapshot_target moved = (other_snapshot, other_index, other_shard)
              \<and> shard_snapshot_written moved
              \<and> (index, shard) = (other_index, other_shard)"
      using shared' by (auto simp: shared_of_def moved_def split: if_splits)
  qed
qed

text \<open>
  The report (@{text notifySuccessfulSnapshotShard}): the status of the shard becomes
  @{const Shard_success} and the record is removed. Every other record keeps its shard assigned,
  because a record's key is its own shard, and no other status is touched.
\<close>

lemma report_shard_generation_guarantee:
  assumes "view_guarantee state" and "report_shard_generation state state'"
  shows "view_guarantee state'"
proof -
  from assms(2) obtain snapshot index shard new succeeded in_progress' where
    current: "shard_in_flight state (index, shard) = Some (Report_shard_generation
                                                               snapshot
                                                               index
                                                               shard
                                                               new)"
    and task: "(succeeded, in_progress') = report_shard_success_task
                                               snapshot
                                               index
                                               shard
                                               (Shard_generation new)
                                               (snapshots_in_progress state)"
    and state': "state' = state\<lparr>
      snapshots_in_progress := in_progress',
      shard_in_flight       := (shard_in_flight state)((index, shard) := None)
    \<rparr>"
    unfolding report_shard_generation_def by blast
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Report_shard_generation snapshot index shard new)
         (shared_of state)" .
  then have pending: "shard_pending (footprint_state (shared_of state)) snapshot index shard"
    by (simp add: shard_record_sound_def)
  then obtain statuses previous where
    in_progress: "snapshots_in_progress state snapshot = Some statuses"
    and status: "statuses (index, shard) = Some (Shard_init previous)"
    by (auto simp: shard_pending_footprint shared_of_def)
  from task in_progress status have in_progress'_def: "in_progress' = (snapshots_in_progress state)
      (snapshot \<mapsto> statuses((index, shard) \<mapsto> Shard_success (Shard_generation new)))"
    by (simp add: report_shard_success_task_def)
  have shared': "shared_of state' = \<lparr>
    shared_store       = blob_store state,
    shared_in_progress = (snapshots_in_progress state)
      (snapshot \<mapsto> statuses((index, shard) \<mapsto> Shard_success (Shard_generation new))),
    shared_used_uuids  = used_uuids state,
    shared_overwritten = blob_overwritten state
  \<rparr>"
    using state' in_progress'_def by (simp add: shared_of_def)
  have records': "shard_in_flight state' = (shard_in_flight state)((index, shard) := None)"
    using state' by simp
  from assms(1) have owned: "pending_snapshot_blobs_owned (shard_in_flight state) (shared_of state)"
    and generations: "pending_generations_ok (shared_of state)"
    and uuids: "shard_blobs_uuids_used (shared_of state)"
    and no_overwrite: "\<not> shared_overwritten (shared_of state)"
    by (simp_all add: shard_guarantee_def)
  have init_before: "\<And>other_snapshot other_statuses other_index other_shard other_previous.
      shared_in_progress (shared_of state') other_snapshot = Some other_statuses
      \<Longrightarrow> other_statuses (other_index, other_shard) = Some (Shard_init other_previous)
      \<Longrightarrow> \<exists>before. shared_in_progress (shared_of state) other_snapshot = Some before
                 \<and> before (other_index, other_shard) = Some (Shard_init other_previous)
                 \<and> ((other_index, other_shard) = (index, shard) \<longrightarrow> other_snapshot \<noteq> snapshot)"
  proof -
    fix other_snapshot other_statuses other_index other_shard other_previous
    assume "shared_in_progress (shared_of state') other_snapshot = Some other_statuses"
      and "other_statuses (other_index, other_shard) = Some (Shard_init other_previous)"
    then show "\<exists>before. shared_in_progress (shared_of state) other_snapshot = Some before
                        \<and> before (other_index, other_shard) = Some (Shard_init other_previous)
                        \<and> ((other_index, other_shard) = (index, shard) \<longrightarrow> other_snapshot \<noteq> snapshot)"
      using shared' in_progress by (auto simp: shared_of_def split: if_splits)
  qed
  have sound': "\<And>other operation. shard_in_flight state' other = Some operation
        \<Longrightarrow> shard_record_sound other operation (shared_of state')"
  proof -
    fix other operation
    assume "shard_in_flight state' other = Some operation"
    with records' have old_other: "shard_in_flight state other = Some operation"
      and different: "other \<noteq> (index, shard)" by (auto split: if_splits)
    from shard_guarantee_sound[OF assms(1) old_other]
    have sound: "shard_record_sound other operation (shared_of state)" .
    then have own: "shard_record_own_shard other operation" by (simp add: shard_record_sound_def)
    show "shard_record_sound other operation (shared_of state')"
    proof (rule record_sound_extends[OF sound])
      show "store_extends (shared_store (shared_of state)) (shared_store (shared_of state'))"
        using shared' by (simp add: shared_of_def store_extends_refl)
      show "shared_used_uuids (shared_of state) \<subseteq> shared_used_uuids (shared_of state')"
        using shared' by (simp add: shared_of_def)
      show "\<And>blob_name. shared_store (shared_of state) blob_name = None
              \<Longrightarrow> shared_store (shared_of state') blob_name \<noteq> None
              \<Longrightarrow> blob_name \<notin> shard_record_blobs operation"
        using shared' by (simp add: shared_of_def)
      fix other_snapshot other_index other_shard
      assume target: "shard_snapshot_target operation = (other_snapshot, other_index, other_shard)"
        and "shard_pending
                 (footprint_state (shared_of state))
                 other_snapshot
                 other_index
                 other_shard"
      then obtain before previous' where
        before: "shared_in_progress (shared_of state) other_snapshot = Some before"
        and before_status: "before (other_index, other_shard) = Some (Shard_init previous')"
        by (auto simp: shard_pending_footprint)
      from shard_record_own_shard_key[OF own target] different
      have "(other_index, other_shard) \<noteq> (index, shard)" by simp
      with before before_status shared' in_progress
      show "shard_pending
                (footprint_state (shared_of state'))
                other_snapshot
                other_index
                other_shard"
        by (auto simp: shard_pending_footprint shared_of_def split: if_splits)
    qed
  qed
  have owned': "pending_snapshot_blobs_owned (shard_in_flight state') (shared_of state')"
    unfolding pending_snapshot_blobs_owned_def
  proof (intro allI impI)
    fix other_snapshot other_statuses other_index other_shard other_previous
    assume in_progress': "shared_in_progress (shared_of state') other_snapshot = Some other_statuses"
      and status': "other_statuses (other_index, other_shard) = Some (Shard_init other_previous)"
      and present: "shared_store (shared_of state')
                      (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None"
    from init_before[OF in_progress' status'] obtain before where
      before: "shared_in_progress (shared_of state) other_snapshot = Some before"
      and before_status: "before (other_index, other_shard) = Some (Shard_init other_previous)"
      and not_reported: "(other_index, other_shard) = (index, shard) \<longrightarrow> other_snapshot \<noteq> snapshot"
      by blast
    from present shared' have present0: "shared_store (shared_of state)
        (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None"
      by (simp add: shared_of_def)
    from owned[unfolded pending_snapshot_blobs_owned_def, rule_format, OF before before_status present0]
    obtain operation where operation: "shard_in_flight state (other_index, other_shard) = Some operation"
      and target: "shard_snapshot_target operation = (other_snapshot, other_index, other_shard)"
      and written: "shard_snapshot_written operation" by blast
    have different: "(other_index, other_shard) \<noteq> (index, shard)"
    proof
      assume same: "(other_index, other_shard) = (index, shard)"
      with operation current have "operation = Report_shard_generation snapshot index shard new" by simp
      with target same have "other_snapshot = snapshot" by simp
      with not_reported same show False by simp
    qed
    with operation target written records' show "\<exists>operation. shard_in_flight state'
        (other_index, other_shard) = Some operation
                                                             \<and> shard_snapshot_target operation = (other_snapshot, other_index, other_shard)
                                                             \<and> shard_snapshot_written operation" by auto
  qed
  have generations': "pending_generations_ok (shared_of state')"
    unfolding pending_generations_ok_def
  proof (intro allI impI)
    fix other_snapshot other_statuses other_index other_shard uuid
    assume in_progress': "shared_in_progress (shared_of state') other_snapshot = Some other_statuses"
      and status': "other_statuses (other_index, other_shard) = Some (Shard_init (Shard_generation uuid))"
    from init_before[OF in_progress' status'] obtain before where
      "shared_in_progress (shared_of state) other_snapshot = Some before"
      "before (other_index, other_shard) = Some (Shard_init (Shard_generation uuid))" by blast
    with generations show "shard_generation_blob_ok
                               (shared_store (shared_of state'))
                               other_index
                               other_shard
                               uuid"
      using shared' by (auto simp: pending_generations_ok_def shared_of_def)
  qed
  have uuids': "shard_blobs_uuids_used (shared_of state')"
    using uuids shared' by (simp add: shard_blobs_uuids_used_def shared_of_def)
  have no_overwrite': "\<not> shared_overwritten (shared_of state')"
    using no_overwrite shared' by (simp add: shared_of_def)
  show ?thesis
    unfolding shard_guarantee_def
    using sound' owned' generations' uuids' no_overwrite' by blast
qed

subsection \<open>The three obligations and the guarantee in every reachable state\<close>

lemma shard_guarantee_initial: "shard_snapshotter.guarantee_initial shard_guarantee"
  unfolding shard_snapshotter.guarantee_initial_def
proof (intro allI impI)
  fix records shared
  assume "shard_initial records shared"
  then obtain state where "initial_state state" and "shard_in_flight state = records"
    and "shared_of state = shared" by (auto simp: shard_initial_def)
  then show "shard_guarantee records shared"
    by (auto simp: initial_state_def shard_guarantee_def shared_of_def pending_snapshot_blobs_owned_def
        pending_generations_ok_def shard_blobs_uuids_used_def)
qed

lemma shard_step_guarantee:
  assumes "view_guarantee state" and "shard_step state state'"
  shows "view_guarantee state'"
  using assms unfolding shard_step_def
  by (auto intro: start_snapshot_shard_guarantee read_shard_generation_guarantee
      write_shard_generation_blob_guarantee write_data_blob_guarantee
      write_shard_snapshot_blob_guarantee report_shard_generation_guarantee)

lemma shard_guarantee_local_step: "shard_snapshotter.guarantee_local_step shard_guarantee"
  unfolding shard_snapshotter.guarantee_local_step_def shard_snapshotter.local_step_def
    shard_snapshotter_step_def
proof (intro allI impI)
  fix records shared records' shared'
  assume "shard_guarantee records shared"
    and "\<exists>event state state'.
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
                   \<and> report_shard_generation state state'))"
  then obtain event state state' where
    state: "shard_in_flight state = records" "shared_of state = shared"
    and state': "shard_in_flight state' = records'" "shared_of state' = shared'"
    and step: "shard_step state state'"
    unfolding shard_step_def by blast
  with \<open>shard_guarantee records shared\<close> have "view_guarantee state" by simp
  from shard_step_guarantee[OF this step] state' show "shard_guarantee records' shared'" by simp
qed

lemma shard_guarantee_environment_step:
  "shard_snapshotter.guarantee_environment_step shard_guarantee"
  unfolding shard_snapshotter.guarantee_environment_step_def
  using shard_guarantee_after_rely by blast

text \<open>The guarantee holds in every reachable composite state of the shard snapshotter.\<close>

theorem shard_guarantee_holds:
  "shard_snapshotter.reachable_state records shared \<Longrightarrow> shard_guarantee records shared"
  using shard_snapshotter.guarantee_holds[OF shard_guarantee_initial shard_guarantee_local_step
      shard_guarantee_environment_step] .

end
