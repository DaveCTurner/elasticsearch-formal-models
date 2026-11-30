theory Restore_Snapshot_Guarantees
  imports Restore_Snapshot_Steps
begin

section \<open>The restore guarantees\<close>

text \<open>
  The three obligations of the framework, the guarantee in every reachable state, and the named
  guarantees of the contract as consequences of it:

  \<^item> RS-G1: no step writes or removes a blob (no step changes the shared state at all);
  \<^item> RS-G2: every read a restore may perform next is of a blob in the footprint
    @{const restore_protects}, which is present, so the read finds it. This is what
    @{text restore_reads_succeed} needs of the component;
  \<^item> RS-G3: the blobs a restore reads are of the kinds of @{const restore_read_blob}, disjoint from
    the kinds the finalize cleanup removes, and they are the derived-name blobs of the snapshot, the
    index metadata blobs of its requested indices and the data blobs that the shard-level
    @{text "snap-"} blobs of its shards name;
  \<^item> RS-G4: any number of restores run at once, each step touches one of them and the footprint is the
    union of theirs;
  \<^item> RS-G5: the metadata blobs of a snapshot may be replaced by another valid capture between two
    restores, and the rely lets a blob that no restore still has to read be replaced by anything.

  The footprint (D14) is stated and proved stable in @{text Restore_Snapshot_Rely}
  (@{text restore_protects_stable_after_rely}) and in @{text Restore_Snapshot_Steps}
  (@{text restore_step_guarantee_and_footprint}: it only shrinks as the restores advance, and a start
  adds the footprint of the new restore). The failure outcome of a restore is not modelled.
\<close>

subsection \<open>The three obligations and the guarantee in every reachable state\<close>

lemma restore_guarantee_initial: "restore.guarantee_initial restore_guarantee"
  unfolding restore.guarantee_initial_def
  by (auto simp: restore_initial_def restore_guarantee_def restore_runs_wellformed_def
      restore_protects_present_def restore_protects_def)

lemma restore_guarantee_local_step: "restore.guarantee_local_step restore_guarantee"
  unfolding restore.guarantee_local_step_def restore.local_step_def
  using restore_step_guarantee by blast

lemma restore_guarantee_environment_step: "restore.guarantee_environment_step restore_guarantee"
  unfolding restore.guarantee_environment_step_def
  using restore_guarantee_after_rely by blast

text \<open>The guarantee holds in every reachable composite state of the restore component.\<close>

theorem restore_guarantee_holds:
  "restore.reachable_state local shared \<Longrightarrow> restore_guarantee local shared"
  using restore.guarantee_holds[OF restore_guarantee_initial restore_guarantee_local_step
      restore_guarantee_environment_step] .

subsection \<open>RS-G1: read-only\<close>

text \<open>No step writes or removes a blob: the shared state is the same after any step.\<close>

lemma rs_g1_read_only:
  assumes "restore_step local shared event local' shared'"
  shows "shared' = shared" and "restore_store shared' = restore_store shared"
  using restore_step_shared[OF assms] by simp_all

subsection \<open>RS-G2: every read finds its blob\<close>

lemma restore_run_next_reads_protected:
  "restore_run_next_reads run \<subseteq> restore_run_protects repository_store run"
proof (cases "restore_run_master run")
  case Read_snapshot_info
  then show ?thesis
    by (auto simp: restore_run_next_reads_def restore_run_protects_def restore_master_protects_def
        Let_def)
next
  case Read_global_metadata
  then show ?thesis
    by (auto simp: restore_run_next_reads_def restore_run_protects_def restore_master_protects_def
        Let_def)
next
  case (Read_index_metadata outstanding)
  then show ?thesis
    by (auto simp: restore_run_next_reads_def restore_run_protects_def restore_master_protects_def
        Let_def)
next
  case Restoring_shards
  show ?thesis
  proof
    fix blob_name
    assume "blob_name \<in> restore_run_next_reads run"
    with Restoring_shards obtain key where member:
      "blob_name \<in> (case restore_run_shards run key of
                       None \<Rightarrow> {}
                     | Some Load_shard_snapshot \<Rightarrow>
                         {Shard_snapshot_blob (fst key) (snd key) (restore_run_snapshot run)}
                     | Some (Restore_files outstanding) \<Rightarrow>
                         {Data_blob (fst key) (snd key) uuid | uuid. uuid \<in> outstanding})"
      by (auto simp: restore_run_next_reads_def Let_def)
    have "blob_name \<in> restore_shard_protects
                          repository_store
                          (restore_run_snapshot run)
                          (fst key)
                          (snd key)
                          (restore_pending_shard run key)"
      using member Restoring_shards
      by (cases "restore_run_shards run key")
        (auto simp: restore_pending_shard_def restore_shard_protects_def
          split: restore_shard_position.splits)
    then show "blob_name \<in> restore_run_protects repository_store run"
      unfolding restore_run_protects_def by (intro UnI2 UN_I[of key]) simp_all
  qed
qed

text \<open>Every blob the next step of a restore may read is in the footprint.\<close>

lemma restore_next_reads_protected:
  "restore_next_reads local \<subseteq> restore_protects local shared"
proof
  fix blob_name
  assume "blob_name \<in> restore_next_reads local"
  then obtain key run where has_run: "restore_runs local key = Some run"
    and member: "blob_name \<in> restore_run_next_reads run"
    unfolding restore_next_reads_def by (auto split: option.splits)
  from member restore_run_next_reads_protected[of run "restore_store shared"]
  have "blob_name \<in> restore_run_protects (restore_store shared) run" by blast
  with restore_protects_run[OF has_run] show "blob_name \<in> restore_protects local shared" by blast
qed

text \<open>
  RS-G2: in every reachable state every blob a restore may read next is present, so the read finds
  it. This is the component-level fact that @{text restore_reads_succeed} needs: the next read is of
  a blob of the footprint, and the footprint is present.
\<close>

lemma rs_g2_next_reads_present:
  assumes "restore.reachable_state local shared"
  shows "restore_next_reads local \<subseteq> present_blobs (restore_store shared)"
proof -
  from restore_guarantee_holds[OF assms] have "restore_protects_present local shared"
    by (simp add: restore_guarantee_def)
  with restore_next_reads_protected[of local shared]
  show ?thesis
    by (auto simp: restore_protects_present_def)
qed

lemma rs_g2_read_finds_blob:
  assumes "restore.reachable_state local shared" and "restore_runs local key = Some run"
    and "blob_name \<in> restore_run_next_reads run"
  shows "restore_store shared blob_name \<noteq> None" and "blob_name \<in> restore_protects local shared"
proof -
  from assms(2,3) have "blob_name \<in> restore_next_reads local"
    unfolding restore_next_reads_def by (intro UN_I[of key]) simp_all
  with rs_g2_next_reads_present[OF assms(1)] restore_next_reads_protected[of local shared]
  show "restore_store shared blob_name \<noteq> None" and "blob_name \<in> restore_protects local shared"
    by (auto simp: present_blobs_def)
qed

subsection \<open>RS-G3: the kinds of blob a restore reads\<close>

text \<open>
  The kind of every blob a restore may read or still relies on is a kind of
  @{const restore_read_blob}, and so is not a kind the finalize cleanup removes.
\<close>

lemma restore_run_next_reads_kind:
  assumes "blob_name \<in> restore_run_next_reads run"
  shows "restore_read_blob blob_name"
proof (cases "restore_run_master run")
  case Restoring_shards
  with assms obtain key where member:
    "blob_name \<in> (case restore_run_shards run key of
                     None \<Rightarrow> {}
                   | Some Load_shard_snapshot \<Rightarrow>
                       {Shard_snapshot_blob (fst key) (snd key) (restore_run_snapshot run)}
                   | Some (Restore_files outstanding) \<Rightarrow>
                       {Data_blob (fst key) (snd key) uuid | uuid. uuid \<in> outstanding})"
    by (auto simp: restore_run_next_reads_def Let_def)
  then show ?thesis
    by (cases "restore_run_shards run key")
      (auto split: restore_shard_position.splits)
next
  case (Read_index_metadata outstanding)
  with assms show ?thesis
    by (auto simp: restore_run_next_reads_def Let_def restore_index_metadata_blobs_def)
qed (use assms in \<open>auto simp: restore_run_next_reads_def Let_def\<close>)

lemma rs_g3_read_kinds:
  assumes "blob_name \<in> restore_next_reads local"
  shows "restore_read_blob blob_name" and "\<not> cleanup_blob blob_name"
    and "\<forall>generation. blob_name \<noteq> Index_generation_blob generation"
    and "\<forall>index shard uuid. blob_name \<noteq> Shard_generation_blob index shard uuid"
proof -
  from assms obtain key run where "blob_name \<in> restore_run_next_reads run"
    unfolding restore_next_reads_def by (auto split: option.splits)
  then have kind: "restore_read_blob blob_name" by (rule restore_run_next_reads_kind)
  show "restore_read_blob blob_name" by (rule kind)
  with restore_read_blob_not_cleanup_blob show "\<not> cleanup_blob blob_name" by blast
  show "\<forall>generation. blob_name \<noteq> Index_generation_blob generation" using kind by auto
  show "\<forall>index shard uuid. blob_name \<noteq> Shard_generation_blob index shard uuid" using kind by auto
qed

text \<open>
  The same for the whole footprint: every blob a restore still relies on is of a kind a restore reads,
  so none is a root generation blob or a shard generation blob. The removal tails therefore have
  nothing to skip that the finalize cleanup's own kinds could name.
\<close>

lemma restore_protects_kind:
  assumes "blob_name \<in> restore_protects local shared"
  shows "restore_read_blob blob_name"
proof -
  from assms obtain key run where has_run: "restore_runs local key = Some run"
    and member: "blob_name \<in> restore_run_protects (restore_store shared) run"
    unfolding restore_protects_def by (auto split: option.splits)
  from member consider (master) "blob_name \<in> restore_master_protects run"
    | (shards) other where "blob_name \<in> restore_shard_protects
                                            (restore_store shared)
                                            (restore_run_snapshot run)
                                            (fst other)
                                            (snd other)
                                            (restore_pending_shard run other)"
    unfolding restore_run_protects_def by auto
  then show ?thesis
  proof cases
    case master
    then show ?thesis
      by (auto simp: restore_master_protects_def Let_def restore_index_metadata_blobs_def
          split: restore_master_position.splits if_splits)
  next
    case (shards other)
    then show ?thesis
      by (cases "restore_pending_shard run other")
        (auto simp: restore_shard_protects_def blob_children_def stored_data_blobs_def
          split: restore_shard_position.splits option.splits blob_content.splits)
  qed
qed

text \<open>
  What a read is of, in terms of the snapshot: the next read of a well-formed restore is of a blob that
  the repository data it resolved the snapshot in references for the snapshot (the root
  @{text "snap-"} and @{text "meta-"} blobs, the index metadata blobs of requested indices, the
  shard-level @{text "snap-"} blobs of its shards), or of a data blob of one of its shards named by the
  shard-level @{text "snap-"} blob that was read for it (the ghost @{const restore_run_named}).
\<close>

lemma rs_g3_next_read_named:
  assumes "restore_run_wellformed run" and "blob_name \<in> restore_run_next_reads run"
  shows "blob_name \<in> snapshot_references (restore_run_data run) (restore_run_snapshot run)
         \<or> (\<exists>index shard uuid. blob_name = Data_blob index shard uuid
                               \<and> (index, shard) \<in> snapshot_shards (restore_run_data run) (restore_run_snapshot run)
                               \<and> fst (index, shard) \<in> restore_run_indices run
                               \<and> uuid \<in> restore_run_named run (index, shard))"
proof (cases "restore_run_master run")
  case Restoring_shards
  with assms(2) obtain key where member:
    "blob_name \<in> (case restore_run_shards run key of
                     None \<Rightarrow> {}
                   | Some Load_shard_snapshot \<Rightarrow>
                       {Shard_snapshot_blob (fst key) (snd key) (restore_run_snapshot run)}
                   | Some (Restore_files outstanding) \<Rightarrow>
                       {Data_blob (fst key) (snd key) uuid | uuid. uuid \<in> outstanding})"
    by (auto simp: restore_run_next_reads_def Let_def)
  from assms(1) have keys0: "\<forall>key. restore_run_shards run key \<noteq> None \<longrightarrow> key \<in> restore_shard_keys run"
    and named0: "\<forall>key outstanding. restore_run_shards run key = Some (Restore_files outstanding)
                   \<longrightarrow> outstanding \<subseteq> restore_run_named run key"
    unfolding restore_run_wellformed_def by blast+
  from keys0 have keys: "restore_run_shards run key \<noteq> None \<Longrightarrow> key \<in> restore_shard_keys run" by blast
  from named0 have named: "\<And>outstanding. restore_run_shards run key = Some (Restore_files outstanding)
                  \<Longrightarrow> outstanding \<subseteq> restore_run_named run key" by blast
  show ?thesis
  proof (cases "restore_run_shards run key")
    case None
    with member show ?thesis by simp
  next
    case (Some position)
    with keys have in_keys: "key \<in> restore_shard_keys run" by simp
    then have shard: "key \<in> snapshot_shards (restore_run_data run) (restore_run_snapshot run)"
      and indexed: "fst key \<in> restore_run_indices run"
      by (simp_all add: restore_shard_keys_def)
    show ?thesis
    proof (cases position)
      case Load_shard_snapshot
      with member Some shard show ?thesis
        by (auto simp: snapshot_references_def)
    next
      case (Restore_files outstanding)
      with member Some named[of outstanding] shard indexed
      show ?thesis
        by (cases key) auto
    qed
  qed
next
  case Read_snapshot_info
  with assms(2) show ?thesis
    by (auto simp: restore_run_next_reads_def Let_def snapshot_references_def)
next
  case Read_global_metadata
  with assms(2) show ?thesis
    by (auto simp: restore_run_next_reads_def Let_def snapshot_references_def)
next
  case (Read_index_metadata outstanding)
  with assms(2) show ?thesis
    by (auto simp: restore_run_next_reads_def Let_def restore_index_metadata_blobs_def
        snapshot_references_def)
qed

text \<open>
  The ghost of named data blobs changes only when a shard-level @{text "snap-"} blob is read, and then
  it takes the stored data blobs of the content the read returned (the content of that blob in the
  store at that step, one valid capture per read).
\<close>

lemma rs_g3_named_by_shard_snapshot:
  assumes "restore_step local shared event local' shared'"
    and "restore_runs local key = Some run" and "restore_runs local' key = Some run'"
  shows "restore_run_named run' = restore_run_named run
         \<or> (\<exists>index shard files.
              restore_store shared (Shard_snapshot_blob index shard (restore_run_snapshot run))
                = Some (Shard_snapshot_content files)
              \<and> restore_run_named run' =
                  (restore_run_named run)((index, shard) := {uuid. Stored_file uuid \<in> files}))"
  using assms(1)
proof (cases rule: restore_step_cases)
  case (start snapshot indices include_global_state expected)
  with assms(2,3) show ?thesis
    by (auto simp: restore_start_def restore_new_run_def split: if_splits)
next
  case (finish other other_run)
  with assms(2,3) show ?thesis by (auto simp: restore_finish_def split: if_splits)
next
  case (snapshot_info other)
  with assms(2,3) show ?thesis by (auto simp: restore_read_snapshot_info_def split: if_splits)
next
  case (global_metadata other)
  with assms(2,3) show ?thesis by (auto simp: restore_read_global_metadata_def split: if_splits)
next
  case (index_metadata other index)
  with assms(2,3) show ?thesis by (auto simp: restore_read_index_metadata_def split: if_splits)
next
  case (start_shards other)
  with assms(2,3) show ?thesis by (auto simp: restore_start_shards_def split: if_splits)
next
  case (shard_snapshot other index shard)
  then obtain other_run files where has_run: "restore_runs local other = Some other_run"
    and read: "restore_read
                   (Shard_snapshot_blob index shard (restore_run_snapshot other_run))
                   (Shard_snapshot_content files)
                   shared
                   shared'"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (other \<mapsto> other_run\<lparr>
                                restore_run_shards := (restore_run_shards other_run)
                                                        ((index, shard) \<mapsto> Restore_files {uuid. Stored_file uuid \<in> files}),
                                restore_run_named  := (restore_run_named other_run)
                                                        ((index, shard) := {uuid. Stored_file uuid \<in> files})
                              \<rparr>)
                          \<rparr>"
    by (auto simp: restore_read_shard_snapshot_def)
  from read have content: "restore_store shared
                             (Shard_snapshot_blob index shard (restore_run_snapshot other_run))
                           = Some (Shard_snapshot_content files)"
    by (simp add: restore_read_iff)
  show ?thesis
  proof (cases "key = other")
    case True
    with has_run assms(2) have "other_run = run" by simp
    with True local' assms(3) content show ?thesis
      by (intro disjI2 exI[of _ index] exI[of _ shard] exI[of _ files]) auto
  next
    case False
    with local' assms(2,3) show ?thesis by simp
  qed
next
  case (data_blob other index shard uuid)
  with assms(2,3) show ?thesis by (auto simp: restore_read_data_blob_def split: if_splits)
qed

subsection \<open>RS-G4: any number of restores at once\<close>

text \<open>
  A step changes at most one restore (a start adds one, a finish removes one, a read moves one), and
  the footprint of the restores in flight is the union of their footprints (the definition of
  @{const restore_protects}), so restores do not see each other. The guarantee holds for any number of them.
\<close>

lemma rs_g4_one_restore_per_step:
  assumes "restore_step local shared event local' shared'"
  shows "\<exists>key. \<forall>other. other \<noteq> key \<longrightarrow> restore_runs local' other = restore_runs local other"
  using assms
proof (cases rule: restore_step_cases)
  case (start snapshot indices include_global_state expected)
  then show ?thesis by (auto simp: restore_start_def)
next
  case (finish key run)
  then show ?thesis by (auto simp: restore_finish_def)
next
  case (snapshot_info key)
  then show ?thesis by (auto simp: restore_read_snapshot_info_def)
next
  case (global_metadata key)
  then show ?thesis by (auto simp: restore_read_global_metadata_def)
next
  case (index_metadata key index)
  then show ?thesis by (auto simp: restore_read_index_metadata_def)
next
  case (start_shards key)
  then show ?thesis by (auto simp: restore_start_shards_def)
next
  case (shard_snapshot key index shard)
  then show ?thesis by (auto simp: restore_read_shard_snapshot_def)
next
  case (data_blob key index shard uuid)
  then show ?thesis by (auto simp: restore_read_data_blob_def)
qed

text \<open>A restore's footprint is part of the footprint of the restores in flight.\<close>

lemma rs_g4_run_footprint_included:
  "restore_runs local key = Some run \<Longrightarrow>
    restore_run_protects (restore_store shared) run \<subseteq> restore_protects local shared"
  by (rule restore_protects_run)

text \<open>
  A start adds the footprint of the new restore and leaves those of the others as they were, and the
  new footprint is present.
\<close>

lemma restore_start_adds_one_footprint:
  assumes "restore_start snapshot indices include_global_state expected local shared local' shared'"
  shows "\<exists>key run. restore_runs local key = None
                   \<and> restore_runs local' = (restore_runs local)(key \<mapsto> run)
                   \<and> restore_protects local' shared'
                       \<subseteq> restore_protects local shared \<union> restore_run_protects (restore_store shared) run
                   \<and> restore_run_protects (restore_store shared) run \<subseteq> present_blobs (restore_store shared)"
proof -
  from assms obtain key repository_data where fresh: "restore_runs local key = None"
    and restorable: "restorable_data (restore_store shared) repository_data snapshot"
    and shared': "shared' = shared"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> restore_new_run
                                         snapshot
                                         repository_data
                                         include_global_state
                                         indices)
                          \<rparr>"
    by (auto simp: restore_start_def)
  from restore_protects_insert[OF fresh, where local' = local' and shared = shared
      and run' = "restore_new_run snapshot repository_data include_global_state indices"] local'
  have "restore_protects local' shared
          \<subseteq> restore_protects local shared
            \<union> restore_run_protects (restore_store shared)
                (restore_new_run snapshot repository_data include_global_state indices)"
    by simp
  moreover have "restore_run_protects (restore_store shared)
                   (restore_new_run snapshot repository_data include_global_state indices)
                 \<subseteq> present_blobs (restore_store shared)"
    by (rule restore_new_run_protects_present[OF restorable])
  ultimately show ?thesis
    using fresh local' shared' by (intro exI[of _ key] exI conjI) auto
qed

subsection \<open>RS-G5: metadata may change between restores\<close>

text \<open>
  What the rely says of a blob a restore does not rely on: nothing. In particular with no restore in
  flight (between two restores of a snapshot) every change of the store satisfies the rely, so the
  metadata blobs of the snapshot may be replaced by another valid capture (A9). During a restore the
  rely lets any blob of the footprint that is not a shard-level @{text "snap-"} blob be replaced as long
  as it stays present. What is left to A9: that each capture is a valid one, and that a read returns
  one whole capture. The model has no structure for the contents of metadata blobs, so both are
  assumptions of the model: a read returns the content the store holds at its step
  (@{text restore_read_iff}).
\<close>

lemma restore_protects_no_runs:
  assumes "restore_runs local = Map.empty"
  shows "restore_protects local shared = {}"
  using assms by (simp add: restore_protects_def)

lemma rs_g5_between_restores:
  assumes "restore_runs local = Map.empty"
  shows "restore_rely local shared shared'"
  using restore_protects_no_runs[OF assms]
  by (simp add: restore_rely_def rely_restore_protected_present_def
      rely_restore_shard_snapshots_unchanged_def)

lemma rs_g5_unprotected_blob_replaceable:
  assumes "blob_name \<notin> restore_protects local shared"
    and "restore_protects_present local shared"
    and "restore_store shared' = (restore_store shared)(blob_name := content)"
  shows "restore_rely local shared shared'"
  using assms
  by (auto simp: restore_rely_def rely_restore_protected_present_def
      rely_restore_shard_snapshots_unchanged_def restore_protects_present_def present_blobs_def)

lemma rs_g5_metadata_blob_replaceable:
  assumes "restore_protects_present local shared"
    and "\<forall>index shard snapshot. blob_name \<noteq> Shard_snapshot_blob index shard snapshot"
    and "content \<noteq> Partial_blob_content"
    and "restore_store shared' = (restore_store shared)(blob_name \<mapsto> content)"
  shows "restore_rely local shared shared'"
  using assms
  by (auto simp: restore_rely_def rely_restore_protected_present_def
      rely_restore_shard_snapshots_unchanged_def restore_protects_present_def present_blobs_def)

end
