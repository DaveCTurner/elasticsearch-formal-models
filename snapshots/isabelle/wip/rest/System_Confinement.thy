theory System_Confinement
  imports "System_Chosen_Generations"
begin

section \<open>A protected blob lies in the container of a live index\<close>

text \<open>
  Lemma P: every blob of the protected set that lies in an index container is in the container of
  an index of @{const live_indices}. The footprints of the components name only blobs of the
  indices their state names (the shard records, the finalize and delete positions, the restore
  runs, the snapshot_statuses' entries), or blobs that the data they hold reaches (and the data is
  well-formed, @{const data_wellformed}).
\<close>

subsection \<open>The shard snapshotter\<close>

lemma record_relied_blobs_index:
  assumes "blob_name \<in> record_relied_blobs store operation" and "blob_index blob_name = Some index"
  shows "\<exists>snapshot_id shard. shard_position_target operation = (snapshot_id, index, shard)"
  using assms
  by (cases operation)
    (auto simp: stored_data_blobs_def dest: blob_children_index)

lemma shard_protects_index:
  assumes "shard_guarantee records shared" and "blob_name \<in> shard_protects records shared"
    and "blob_index blob_name = Some index"
  shows "\<exists>shard. records (index, shard) \<noteq> None"
proof -
  from assms(2) obtain key operation where operation: "records key = Some operation"
    and relied: "blob_name \<in> record_relied_blobs (shard_store shared) operation"
    by (auto simp: shard_protects_def split: option.splits)
  from record_relied_blobs_index[OF relied assms(3)]
  obtain snapshot_id shard where target: "shard_position_target operation = (snapshot_id, index, shard)"
    by blast
  from assms(1) operation have "shard_record_matches_key key operation"
    using shard_guarantee_sound[OF assms(1) operation] by (simp add: shard_record_sound_def)
  from shard_record_matches_key_key[OF this target] operation
  show ?thesis by auto
qed

subsection \<open>The restores\<close>

lemma restore_shard_protects_index:
  assumes "blob_name \<in> restore_shard_protects store snapshot_id index shard position"
    and "blob_index blob_name = Some other"
  shows "other = index"
  using assms
  by (cases position)
    (auto simp: restore_shard_protects_def split: restore_shard_position.splits
      dest: blob_children_index)

lemma restore_pending_shard_index:
  assumes "restore_run_wellformed run" and "restore_pending_shard run key \<noteq> None"
  shows "fst key \<in> restore_run_indices run"
proof (cases "restore_run_master run = Restoring_shards")
  case True
  with assms(2) have "restore_run_shards run key \<noteq> None" by (simp add: restore_pending_shard_def)
  moreover have "\<forall>key. restore_run_shards run key \<noteq> None \<longrightarrow> key \<in> restore_shard_keys run"
    using assms(1) unfolding restore_run_wellformed_def by blast
  ultimately have "key \<in> restore_shard_keys run" by blast
  then show ?thesis by (auto simp: restore_shard_keys_def)
next
  case False
  with assms(2) have "key \<in> restore_shard_keys run"
    by (auto simp: restore_pending_shard_def split: if_splits)
  then show ?thesis by (auto simp: restore_shard_keys_def)
qed

lemma restore_run_protects_index:
  assumes "restore_run_wellformed run" and "blob_name \<in> restore_run_protects store run"
    and "blob_index blob_name = Some index"
  shows "index \<in> restore_run_indices run"
proof -
  from assms(2) have "blob_name \<in> restore_master_protects run
                      \<or> (\<exists>key. blob_name \<in> restore_shard_protects
                                               store
                                               (restore_run_snapshot run)
                                               (fst key)
                                               (snd key)
                                               (restore_pending_shard run key))"
    by (auto simp: restore_run_protects_def)
  then show ?thesis
  proof
    assume master: "blob_name \<in> restore_master_protects run"
    from assms(1) have outstanding: "\<And>outstanding. restore_run_master run = Read_index_metadata outstanding
        \<Longrightarrow> outstanding \<subseteq> restore_run_indices run"
      by (auto simp: restore_run_wellformed_def)
    show ?thesis
    proof (cases "restore_run_master run")
      case Read_snapshot_info
      with master assms(3) show ?thesis
        by (auto simp: restore_master_protects_def restore_index_metadata_blobs_def Let_def split: if_splits)
    next
      case Read_global_metadata
      with master assms(3) show ?thesis
        by (auto simp: restore_master_protects_def restore_index_metadata_blobs_def Let_def split: if_splits)
    next
      case (Read_index_metadata outstanding)
      with master assms(3) outstanding[OF Read_index_metadata]
      show ?thesis
        by (auto simp: restore_master_protects_def restore_index_metadata_blobs_def Let_def split: if_splits)
    next
      case Restoring_shards
      with master show ?thesis by (simp add: restore_master_protects_def Let_def)
    qed
  next
    assume "\<exists>key. blob_name \<in> restore_shard_protects
                                  store
                                  (restore_run_snapshot run)
                                  (fst key)
                                  (snd key)
                                  (restore_pending_shard run key)"
    then obtain key where shard: "blob_name \<in> restore_shard_protects
                                                  store
                                                  (restore_run_snapshot run)
                                                  (fst key)
                                                  (snd key)
                                                  (restore_pending_shard run key)" by blast
    from restore_shard_protects_index[OF shard assms(3)]
    have same: "index = fst key" by simp
    from shard have "restore_pending_shard run key \<noteq> None"
      by (auto simp: restore_shard_protects_def split: option.splits restore_shard_position.splits)
    from restore_pending_shard_index[OF assms(1) this] same
    show ?thesis by simp
  qed
qed

subsection \<open>The data in the register\<close>

lemma data_in_live_indices:
  assumes "link_data_wellformed sys"
    and "repository_data_at (system_store (system_common sys)) (generation (system_metadata (system_common sys)))
           = Some data"
    and "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
    and "blob_index blob_name = Some index"
  shows "index \<in> live_indices sys"
proof -
  from assms(1) assms(2) have "data_wellformed data" by (simp add: link_data_wellformed_def)
  from reachable_blobs_index[OF this assms(3,4)] assms(2)
  have "index \<in> register_indices sys" by (simp add: register_indices_def safe_data_indices_def)
  then show ?thesis by (simp add: live_indices_def)
qed

lemma expected_footprint_index:
  assumes "link_data_wellformed sys" and "expected = generation (system_metadata (system_common sys))"
    and "blob_name \<in> (case repository_data_at (system_store (system_common sys)) expected of
                          None \<Rightarrow> {}
                        | Some data \<Rightarrow>
                            (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
                            \<union> reachable_blobs (system_store (system_common sys)) data)"
    and "blob_index blob_name = Some index"
  shows "index \<in> live_indices sys"
proof (cases "repository_data_at (system_store (system_common sys)) expected")
  case None
  with assms(3) show ?thesis by simp
next
  case (Some data)
  with assms(3,4) have "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
    by (auto split: if_splits)
  from data_in_live_indices[OF assms(1) _ this assms(4)] Some assms(2)
  show ?thesis by simp
qed

lemma snapshot_status_blobs_member:
  assumes "blob_name \<in> snapshot_status_blobs store statuses"
  shows "\<exists>snapshot_id snapshot_status_index snapshot_status_shard uuid.
           Init_shard_snapshot_status
               snapshot_id
               snapshot_status_index
               snapshot_status_shard
               (Shard_generation uuid) \<in> statuses
           \<and> (blob_name = Shard_generation_blob snapshot_status_index snapshot_status_shard uuid
              \<or> blob_name \<in> blob_children store (Shard_generation_blob
                                                     snapshot_status_index
                                                     snapshot_status_shard
                                                     uuid))"
proof -
  from assms obtain status where member: "status \<in> statuses"
    and single: "blob_name \<in> snapshot_status_blobs store {status}" by (auto simp: snapshot_status_blobs_def)
  show ?thesis
  proof (cases status)
    case (Init_shard_snapshot_status snapshot_id snapshot_status_index snapshot_status_shard previous)
    then show ?thesis
    proof (cases previous)
      case New_shard_generation
      with Init_shard_snapshot_status single show ?thesis by (simp add: snapshot_status_blobs_def)
    next
      case (Shard_generation uuid)
      with Init_shard_snapshot_status single member
      show ?thesis by (auto simp: snapshot_status_blobs_def)
    qed
  next
    case (Abort_shard_snapshot_status snapshot_id snapshot_status_index snapshot_status_shard)
    with single show ?thesis by (simp add: snapshot_status_blobs_def)
  next
    case (Clone_shard_status snapshot_id source_id snapshot_status_index snapshot_status_shard)
    with single show ?thesis by (simp add: snapshot_status_blobs_def)
  qed
qed

subsection \<open>Lemma P\<close>

lemma protected_blob_index_live:
  assumes shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and restore_g: "restore_guarantee (system_restore sys) (restore_view (system_common sys))"
    and live: "live_set_base sys"
    and protected: "blob_name \<in> system_protected (removal_shared_of sys)"
    and indexed: "blob_index blob_name = Some index"
  shows "index \<in> live_indices sys"
proof -
  from live have clinks: "container_links sys" and links: "snapshot_links sys"
    and wellformed: "link_data_wellformed sys" by (simp_all add: live_set_base_def)
  from clinks have statuses: "link_snapshot_statuses_init sys" and root_data: "link_root_data sys"
    and register: "link_register_safe sys" and expected: "link_expected_safe sys"
    by (simp_all add: container_links_def)
  from links have finalize_slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    by (simp_all add: snapshot_links_def)
  from wellformed have finalize_wellformed: "finalize_data_wellformed (system_finalize sys)"
    and delete_wellformed: "delete_data_wellformed (system_delete sys)" by (simp_all add: link_data_wellformed_def)
  note expected_register = expected_is_register_generation[OF register expected]
  from protected have "blob_name \<in> snapshot_status_blobs (system_store (system_common sys)) (system_snapshot_statuses (system_common sys))
                       \<or> blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
                       \<or> blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))
                       \<or> blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
                       \<or> blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))
                       \<or> blob_name \<in> restore_protects (system_restore sys) (restore_view (system_common sys))"
    by (simp add: system_protected_views)
  then show ?thesis
  proof (elim disjE)
    assume "blob_name \<in> snapshot_status_blobs (system_store (system_common sys)) (system_snapshot_statuses (system_common sys))"
    from snapshot_status_blobs_member[OF this]
    obtain snapshot_id snapshot_status_index snapshot_status_shard uuid where
      status: "Init_shard_snapshot_status
                   snapshot_id
                   snapshot_status_index
                   snapshot_status_shard
                   (Shard_generation uuid)
                 \<in> system_snapshot_statuses (system_common sys)"
      and "blob_name = Shard_generation_blob snapshot_status_index snapshot_status_shard uuid
           \<or> blob_name \<in> blob_children (system_store (system_common sys))
                          (Shard_generation_blob snapshot_status_index snapshot_status_shard uuid)" by blast
    then have bm: "blob_name
                   = Shard_generation_blob snapshot_status_index snapshot_status_shard uuid
                   \<or> blob_name \<in> blob_children (system_store (system_common sys))
                                  (Shard_generation_blob
                                       snapshot_status_index
                                       snapshot_status_shard
                                       uuid)" by blast
    from bm have "snapshot_status_index = index"
    proof
      assume "blob_name = Shard_generation_blob snapshot_status_index snapshot_status_shard uuid"
      with indexed show ?thesis by simp
    next
      assume "blob_name \<in> blob_children (system_store (system_common sys))
                              (Shard_generation_blob
                                   snapshot_status_index
                                   snapshot_status_shard
                                   uuid)"
      from blob_children_index[OF this] indexed show ?thesis by simp
    qed
    moreover from statuses[unfolded link_snapshot_statuses_init_def, rule_format, OF status]
    have "snapshot_status_index \<in> entry_indices (system_sip sys)"
      by (auto simp: entry_indices_def has_active_def)
    ultimately show ?thesis by (auto simp: live_indices_def)
  next
    assume "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))"
    from shard_protects_index[OF shard_g this indexed]
    show ?thesis by (auto simp: live_indices_def shard_record_indices_def)
  next
    assume root: "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))"
    then have "blob_name \<in> root_kept_roots (generation (system_metadata (system_common sys)))
               \<or> blob_name \<in> safe_generation_blobs (system_store (system_common sys))
                                 (generation (system_metadata (system_common sys)))
               \<or> blob_name \<in> unresolved_blobs (system_store (system_common sys)) (system_metadata (system_common sys))
               \<or> blob_name \<in> inflight_blobs
                                 (system_root sys)
                                 (system_store (system_common sys))
                                 (system_metadata (system_common sys))
               \<or> blob_name \<in> root_write_references (system_store (system_common sys)) (root_operation (system_root sys))"
      by (auto simp: root_protects_def root_view_def)
    then show ?thesis
    proof (elim disjE)
      assume "blob_name \<in> root_kept_roots (generation (system_metadata (system_common sys)))"
      with indexed show ?thesis by (auto simp: root_kept_roots_def)
    next
      assume "blob_name \<in> safe_generation_blobs (system_store (system_common sys))
                              (generation (system_metadata (system_common sys)))"
      then obtain data where data: "repository_data_at (system_store (system_common sys))
                                      (generation (system_metadata (system_common sys))) = Some data"
        and reach: "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
        by (auto simp: safe_generation_blobs_def split: option.splits)
      from data_in_live_indices[OF wellformed data reach indexed]
      show ?thesis .
    next
      assume "blob_name \<in> unresolved_blobs (system_store (system_common sys)) (system_metadata (system_common sys))"
      then obtain root_generation data where
        range: "generation (system_metadata (system_common sys)) < root_generation
                \<and> root_generation \<le> pending_generation (system_metadata (system_common sys))"
        and data: "repository_data_at (system_store (system_common sys)) root_generation = Some data"
        and reach: "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
        by (auto simp: unresolved_blobs_def safe_generation_blobs_def split: option.splits)
      from wellformed data have "data_wellformed data" by (simp add: link_data_wellformed_def)
      from reachable_blobs_index[OF this reach indexed] data range
      show ?thesis
        by (auto simp: live_indices_def unresolved_data_indices_def safe_data_indices_def)
    next
      assume "blob_name \<in> inflight_blobs
                              (system_root sys)
                              (system_store (system_common sys))
                              (system_metadata (system_common sys))"
      then obtain root_generation data where
        range: "generation (system_metadata (system_common sys)) < root_generation
                \<and> root_generation \<le> pending_generation (system_metadata (system_common sys))"
        and flight: "(root_generation, data) \<in> root_inflight (system_root sys)"
        and reach: "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
        by (auto simp: inflight_blobs_def)
      from wellformed flight have "data_wellformed data" by (simp add: link_data_wellformed_def)
      from reachable_blobs_index[OF this reach indexed] flight range
      show ?thesis by (auto simp: live_indices_def inflight_data_indices_def)
    next
      assume "blob_name \<in> root_write_references (system_store (system_common sys)) (root_operation (system_root sys))"
      then obtain operation data where operation: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some data"
        and reach: "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
        by (auto simp: root_write_references_def split: option.splits)
      from root_data[unfolded link_root_data_def, rule_format, OF operation written]
      show ?thesis
      proof
        assume "\<exists>snapshot_id expected existing.
                  system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                  snapshot_id
                                                  expected
                                                  existing
                                                  data)"
        then obtain snapshot_id expected existing where
          pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                data)" by blast
        with finalize_wellformed have "data_wellformed data" by (simp add: finalize_data_wellformed_def)
        from reachable_blobs_index[OF this reach indexed] pos
        show ?thesis by (auto simp: live_indices_def finalize_indices_def)
      next
        assume "\<exists>run rewrite_map.
                  system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                run
                                                rewrite_map
                                                data)"
        then obtain run rewrite_map where
          pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              data)" by blast
        with delete_wellformed have "data_wellformed data" by (simp add: delete_data_wellformed_def)
        from reachable_blobs_index[OF this reach indexed] pos
        show ?thesis by (auto simp: live_indices_def delete_indices_def)
      qed
    qed
  next
    assume fin: "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
    then obtain position where pos: "system_finalize sys = Some position"
      and in_footprint: "blob_name \<in> finalize_position_footprint (system_store (system_common sys)) position"
      by (auto simp: finalize_protects_def split: option.splits)
    from in_footprint have "blob_name \<in> finalize_results_protects (system_store (system_common sys)) position
                            \<or> blob_name \<in> finalize_expected_protects (system_store (system_common sys)) position
                            \<or> blob_name \<in> finalize_position_protected (system_store (system_common sys)) position"
      by (simp add: finalize_position_footprint_def)
    then show ?thesis
    proof (elim disjE)
      assume "blob_name \<in> finalize_results_protects (system_store (system_common sys)) position"
      then obtain snapshot_id results where results: "finalize_position_results position = Some (snapshot_id, results)"
        and closure: "blob_name \<in> blob_closure (system_store (system_common sys))
                                       (snapshot_shard_blobs snapshot_id results)"
        by (auto simp: finalize_results_protects_def split: option.splits)
      have "index \<in> {index. \<exists>shard. results (index, shard) \<noteq> None}"
        by (rule blob_closure_index[OF _ closure indexed]) (auto simp: snapshot_shard_blobs_def; blast)
      with results pos show ?thesis
        by (cases position) (auto simp: live_indices_def finalize_indices_def)
    next
      assume "blob_name \<in> finalize_expected_protects (system_store (system_common sys)) position"
      then obtain expected where "finalize_position_expected position = Some expected"
        and "blob_name \<in> (case repository_data_at (system_store (system_common sys)) expected of
                              None \<Rightarrow> {}
                            | Some data \<Rightarrow>
                                (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
                                \<union> reachable_blobs (system_store (system_common sys)) data)"
        by (auto simp: finalize_expected_protects_def split: option.splits)
      from expected_footprint_index[OF wellformed expected_register(1)[OF pos this(1)] this(2) indexed]
      show ?thesis .
    next
      assume prot: "blob_name \<in> finalize_position_protected (system_store (system_common sys)) position"
      show ?thesis
      proof (cases position)
        case (Read_existing_data snapshot_id results expected)
        with prot show ?thesis by simp
      next
        case (Write_snapshot_metadata snapshot_id results expected existing metas outstanding)
        with prot indexed pos show ?thesis
          by (auto simp: live_indices_def finalize_indices_def snapshot_metadata_blobs_def)
      next
        case (Await_publication snapshot_id expected existing new_data)
        with finalize_wellformed pos have "data_wellformed new_data" by (simp add: finalize_data_wellformed_def)
        from prot Await_publication
        have "blob_name \<in> reachable_blobs (system_store (system_common sys)) new_data" by simp
        from reachable_blobs_index[OF \<open>data_wellformed new_data\<close> this indexed] pos Await_publication
        show ?thesis by (auto simp: live_indices_def finalize_indices_def)
      next
        case (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
        with prot show ?thesis by simp
      qed
    qed
  next
    assume del: "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))"
    then obtain position where pos: "system_delete sys = Some position"
      and in_footprint: "blob_name \<in> delete_position_footprint (system_store (system_common sys)) position"
      by (auto simp: delete_protects_def split: option.splits)
    from in_footprint have "blob_name \<in> delete_expected_protects (system_store (system_common sys)) position
                            \<or> blob_name \<in> delete_position_protected (system_store (system_common sys)) position"
      by (simp add: delete_position_footprint_def)
    then show ?thesis
    proof (elim disjE)
      assume "blob_name \<in> delete_expected_protects (system_store (system_common sys)) position"
      then obtain expected where "delete_position_expected position = Some expected"
        and "blob_name \<in> (case repository_data_at (system_store (system_common sys)) expected of
                              None \<Rightarrow> {}
                            | Some data \<Rightarrow>
                                (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
                                \<union> reachable_blobs (system_store (system_common sys)) data)"
        by (auto simp: delete_expected_protects_def split: option.splits)
      from expected_footprint_index[OF wellformed expected_register(2)[OF pos this(1)] this(2) indexed]
      show ?thesis .
    next
      assume prot: "blob_name \<in> delete_position_protected (system_store (system_common sys)) position"
      show ?thesis
      proof (cases position)
        case (List_root_blobs targets expected)
        with prot show ?thesis by simp
      next
        case (Read_old_data targets expected root_blobs)
        with prot show ?thesis by simp
      next
        case (List_index_containers targets expected root_blobs old)
        with prot show ?thesis by simp
      next
        case (Rewrite_shards run rewrite_map)
        with prot obtain uuid shard where "rewrite_updates rewrite_map (index, shard) = Some (Updated_shard_generation uuid)"
          using indexed
          by (auto simp: written_shard_generation_blobs_def)
        then have "rewrite_map (index, shard) \<noteq> None" by (auto simp: rewrite_updates_def split: option.splits)
        with delete_wellformed pos Rewrite_shards show ?thesis
          by (auto simp: delete_data_wellformed_def live_indices_def delete_indices_def)
      next
        case (Await_publication run rewrite_map new_data)
        with delete_wellformed pos have "data_wellformed new_data" by (simp add: delete_data_wellformed_def)
        from prot Await_publication
        have "blob_name \<in> reachable_blobs (system_store (system_common sys)) new_data" by simp
        from reachable_blobs_index[OF \<open>data_wellformed new_data\<close> this indexed] pos Await_publication
        show ?thesis by (auto simp: live_indices_def delete_indices_def)
      next
        case (Report_deleted run rewrite_map new_data published removals)
        with delete_wellformed pos have "data_wellformed new_data" by (simp add: delete_data_wellformed_def)
        from prot Report_deleted indexed
        have "blob_name \<in> reachable_blobs (system_store (system_common sys)) new_data" by auto
        from reachable_blobs_index[OF \<open>data_wellformed new_data\<close> this indexed] pos Report_deleted
        show ?thesis by (auto simp: live_indices_def delete_indices_def)
      next
        case (Emit_removal_list run rewrite_map new_data published removals)
        with prot show ?thesis by simp
      qed
    qed
  next
    assume "blob_name \<in> restore_protects (system_restore sys) (restore_view (system_common sys))"
    then obtain key run where run: "restore_runs (system_restore sys) key = Some run"
      and "blob_name \<in> restore_run_protects (system_store (system_common sys)) run"
      by (auto simp: restore_protects_def split: option.splits)
    moreover from restore_g run have "restore_run_wellformed run"
      by (auto simp: restore_guarantee_def restore_runs_wellformed_def)
    ultimately have "index \<in> restore_run_indices run"
      using restore_run_protects_index indexed by blast
    with run show ?thesis by (auto simp: live_indices_def restore_indices_def)
  qed
qed

end
