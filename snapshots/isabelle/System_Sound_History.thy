theory System_Sound_History
  imports "Snapshots.System_Create_Safety"
begin

section \<open>The data at the safe generation is sound for a delete (the sound shard history, system level)\<close>

text \<open>
  The data at the safe generation, the one a delete reads, is sound for it (@{const delete_data_sound}),
  and its snapshot names, together with the names of the snapshots the master is creating, are
  distinct. The names are distinct because the master refuses a create whose name is the name of an
  entry (the rule @{text create_snapshot}) and the system refuses one whose name is in the data of the
  safe generation (@{const create_name_ok}); a finalize moves a snapshot from the entries to the
  data, a delete only shrinks the data. The history of every shard is sound because a finalize
  builds the data it publishes from the data at the safe generation by adding the snapshot with the
  generation of its own result, and the chain of shard generations (@{const link_shard_chain})
  shows that the generation of the result lists every snapshot that the older generation lists.
  This is the link the delete's start guard needs (DC-R7, D12): it is proved over the reachable
  states after the live set, because its step needs the guarantees of the state after the step.

  The adoption of a root blob (after an ambiguous write) makes the data of that blob the data at the
  safe generation. The data of a failed write that is the data of a root blob above the safe
  generation is therefore sound in the same sense (@{text link_unresolved_sound}): its history is
  sound because it is the data a finalize or a delete built, whose blobs the root's footprint keeps,
  and its names are distinct from the names of the entries because the system refuses a create
  with the name of such data (assumption A14, @{const create_name_ok}). The two clauses
  are proved together over the reachable states.
\<close>

definition link_history_sound :: "system \<Rightarrow> bool"
  where "link_history_sound sys =
    (\<forall>data. repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
              = Some data
       \<longrightarrow> history_sound (system_store (system_common sys)) data
         \<and> inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys)))"

lemma link_history_sound_initial:
  assumes "system_initial sys"
  shows "link_history_sound sys"
  using assms
  by (auto simp: link_history_sound_def system_initial_def sip_initial_def initial_sip_state_def
      entry_snapshots_def repository_data_at_def empty_repository_data_def history_sound_def)

subsection \<open>Names\<close>

lemma sip_step_create_name:
  assumes "sip_step state (Some (Create_snapshot snapshot_id keys)) state'"
  shows "\<forall>entry \<in> set (entries state). snapshot_name_of (snapshot entry) \<noteq> snapshot_name_of snapshot_id"
  using assms by (cases rule: sip_step.cases) auto

lemma system_step_sip_names:
  assumes "system_step participants sys sys'"
  shows "system_sip sys' = system_sip sys
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys') \<and> create_name_ok sys event)"
  using assms by (cases rule: system_step.cases) (auto simp: create_name_ok_def)

lemma names_step_data:
  assumes inj: "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys))"
    and fresh_data: "\<forall>snapshot_id keys. event = Some (Create_snapshot snapshot_id keys)
                       \<longrightarrow> snapshot_name_of snapshot_id \<notin> snapshot_name_of ` snapshots data"
    and step: "sip_step (system_sip sys) event sip_after"
  shows "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots sip_after)"
proof (cases event)
  case None
  with sip_step_entry_snapshots[OF step] show ?thesis
    by (intro inj_on_subset[OF inj]) auto
next
  case (Some sip_event)
  show ?thesis
  proof (cases sip_event)
    case (Create_snapshot snapshot_id keys)
    with Some step have names: "\<forall>entry \<in> set (entries (system_sip sys)).
                                 snapshot_name_of (snapshot entry) \<noteq> snapshot_name_of snapshot_id"
      by (simp add: sip_step_create_name)
    from Some Create_snapshot fresh_data have fresh: "snapshot_name_of snapshot_id
                                                       \<notin> snapshot_name_of ` snapshots data"
      by blast
    from names have "snapshot_name_of snapshot_id \<notin> snapshot_name_of ` entry_snapshots (system_sip sys)"
      by (auto simp: entry_snapshots_def)
    with fresh have "snapshot_name_of snapshot_id
                       \<notin> snapshot_name_of ` (snapshots data \<union> entry_snapshots (system_sip sys))"
      by auto
    with inj have "inj_on snapshot_name_of (insert snapshot_id
                                               (snapshots data \<union> entry_snapshots (system_sip sys)))"
      by (subst inj_on_insert) (auto intro: image_eqI)
    moreover from sip_step_entry_snapshots[OF step] Some Create_snapshot
    have "snapshots data \<union> entry_snapshots sip_after
          \<subseteq> insert snapshot_id (snapshots data \<union> entry_snapshots (system_sip sys))" by auto
    ultimately show ?thesis by (rule inj_on_subset)
  next
    case (Send_finalize_request request)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Receive_finalize_response response)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Send_delete_request request)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Receive_delete_published published reported_shards)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Receive_delete_done published)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Delete_snapshots targets)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case Cleanup_repository
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Cleanup_done published)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Receive_shard_result result)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Receive_restore_marker marker)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case Receive_delete_failed
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  next
    case (Receive_root_resolved generation)
    with Some sip_step_entry_snapshots[OF step] show ?thesis by (intro inj_on_subset[OF inj]) auto
  qed
qed


subsection \<open>The history of the data a finalize publishes\<close>

text \<open>
  The data a finalize publishes adds the snapshot with the generations of its results. For each shard
  of the snapshot, the generation of the result lists the snapshot (its own files, @{const success_files})
  and every snapshot the generation the finalize read lists (the chain extends it), so the history of
  the new data is sound if the history of the data read is.
\<close>

lemma history_sound_finalize_at:
  assumes live: "live_set sys"
    and pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              new_data)"
    and at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some existing"
    and sound: "history_sound (system_store (system_common sys)) existing"
  shows "history_sound (system_store (system_common sys)) new_data"
proof -
  let ?store = "system_store (system_common sys)"
  from live have chain: "link_shard_chain sys" and success_blobs: "link_success_blobs sys"
    and held_ok: "link_held_ok sys" and data: "link_finalize_data sys" and old_data: "link_old_data sys"
    and handed: "link_handed_copy sys" and clinks: "container_links sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from clinks have register: "link_register_safe sys" by (simp add: container_links_def)
  from link_finalize_data_await[OF data pos]
  obtain entry where member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot_id"
    and fresh: "snapshot_id \<notin> snapshots existing"
    and built: "\<exists>metas. new_data
                        = add_snapshot snapshot_id (entry_shard_results entry) metas existing"
    by (auto simp: finalize_data_from_entry_def)
  from built obtain metas where new_data: "new_data = add_snapshot
                                                          snapshot_id
                                                          (entry_shard_results entry)
                                                          metas
                                                          existing"
    by blast
  from member obtain before after where entries: "entries (system_sip sys) = before @ entry # after"
    by (auto simp: in_set_conv_decomp)
  from chain_results_ok[OF chain held_ok success_blobs member] named
  have results_ok: "finalize_results_ok ?store snapshot_id (entry_shard_results entry)" by simp
  have final_key: "\<And>key :: index_id \<times> shard_id. \<And>shard_gen.
      entry_shard_results entry key = Some shard_gen
      \<Longrightarrow> (\<exists>uuid listing files.
            shard_gen = Shard_generation uuid
            \<and> ?store (Shard_generation_blob (fst key) (snd key) uuid) = Some (Shard_generation_content listing)
            \<and> ?store (Shard_snapshot_blob (fst key) (snd key) snapshot_id) = Some (Shard_snapshot_content files)
            \<and> entry_includes listing (snapshot_name_of snapshot_id) files)
        \<and> generation_extends ?store key (repository_shard_generations (system_sip sys) key) shard_gen
        \<and> generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None"
  proof -
    fix key :: "index_id \<times> shard_id" and shard_gen
    assume result: "entry_shard_results entry key = Some shard_gen"
    then have success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (auto simp: entry_shard_results_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    obtain index shard where key: "key = (index, shard)" by (cases key)
    have ok: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key) (before @ entry # after)"
      using chain[unfolded link_shard_chain_def, rule_format, of key] entries by simp
    have gens: "gens_present ?store key (repository_shard_generations (system_sip sys) key) (before @ entry # after)"
      unfolding gens_present_def
    proof (intro conjI ballI allI impI)
      have "shard_held (system_sip sys) key (repository_shard_generations (system_sip sys) key)"
        by (simp add: shard_held_def)
      from shard_held_present[OF held_ok this]
      show "generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None" .
    next
      fix shard_entry other_gen
      assume in_list: "shard_entry \<in> set (before @ entry # after)"
        and other: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success other_gen)"
      from in_list entries have "shard_entry \<in> set (entries (system_sip sys))" by simp
      then have "shard_held (system_sip sys) key other_gen"
        unfolding shard_held_def using other by (intro disjI2 bexI[of _ shard_entry]) simp_all
      from shard_held_present[OF held_ok this] show "generation_entries ?store key other_gen \<noteq> None" .
    qed
    from ok have ok_before: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key) before"
      and ok_rest: "shard_chain_ok ?store key
                       (shard_chain_end
                            key
                            (repository_shard_generations (system_sip sys) key)
                            before) (entry # after)"
      by (simp_all add: shard_chain_ok_append)
    from ok_rest success have files: "success_files ?store key entry shard_gen"
      and extends_last: "generation_extends ?store key
            (shard_chain_end key (repository_shard_generations (system_sip sys) key) before) shard_gen"
      by simp_all
    from gens have gens_before: "gens_present ?store key (repository_shard_generations (system_sip sys) key) before"
      using gens_present_append by blast
    from gens have present_gen: "generation_entries ?store key shard_gen \<noteq> None"
      unfolding gens_present_def using success by auto
    from shard_chain_ok_extends_end[OF ok_before gens_before]
    have extends_before: "generation_extends ?store key (repository_shard_generations (system_sip sys) key)
                            (shard_chain_end
                                 key
                                 (repository_shard_generations (system_sip sys) key)
                                 before)" .
    from shard_chain_end_present[OF gens_before]
    have "generation_entries ?store key
            (shard_chain_end key (repository_shard_generations (system_sip sys) key) before) \<noteq> None" .
    from generation_extends_trans[OF extends_before extends_last this]
    have extends: "generation_extends ?store key (repository_shard_generations (system_sip sys) key) shard_gen" .
    from gens have copy_present: "generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None"
      unfolding gens_present_def by blast
    from files obtain uuid where uuid: "shard_gen = Shard_generation uuid" unfolding success_files_def by blast
    from results_ok result key uuid obtain listing where
      gen_blob: "?store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content listing)"
      unfolding finalize_results_ok_def shard_generation_blob_ok_def by blast
    from results_ok result key obtain files_blob where
      snap_blob: "?store (Shard_snapshot_blob index shard snapshot_id) = Some (Shard_snapshot_content files_blob)"
      unfolding finalize_results_ok_def shard_snapshot_blob_ok_def by blast
    from gen_blob key have entries_gen: "generation_entries ?store key shard_gen = Some listing"
      by (simp add: generation_entries_def uuid)
    from files named snap_blob entries_gen key
    have "entry_includes listing (snapshot_name_of snapshot_id) files_blob"
      unfolding success_files_def by auto
    with gen_blob snap_blob uuid key extends copy_present
    show
      "(\<exists>uuid listing files.
            shard_gen = Shard_generation uuid
            \<and> ?store (Shard_generation_blob (fst key) (snd key) uuid) = Some (Shard_generation_content listing)
            \<and> ?store (Shard_snapshot_blob (fst key) (snd key) snapshot_id) = Some (Shard_snapshot_content files)
            \<and> entry_includes listing (snapshot_name_of snapshot_id) files)
       \<and> generation_extends ?store key (repository_shard_generations (system_sip sys) key) shard_gen
       \<and> generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None"
      by auto
  qed
  show ?thesis unfolding history_sound_def
  proof (intro ballI allI impI)
    fix other index shard
    assume member_other: "other \<in> snapshots new_data"
      and covers: "(index, shard) \<in> snapshot_shards new_data other"
    show "\<exists>uuid listing files.
            shard_generations new_data index shard = Some (Shard_generation uuid)
            \<and> ?store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content listing)
            \<and> ?store (Shard_snapshot_blob index shard other) = Some (Shard_snapshot_content files)
            \<and> entry_includes listing (snapshot_name_of other) files"
    proof (cases "other = snapshot_id")
      case True
      with covers new_data obtain shard_gen where result: "entry_shard_results entry (index, shard) = Some shard_gen"
        by (auto simp: add_snapshot_def)
      from final_key[OF result] True obtain uuid listing files where
        "shard_gen = Shard_generation uuid"
        "?store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content listing)"
        "?store (Shard_snapshot_blob index shard snapshot_id) = Some (Shard_snapshot_content files)"
        "entry_includes listing (snapshot_name_of snapshot_id) files" by auto
      with result True new_data show ?thesis by (auto simp: add_snapshot_def)
    next
      case False
      with member_other new_data have member_old: "other \<in> snapshots existing" by (auto simp: add_snapshot_def)
      from covers False new_data have covers_old: "(index, shard) \<in> snapshot_shards existing other"
        by (simp add: add_snapshot_def)
      from sound member_old covers_old obtain uuid listing files where
        gen: "shard_generations existing index shard = Some (Shard_generation uuid)"
        and gen_blob: "?store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content listing)"
        and snap_blob: "?store (Shard_snapshot_blob index shard other) = Some (Shard_snapshot_content files)"
        and listed_old: "entry_includes listing (snapshot_name_of other) files"
        unfolding history_sound_def by blast
      show ?thesis
      proof (cases "entry_shard_results entry (index, shard)")
        case None
        with gen gen_blob snap_blob listed_old new_data
        show ?thesis by (auto simp: add_snapshot_def)
      next
        case (Some shard_gen)
        from final_key[OF Some] obtain uuid_new listing_new files_new where
          new_gen: "shard_gen = Shard_generation uuid_new"
          and new_blob: "?store (Shard_generation_blob index shard uuid_new) = Some (Shard_generation_content listing_new)"
          and extends: "generation_extends ?store (index, shard)
                           (repository_shard_generations (system_sip sys) (index, shard)) shard_gen"
          and present: "generation_entries ?store (index, shard)
                           (repository_shard_generations (system_sip sys) (index, shard)) \<noteq> None"
          by auto
        have dgen: "delete_done_shard_generations existing (index, shard) = Shard_generation uuid"
          using gen by (simp add: delete_done_shard_generations_def)
        have extends_old: "generation_extends ?store (index, shard) (Shard_generation uuid) shard_gen"
        proof (cases "repository_shard_generations (system_sip sys) (index, shard) = Shard_generation uuid")
          case True
          with extends show ?thesis by simp
        next
          case False
          from handed[unfolded link_handed_copy_def, rule_format, OF at, of "(index, shard)"] False dgen
          have "generation_extends ?store (index, shard) (Shard_generation uuid)
                  (repository_shard_generations (system_sip sys) (index, shard))"
            by (simp add: unheld_generation_def)
          from generation_extends_trans[OF this extends present]
          show ?thesis .
        qed
        from extends_old gen_blob new_blob new_gen
        have "listing \<subseteq>\<^sub>m listing_new"
          unfolding generation_extends_def generation_entries_def by simp
        with listed_old have "entry_includes listing_new (snapshot_name_of other) files"
          by (auto simp: entry_includes_def map_le_def dom_def)
        with Some new_gen new_blob snap_blob new_data
        show ?thesis by (auto simp: add_snapshot_def)
      qed
    qed
  qed
qed



lemma history_sound_finalize:
  assumes live: "live_set sys"
    and pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              new_data)"
    and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
    and sound: "history_sound (system_store (system_common sys)) existing"
  shows "history_sound (system_store (system_common sys)) new_data"
proof -
  from live have old_data: "link_old_data sys" and clinks: "container_links sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from clinks have register: "link_register_safe sys" by (simp add: container_links_def)
  from existing_at_safe[OF old_data register settled pos]
  have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some existing" .
  from history_sound_finalize_at[OF live pos at sound]
  show ?thesis .
qed

subsection \<open>The step\<close>

lemma names_step:
  assumes inj: "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys))"
    and at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and step: "sip_step (system_sip sys) event sip_after" and name_ok: "create_name_ok sys event"
  shows "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots sip_after)"
  using names_step_data[OF inj _ step] name_ok at by (auto simp: create_name_ok_def)

lemma names_step_member:
  assumes inj: "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys))"
    and member: "data \<in> system_unresolved sys"
    and step: "sip_step (system_sip sys) event sip_after" and name_ok: "create_name_ok sys event"
  shows "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots sip_after)"
  using names_step_data[OF inj _ step] name_ok member by (auto simp: create_name_ok_def)

lemma names_step_member_system:
  assumes inj: "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys))"
    and member: "data \<in> system_unresolved sys"
    and step: "system_step participants sys sys'"
  shows "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys'))"
  using system_step_sip_names[OF step]
proof
  assume "system_sip sys' = system_sip sys"
  with inj show ?thesis by simp
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys') \<and> create_name_ok sys event"
  then obtain event where "sip_step (system_sip sys) event (system_sip sys')" "create_name_ok sys event" by blast
  from names_step_member[OF inj member this] show ?thesis .
qed

lemma names_step_system:
  assumes inj: "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys))"
    and at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and step: "system_step participants sys sys'"
  shows "inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys'))"
  using system_step_sip_names[OF step]
proof
  assume "system_sip sys' = system_sip sys"
  with inj show ?thesis by simp
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys') \<and> create_name_ok sys event"
  then obtain event where "sip_step (system_sip sys) event (system_sip sys')" "create_name_ok sys event" by blast
  from names_step[OF inj at this] show ?thesis .
qed

lemma root_fault_step_quiet_no_blob:
  assumes "root_fault_step local shared event local' shared'"
    and "root_quiet_operation (root_operation local)"
    and "root_store shared (Index_generation_blob root_generation) = None"
    and "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
  shows "root_late_landing local shared local' shared'"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def root_quiet_operation_def
  by (elim disjE exE conjE)
     (auto simp: read_blob_def list_blobs_by_prefix_def split: option.splits if_splits write_response.splits dest: blob_exists_store)

lemma system_quiet_no_new_blob:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and quiet: "root_quiet_operation (root_operation (system_root sys))"
    and none: "system_store (system_common sys) (Index_generation_blob root_generation) = None"
    and some: "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
  shows "\<exists>data. (root_generation, data) \<in> root_inflight (system_root sys)
                \<and> system_store (system_common sys') (Index_generation_blob root_generation)
                  = Some (Repository_data_blob data)"
proof -
  from system_step_store(2)[OF guarantee step, rule_format, OF none some]
  have in_root: "Root_component \<in> participants" by (auto simp: new_blob_written_def)
  from system_step_root_blob_cases[OF step in_root]
  show ?thesis
  proof
    assume "\<exists>event root_after shared_after.
              (root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   event
                   root_after
                   shared_after
               \<or> root_fault_alone_step
                     (system_root sys)
                     (root_view (system_common sys))
                     root_after
                     shared_after
               \<or> root_adopt_step
                     (system_root sys)
                     (root_view (system_common sys))
                     root_after
                     shared_after)
              \<and> system_store (system_common sys') = root_store shared_after"
    then obtain event root_after shared_after where
      alt: "root_protocol_step
                (system_root sys)
                (root_view (system_common sys))
                event
                root_after
                shared_after
            \<or> root_fault_alone_step
                  (system_root sys)
                  (root_view (system_common sys))
                  root_after
                  shared_after
            \<or> root_adopt_step
                  (system_root sys)
                  (root_view (system_common sys))
                  root_after
                  shared_after"
      and store': "system_store (system_common sys') = root_store shared_after" by blast
    from none have none': "root_store (root_view (system_common sys)) (Index_generation_blob root_generation) = None"
      by (simp add: root_view_def)
    have landing: "root_late_landing
                       (system_root sys)
                       (root_view (system_common sys))
                       root_after
                       shared_after
                   \<Longrightarrow> ?thesis"
    proof -
      assume "root_late_landing
                  (system_root sys)
                  (root_view (system_common sys))
                  root_after
                  shared_after"
      then obtain landed data where flight: "(landed, data) \<in> root_inflight (system_root sys)"
        and sh: "shared_after = (root_view (system_common sys))\<lparr>root_store := land_blob
                                                                                  True
                                                                                  (Index_generation_blob landed)
                                                                                  (Repository_data_blob data)
                                                                                  (root_store (root_view (system_common sys)))\<rparr>"
        unfolding root_late_landing_def by blast
      from some store' sh obtain content where
        "land_blob
             True
             (Index_generation_blob landed)
             (Repository_data_blob data)
             (root_store (root_view (system_common sys)))
             (Index_generation_blob root_generation)
         =
          Some content"
        by auto
      from land_blob_new[OF this none'] have "Index_generation_blob root_generation = Index_generation_blob landed
                                              \<and> content = Repository_data_blob data" .
      with flight store' sh \<open>land_blob True (Index_generation_blob landed) (Repository_data_blob data)
           (root_store (root_view (system_common sys))) (Index_generation_blob root_generation) = Some content\<close>
      show ?thesis by auto
    qed
    from some store' have some': "root_store shared_after (Index_generation_blob root_generation) \<noteq> None" by simp
    from alt show ?thesis
    proof (elim disjE)
      assume "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  event
                  root_after
                  shared_after"
      then have "root_fault_step
                     (system_root sys)
                     (root_view (system_common sys))
                     event
                     root_after
                     shared_after"
        by (rule root_protocol_fault_step)
      from landing[OF root_fault_step_quiet_no_blob[OF this quiet none' some']]
      show ?thesis .
    next
      assume "root_fault_alone_step
                  (system_root sys)
                  (root_view (system_common sys))
                  root_after
                  shared_after"
      then have "root_fault_step
                     (system_root sys)
                     (root_view (system_common sys))
                     None
                     root_after
                     shared_after"
        by (simp add: root_fault_step_def root_fault_alone_step_def)
      from landing[OF root_fault_step_quiet_no_blob[OF this quiet none' some']]
      show ?thesis .
    next
      assume "root_adopt_step
                  (system_root sys)
                  (root_view (system_common sys))
                  root_after
                  shared_after"
      from root_adopt_step_store[OF this] none' some'
      show ?thesis by simp
    qed
  next
    assume "system_store (system_common sys') = system_store (system_common sys)"
    with none some show ?thesis by simp
  qed
qed

lemma resolving_new_blob:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and resolving: "root_resolving_operation (root_operation (system_root sys))"
    and none: "system_store (system_common sys) (Index_generation_blob root_generation) = None"
    and some: "system_store (system_common sys') (Index_generation_blob root_generation) = Some content"
  shows "(\<exists>data. (root_generation, data) \<in> root_inflight (system_root sys)
                 \<and> content = Repository_data_blob data)
         \<or> (\<exists>data. content = Repository_data_blob data
                   \<and> repository_data_at (system_store (system_common sys))
                        (generation (system_metadata (system_common sys))) = Some data)"
proof -
  from resolving have "root_quiet_operation (root_operation (system_root sys))
                       \<or> (\<exists>latest repository_data. root_operation (system_root sys)
                                                       = Some (Resolve_copy latest repository_data))
                       \<or> root_operation (system_root sys) = Some Fail_publish"
    by (simp add: root_resolving_operation_def)
  then show ?thesis
  proof (elim disjE)
    assume quiet: "root_quiet_operation (root_operation (system_root sys))"
    from some have some': "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None" by simp
    from system_quiet_no_new_blob[OF guarantee step quiet none some'] some
    show ?thesis by auto
  next
    assume "\<exists>latest repository_data. root_operation (system_root sys) = Some (Resolve_copy latest repository_data)"
    then obtain latest copied where op: "root_operation (system_root sys) = Some (Resolve_copy latest copied)" by blast
    from system_step_root_blob_written[OF guarantee step none some]
    show ?thesis using op by auto
  next
    assume op: "root_operation (system_root sys) = Some Fail_publish"
    from system_step_root_blob_written[OF guarantee step none some]
    show ?thesis using op by auto
  qed
qed

definition link_unresolved_sound :: "system \<Rightarrow> bool"
  where "link_unresolved_sound sys =
    (\<forall>repository_data \<in> system_unresolved sys.
       (\<exists>root_generation. generation (system_metadata (system_common sys)) < root_generation
                          \<and> (repository_data_at (system_store (system_common sys)) root_generation = Some repository_data
                             \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys)))
       \<longrightarrow> history_sound (system_store (system_common sys)) repository_data
         \<and> inj_on snapshot_name_of (snapshots repository_data \<union> entry_snapshots (system_sip sys)))"

lemma link_unresolved_sound_initial:
  assumes "system_initial sys"
  shows "link_unresolved_sound sys"
  using assms by (simp add: link_unresolved_sound_def system_initial_def)

text \<open>
  The data that the finalize or the delete awaits to publish is sound (as the data of a failed write
  that becomes unresolved is): it is built on the data at the safe generation, which is the old data
  the position carries.
\<close>

lemma awaiting_data_sound:
  assumes guarantee: "system_guarantee sys" and live: "live_set sys" and sound: "link_history_sound sys"
    and register: "link_register_safe sys" and awaiting: "awaiting_data sys data"
    and oda: "old_data_awaiting sys"
  shows "history_sound (system_store (system_common sys)) data
         \<and> inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys))"
proof -
  from awaiting consider
    (finalize) snapshot_id expected existing where
      "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                       snapshot_id
                                       expected
                                       existing
                                       data)"
    | (delete) run rewrite_map where
      "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map data)"
    unfolding awaiting_data_def by blast
  then show ?thesis
  proof cases
    case finalize
    with oda have "register_data sys = Some existing" by (auto simp: old_data_awaiting_def)
    then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                     = Some existing"
      using register by (simp add: register_data_def link_register_safe_def)
    from sound at have sound0: "history_sound (system_store (system_common sys)) existing"
      and inj0: "inj_on snapshot_name_of (snapshots existing \<union> entry_snapshots (system_sip sys))"
      by (auto simp: link_history_sound_def)
    from history_sound_finalize_at[OF live finalize at sound0]
    have hs: "history_sound (system_store (system_common sys)) data" .
    from live have fdata: "link_finalize_data sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
    from link_finalize_data_await[OF fdata finalize]
    obtain entry where entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
      and built: "\<exists>metas. data = add_snapshot snapshot_id (entry_shard_results entry) metas existing"
      by (auto simp: finalize_data_from_entry_def)
    from built obtain metas where md: "data = add_snapshot
                                                  snapshot_id
                                                  (entry_shard_results entry)
                                                  metas
                                                  existing"
      by blast
    from entry have "snapshot_id \<in> entry_snapshots (system_sip sys)" by (auto simp: entry_snapshots_def)
    then have subset: "snapshots data \<union> entry_snapshots (system_sip sys)
                       \<subseteq> snapshots existing \<union> entry_snapshots (system_sip sys)"
      using md by (auto simp: add_snapshot_def)
    from inj_on_subset[OF inj0 subset] hs show ?thesis by simp
  next
    case delete
    with oda have "register_data sys = Some (run_old run)" by (auto simp: old_data_awaiting_def)
    then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                     = Some (run_old run)"
      using register by (simp add: register_data_def link_register_safe_def)
    from sound at have inj0: "inj_on snapshot_name_of (snapshots (run_old run) \<union> entry_snapshots (system_sip sys))"
      by (auto simp: link_history_sound_def)
    from guarantee have dguarantee: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from delete_guarantee_position[OF dguarantee delete]
    have position: "data
                    = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)
                    \<and> history_sound (system_store (system_common sys)) data"
      by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
    then have subset: "snapshots data \<union> entry_snapshots (system_sip sys)
                       \<subseteq> snapshots (run_old run) \<union> entry_snapshots (system_sip sys)"
      by auto
    from position have hs: "history_sound (system_store (system_common sys)) data" by blast
    from inj_on_subset[OF inj0 subset] hs show ?thesis by blast
  qed
qed

lemma link_unresolved_sound_step:
  assumes reachable: "system_reachable sys" and reachable': "system_reachable sys'"
    and sound: "link_history_sound sys" and usound: "link_unresolved_sound sys"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_sound sys'"
  unfolding link_unresolved_sound_def
proof (intro ballI impI)
  fix member_data
  assume member': "member_data \<in> system_unresolved sys'"
    and blob': "\<exists>root_generation. generation (system_metadata (system_common sys')) < root_generation
                                  \<and> (repository_data_at (system_store (system_common sys')) root_generation = Some member_data
                                     \<or> (root_generation, member_data) \<in> root_inflight (system_root sys'))"
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from system_guarantee_and_live_set[OF reachable']
  have guarantee': "system_guarantee sys'" by blast
  show "history_sound (system_store (system_common sys')) member_data
        \<and> inj_on snapshot_name_of (snapshots member_data \<union> entry_snapshots (system_sip sys'))"
  proof (cases "member_data \<notin> system_unresolved sys")
    case False
    then have member: "member_data \<in> system_unresolved sys" by simp
    then have ne: "system_unresolved sys \<noteq> {}" by blast
    from live have unresolved: "link_unresolved sys" by (simp add: live_set_def live_set_held_def)
    then have roots: "link_unresolved_roots sys" by (simp add: link_unresolved_def)
    from frozen_step[OF guarantee roots member member' step]
    have gen_same: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))" .
    from roots ne have quiet: "root_resolving_operation (root_operation (system_root sys))"
      by (simp add: link_unresolved_roots_def)
    from guarantee' have rfg': "root_fault_guarantee (system_root sys') (root_view (system_common sys'))"
      by (simp add: system_guarantee_def root_fault_guarantee_iff)
    from rfg' have rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
      and intact': "unresolved_intact (root_store (root_view (system_common sys'))) (root_metadata (root_view (system_common sys')))"
      and refs': "inflight_references_present (system_root sys') (root_view (system_common sys'))"
      by (simp_all add: root_fault_guarantee_def root_fault_clauses_def root_inflight_ok_def)
    from rg' have ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys'))"
      and not_above: "\<forall>root_generation. system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None
                         \<longrightarrow> root_generation \<le> pending_generation (system_metadata (system_common sys'))"
      by (auto simp: root_guarantee_def generations_ordered_def roots_not_above_pending_def root_view_def)
    from live have clinks: "container_links sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
    then have register: "link_register_safe sys" and root_data: "link_root_data sys"
      by (simp_all add: container_links_def)
    from live have old: "link_old_data sys"
      by (simp add: live_set_def live_set_held_def live_set_base_def)
    from blob' obtain root_generation where gt: "generation (system_metadata (system_common sys')) < root_generation"
      and src: "repository_data_at (system_store (system_common sys')) root_generation = Some member_data
                \<or> (root_generation, member_data) \<in> root_inflight (system_root sys')" by blast
    from gt gen_same have gt0: "generation (system_metadata (system_common sys)) < root_generation" by simp
    have key: "history_sound (system_store (system_common sys)) member_data
               \<and> inj_on snapshot_name_of (snapshots member_data \<union> entry_snapshots (system_sip sys))
               \<and> reachable_blobs (system_store (system_common sys')) member_data
                   \<subseteq> present_blobs (system_store (system_common sys'))"
      using src
    proof
      assume at': "repository_data_at (system_store (system_common sys')) root_generation = Some member_data"
      from ordered gt have not_empty: "root_generation \<noteq> empty_repo_gen" by simp
      from at' not_empty have blob_after: "system_store (system_common sys') (Index_generation_blob root_generation)
                                             = Some (Repository_data_blob member_data)"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      have src0: "repository_data_at (system_store (system_common sys)) root_generation = Some member_data
                  \<or> (root_generation, member_data) \<in> root_inflight (system_root sys)
                  \<or> register_data sys = Some member_data"
      proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
        case None
        from resolving_new_blob[OF guarantee step quiet None blob_after]
        show ?thesis by (auto simp: register_data_def)
      next
        case (Some content)
        from blobs_immutable[OF reachable step Some] blob_after
        have "content = Repository_data_blob member_data" by auto
        with Some have "system_store (system_common sys) (Index_generation_blob root_generation)
                          = Some (Repository_data_blob member_data)" by simp
        with not_empty show ?thesis by (simp add: repository_data_at_def)
      qed
      have sound_inj: "history_sound (system_store (system_common sys)) member_data
                       \<and> inj_on snapshot_name_of (snapshots member_data \<union> entry_snapshots (system_sip sys))"
        using src0
      proof (elim disjE)
        assume "repository_data_at (system_store (system_common sys)) root_generation = Some member_data"
        from usound[unfolded link_unresolved_sound_def, rule_format, OF member] gt0 this
        show ?thesis by blast
      next
        assume "(root_generation, member_data) \<in> root_inflight (system_root sys)"
        from usound[unfolded link_unresolved_sound_def, rule_format, OF member] gt0 this
        show ?thesis by blast
      next
        assume "register_data sys = Some member_data"
        with register sound show ?thesis by (auto simp: link_history_sound_def link_register_safe_def register_data_def)
      qed
      then have sound0: "history_sound (system_store (system_common sys)) member_data"
        and inj0: "inj_on snapshot_name_of (snapshots member_data \<union> entry_snapshots (system_sip sys))" by blast+
      from not_above blob_after have le: "root_generation \<le> pending_generation (system_metadata (system_common sys'))" by blast
      from intact'[unfolded unresolved_intact_def, rule_format] gt le blob_after
      have "intact (system_store (system_common sys')) root_generation" by (simp add: root_view_def)
      with at' have "reachable_blobs (system_store (system_common sys')) member_data
                     \<subseteq> present_blobs (system_store (system_common sys'))"
        by (auto simp: intact_def)
      with sound0 inj0 show ?thesis by blast
    next
      assume flight': "(root_generation, member_data) \<in> root_inflight (system_root sys')"
      from gt have gt_r: "generation (root_metadata (root_view (system_common sys'))) < root_generation"
        by (simp add: root_view_def)
      from refs'[unfolded inflight_references_present_def, rule_format, OF flight' gt_r]
      have reach': "reachable_blobs (system_store (system_common sys')) member_data
                    \<subseteq> present_blobs (system_store (system_common sys'))"
        by (simp add: references_present_def root_view_def)
      from system_step_inflight[OF guarantee step flight']
      have "history_sound (system_store (system_common sys)) member_data
            \<and> inj_on snapshot_name_of (snapshots member_data \<union> entry_snapshots (system_sip sys))"
      proof (elim disjE)
        assume "(root_generation, member_data) \<in> root_inflight (system_root sys)"
        from usound[unfolded link_unresolved_sound_def, rule_format, OF member] gt0 this
        show ?thesis by blast
      next
        assume "\<exists>operation. root_operation (system_root sys) = Some operation
                            \<and> root_write_data operation = Some member_data"
        then obtain operation where operation: "root_operation (system_root sys) = Some operation"
          and written: "root_write_data operation = Some member_data" by blast
        from root_data[unfolded link_root_data_def, rule_format, OF operation written]
        have aw: "awaiting_data sys member_data" by (auto simp: awaiting_data_def)
        have oda: "old_data_awaiting sys"
        proof (cases "root_failing_operation (root_operation (system_root sys))")
          case True
          from roots have r4: "root_failing_operation (root_operation (system_root sys))
                \<longrightarrow> generation (system_metadata (system_common sys))
                      < pending_generation (system_metadata (system_common sys))
                \<longrightarrow> old_data_awaiting sys" by (simp add: link_unresolved_roots_def)
          from roots ne have "generation (system_metadata (system_common sys))
                              < pending_generation (system_metadata (system_common sys))"
            by (simp add: link_unresolved_roots_def)
          with r4 True show ?thesis by blast
        next
          case False
          from link_old_data_awaiting[OF old False]
          show ?thesis .
        qed
        from awaiting_data_sound[OF guarantee live sound register aw oda]
        show ?thesis .
      next
        assume "repository_data_at (system_store (system_common sys))
                  (generation (system_metadata (system_common sys))) = Some member_data"
        with register sound show ?thesis
          by (auto simp: link_history_sound_def link_register_safe_def)
      qed
      with reach' show ?thesis by blast
    qed
    then have sound0: "history_sound (system_store (system_common sys)) member_data"
      and inj0: "inj_on snapshot_name_of (snapshots member_data \<union> entry_snapshots (system_sip sys))"
      and reach': "reachable_blobs (system_store (system_common sys')) member_data
                   \<subseteq> present_blobs (system_store (system_common sys'))" by blast+
    have kept: "blobs_kept
                    (referenced_blobs member_data)
                    (system_store (system_common sys))
                    (system_store (system_common sys'))"
      unfolding blobs_kept_def
    proof (intro ballI impI)
      fix blob_name
      assume member_blob: "blob_name \<in> referenced_blobs member_data"
        and present: "system_store (system_common sys) blob_name \<noteq> None"
      then obtain content where "system_store (system_common sys) blob_name = Some content" by blast
      from blobs_immutable[OF reachable step this]
      have "system_store (system_common sys') blob_name = Some content
            \<or> system_store (system_common sys') blob_name = None" .
      moreover from subsetD[OF reach' subsetD[OF referenced_blobs_reachable member_blob]]
      have "system_store (system_common sys') blob_name \<noteq> None" by (simp add: present_blobs_def)
      ultimately show "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
        using \<open>system_store (system_common sys) blob_name = Some content\<close> by auto
    qed
    from history_sound_stays[OF sound0 kept] names_step_member_system[OF inj0 member step]
    show ?thesis by simp
  next
    case True
    from live have unresolved: "link_unresolved sys" and chain_ok: "link_held_ok sys"
      by (simp_all add: live_set_def live_set_held_def)
    then have roots: "link_unresolved_roots sys" by (simp add: link_unresolved_def)
    from live have clinks: "container_links sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
    then have register: "link_register_safe sys" by (simp add: container_links_def)
    from new_member_cases[OF True member' step] show ?thesis
    proof (elim disjE exE conjE)
      fix snapshot_id expected existing sip_after
      assume pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                 < pending_generation (system_metadata (system_common sys))"
        and sip: "sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                      sip_after"
        and sipeq: "system_sip sys' = sip_after" and common: "system_common sys' = system_common sys"
      from establish_old_data[OF roots op lt, unfolded old_data_awaiting_def] pos
      have "register_data sys = Some existing" by blast
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some existing"
        using register by (simp add: register_data_def link_register_safe_def)
      from sound at have sound0: "history_sound (system_store (system_common sys)) existing"
        and inj0: "inj_on snapshot_name_of (snapshots existing \<union> entry_snapshots (system_sip sys))"
        by (auto simp: link_history_sound_def)
      from history_sound_finalize_at[OF live pos at sound0]
      have hs: "history_sound (system_store (system_common sys)) member_data" .
      from live have data: "link_finalize_data sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
      from link_finalize_data_await[OF data pos]
      obtain entry where entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
        and built: "\<exists>metas. member_data
                            = add_snapshot snapshot_id (entry_shard_results entry) metas existing"
        by (auto simp: finalize_data_from_entry_def)
      from built obtain metas where md: "member_data = add_snapshot
                                                           snapshot_id
                                                           (entry_shard_results entry)
                                                           metas
                                                           existing"
        by blast
      from entry have "snapshot_id \<in> entry_snapshots (system_sip sys)" by (auto simp: entry_snapshots_def)
      from sip_step_entry_snapshots[OF sip] have entries_sub: "entry_snapshots sip_after \<subseteq> entry_snapshots (system_sip sys)"
        by simp
      have subset: "snapshots member_data \<union> entry_snapshots sip_after
                    \<subseteq> snapshots existing \<union> entry_snapshots (system_sip sys)"
        using md entries_sub \<open>snapshot_id \<in> entry_snapshots (system_sip sys)\<close> by (auto simp: add_snapshot_def)
      from inj_on_subset[OF inj0 subset] hs common sipeq
      show ?thesis by simp
    next
      fix run rewrite_map sip_after
      assume pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                 run
                                                 rewrite_map
                                                 member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                 < pending_generation (system_metadata (system_common sys))"
        and sip: "sip_step (system_sip sys) (Some Receive_delete_failed) sip_after"
        and sipeq: "system_sip sys' = sip_after" and common: "system_common sys' = system_common sys"
      from establish_old_data[OF roots op lt, unfolded old_data_awaiting_def] pos
      have "register_data sys = Some (run_old run)" by blast
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some (run_old run)"
        using register by (simp add: register_data_def link_register_safe_def)
      from sound at have inj0: "inj_on snapshot_name_of (snapshots (run_old run) \<union> entry_snapshots (system_sip sys))"
        by (auto simp: link_history_sound_def)
      from guarantee have dguarantee: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from delete_guarantee_position[OF dguarantee pos]
      have position: "member_data = remove_snapshots
                                        (run_targets run)
                                        (rewrite_updates rewrite_map)
                                        (run_old run)
                      \<and> history_sound (system_store (system_common sys)) member_data"
        by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
      from sip_step_entry_snapshots[OF sip] have entries_sub: "entry_snapshots sip_after \<subseteq> entry_snapshots (system_sip sys)"
        by simp
      have subset: "snapshots member_data \<union> entry_snapshots sip_after
                    \<subseteq> snapshots (run_old run) \<union> entry_snapshots (system_sip sys)"
        using position entries_sub by auto
      from position have hs: "history_sound (system_store (system_common sys)) member_data" by blast
      from inj_on_subset[OF inj0 subset] hs show ?thesis by (simp add: common sipeq)
    qed
  qed
qed

lemma link_history_sound_step:
  assumes reachable: "system_reachable sys" and reachable': "system_reachable sys'"
    and sound: "link_history_sound sys" and usound: "link_unresolved_sound sys"
    and step: "system_step participants sys sys'"
  shows "link_history_sound sys'"
proof -
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from system_guarantee_and_live_set[OF reachable']
  have guarantee': "system_guarantee sys'" and live': "live_set sys'" by blast+
  from live have register: "link_register_safe sys" and old: "link_old_data sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from live' have register': "link_register_safe sys'"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from guarantee' have root_guarantee': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    by (simp add: system_guarantee_def)
  from system_step_copy_cases[OF step] show ?thesis
  proof (elim disjE)
    assume same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                  \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    from repository_never_corrupted[OF reachable] obtain data0 where
      at0: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data0"
      and reach0: "reachable_blobs (system_store (system_common sys)) data0
                     \<subseteq> present_blobs (system_store (system_common sys))"
      by (auto simp: intact_def)
    from register register' same have gen_eq: "generation (system_metadata (system_common sys'))
                                                 = generation (system_metadata (system_common sys))"
      by (simp add: link_register_safe_def)
    from at0 register have "register_data sys = Some data0" by (simp add: register_data_def link_register_safe_def)
    from register_data_kept[OF guarantee root_guarantee' step gen_eq this]
    have at0': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data0"
      using register' by (simp add: register_data_def link_register_safe_def)
    from repository_never_corrupted[OF reachable'] at0'
    have reach0': "reachable_blobs (system_store (system_common sys')) data0
                     \<subseteq> present_blobs (system_store (system_common sys'))"
      by (auto simp: intact_def)
    from sound at0 have sound0: "history_sound (system_store (system_common sys)) data0"
      and inj0: "inj_on snapshot_name_of (snapshots data0 \<union> entry_snapshots (system_sip sys))"
      by (auto simp: link_history_sound_def)
    have kept: "blobs_kept
                    (referenced_blobs data0)
                    (system_store (system_common sys))
                    (system_store (system_common sys'))"
      unfolding blobs_kept_def
    proof (intro ballI impI)
      fix blob_name
      assume member: "blob_name \<in> referenced_blobs data0" and present: "system_store (system_common sys) blob_name \<noteq> None"
      then obtain content where "system_store (system_common sys) blob_name = Some content" by blast
      from blobs_immutable[OF reachable step this]
      have "system_store (system_common sys') blob_name = Some content
            \<or> system_store (system_common sys') blob_name = None" .
      moreover from member referenced_blobs_reachable reach0' have "blob_name \<in> present_blobs (system_store (system_common sys'))"
        by blast
      ultimately show "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
        using \<open>system_store (system_common sys) blob_name = Some content\<close> by (auto simp: present_blobs_def)
    qed
    show ?thesis unfolding link_history_sound_def
    proof (intro allI impI)
      fix data
      assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
      with at0' have data: "data = data0" by simp
      from history_sound_stays[OF sound0 kept] names_step_system[OF inj0 at0 step] data same
      show "history_sound (system_store (system_common sys')) data
            \<and> inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys'))" by simp
    qed
  next
    assume "\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> (\<exists>position. system_finalize sys = Some position
                             \<and> \<not> finalize_position_emitting position)
               \<and> system_sip sys' = sip_after
               \<and> system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id"
    then obtain snapshot_id sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                sip_after"
      and sipeq: "system_sip sys' = sip_after" by blast
    from sip_step_finalize_failed_copy[OF sip] sipeq
    have same: "safe_generation (system_sip sys') = safe_generation (system_sip sys)" by auto
    from repository_never_corrupted[OF reachable] obtain data0 where
      at0: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data0"
      and reach0: "reachable_blobs (system_store (system_common sys)) data0
                     \<subseteq> present_blobs (system_store (system_common sys))"
      by (auto simp: intact_def)
    from register register' same have gen_eq: "generation (system_metadata (system_common sys'))
                                                 = generation (system_metadata (system_common sys))"
      by (simp add: link_register_safe_def)
    from at0 register have "register_data sys = Some data0" by (simp add: register_data_def link_register_safe_def)
    from register_data_kept[OF guarantee root_guarantee' step gen_eq this]
    have at0': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data0"
      using register' by (simp add: register_data_def link_register_safe_def)
    from repository_never_corrupted[OF reachable'] at0'
    have reach0': "reachable_blobs (system_store (system_common sys')) data0
                     \<subseteq> present_blobs (system_store (system_common sys'))"
      by (auto simp: intact_def)
    from sound at0 have sound0: "history_sound (system_store (system_common sys)) data0"
      and inj0: "inj_on snapshot_name_of (snapshots data0 \<union> entry_snapshots (system_sip sys))"
      by (auto simp: link_history_sound_def)
    have kept: "blobs_kept
                    (referenced_blobs data0)
                    (system_store (system_common sys))
                    (system_store (system_common sys'))"
      unfolding blobs_kept_def
    proof (intro ballI impI)
      fix blob_name
      assume member: "blob_name \<in> referenced_blobs data0" and present: "system_store (system_common sys) blob_name \<noteq> None"
      then obtain content where "system_store (system_common sys) blob_name = Some content" by blast
      from blobs_immutable[OF reachable step this]
      have "system_store (system_common sys') blob_name = Some content
            \<or> system_store (system_common sys') blob_name = None" .
      moreover from member referenced_blobs_reachable reach0' have "blob_name \<in> present_blobs (system_store (system_common sys'))"
        by blast
      ultimately show "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
        using \<open>system_store (system_common sys) blob_name = Some content\<close> by (auto simp: present_blobs_def)
    qed
    show ?thesis unfolding link_history_sound_def
    proof (intro allI impI)
      fix data
      assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
      with at0' have data: "data = data0" by simp
      from history_sound_stays[OF sound0 kept] names_step_system[OF inj0 at0 step] data same
      show "history_sound (system_store (system_common sys')) data
            \<and> inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys'))" by simp
    qed
  next
    assume "\<exists>snapshot_id reported expected existing new_data finalize_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                   sip_after
               \<and> system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id
                                                 expected
                                                 existing
                                                 new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published reported)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain snapshot_id reported expected existing new_data finalize_after sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                sip_after"
      and pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                new_data)"
      and fin: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published reported)))
                    finalize_after
                    (finalize_view (system_common sys))"
      and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after"
      by blast
    from finalizer_step_shape[OF fin] pos
    have rec: "empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported)
                   = Some (Repository_data_blob new_data)"
      by (auto simp: finalize_view_def)
    from sip_step_finalize_done[OF sip] have safe: "safe_generation sip_after = reported" .
    from link_old_data_awaiting[OF old settled, unfolded old_data_awaiting_def] pos
    have "register_data sys = Some existing" by auto
    then have at_old: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                         = Some existing"
      using register by (simp add: register_data_def link_register_safe_def)
    from sound at_old have sound_old: "history_sound (system_store (system_common sys)) existing"
      and inj_old: "inj_on snapshot_name_of (snapshots existing \<union> entry_snapshots (system_sip sys))"
      by (auto simp: link_history_sound_def)
    from history_sound_finalize[OF live pos settled sound_old]
    have sound_new: "history_sound (system_store (system_common sys)) new_data" .
    from live have data_link: "link_finalize_data sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
    from link_finalize_data_await[OF data_link pos]
    obtain entry metas where
      member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot_id"
      and new_data: "new_data = add_snapshot snapshot_id (entry_shard_results entry) metas existing"
      by (auto simp: finalize_data_from_entry_def)
    from sip_step_entry_snapshots[OF sip] have entries_sub: "entry_snapshots sip_after \<subseteq> entry_snapshots (system_sip sys)"
      by simp
    from member named have in_entries: "snapshot_id \<in> entry_snapshots (system_sip sys)"
      by (auto simp: entry_snapshots_def)
    show ?thesis unfolding link_history_sound_def
    proof (intro allI impI)
      fix data
      assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
      with store sipeq safe rec have data: "data = new_data" by (simp add: repository_data_at_def)
      have "snapshots new_data \<union> entry_snapshots sip_after \<subseteq> snapshots existing \<union> entry_snapshots (system_sip sys)"
        using new_data in_entries entries_sub by (auto simp: add_snapshot_def)
      from inj_on_subset[OF inj_old this] sound_new data store sipeq
      show "history_sound (system_store (system_common sys')) data
            \<and> inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys'))" by simp
    qed
  next
    assume "\<exists>reported run rewrite_map new_data sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                   sip_after
               \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported)
                   = Some (Repository_data_blob new_data)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain reported run rewrite_map new_data sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                sip_after"
      and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)"
      and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
      and above: "empty_repo_gen < reported"
      and blob: "system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after"
      by blast
    from sip_step_delete_published_copy[OF sip] have safe: "safe_generation sip_after = reported" by simp
    from guarantee have "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from delete_guarantee_position[OF this pos]
    have position: "new_data
                    = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)
                    \<and> history_sound (system_store (system_common sys)) new_data"
      by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
    from link_old_data_awaiting[OF old settled, unfolded old_data_awaiting_def] pos
    have "register_data sys = Some (run_old run)" by auto
    then have at_old: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                         = Some (run_old run)"
      using register by (simp add: register_data_def link_register_safe_def)
    from sound at_old have inj_old: "inj_on snapshot_name_of (snapshots (run_old run) \<union> entry_snapshots (system_sip sys))"
      by (auto simp: link_history_sound_def)
    from sip_step_entry_snapshots[OF sip] have entries_sub: "entry_snapshots sip_after \<subseteq> entry_snapshots (system_sip sys)"
      by simp
    show ?thesis unfolding link_history_sound_def
    proof (intro allI impI)
      fix data
      assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
      with store sipeq safe above blob have data: "data = new_data" by (simp add: repository_data_at_def)
      have subset: "snapshots new_data \<union> entry_snapshots sip_after
                    \<subseteq> snapshots (run_old run) \<union> entry_snapshots (system_sip sys)"
        using position entries_sub by auto
      from position have sound_new: "history_sound (system_store (system_common sys)) new_data" by blast
      from inj_on_subset[OF inj_old subset] sound_new data store sipeq
      show "history_sound (system_store (system_common sys')) data
            \<and> inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys'))" by simp
    qed
  next
    assume "\<exists>candidate repository_data root_after shared_after sip_after.
               root_fault_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_resolved candidate repository_data))
                   root_after
                   shared_after
               \<and> sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after
               \<and> system_sip sys' = sip_after
               \<and> system_root sys' = root_after
               \<and> system_common sys' = root_inject shared_after (system_common sys)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) repository_data"
    then obtain candidate adopted root_after shared_after sip_after where
      fstep: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_resolved candidate adopted))
                  root_after
                  shared_after"
      and sip: "sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after"
      and sipeq: "system_sip sys' = sip_after"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      by blast
    from live have unresolved: "link_unresolved sys" by (simp add: live_set_def live_set_held_def)
    then have roots: "link_unresolved_roots sys" by (simp add: link_unresolved_def)
    from root_adopt_candidate[OF guarantee roots fstep]
    have at_candidate: "repository_data_at (system_store (system_common sys)) candidate = Some adopted"
      and above: "generation (system_metadata (system_common sys)) \<le> candidate"
      and adoptable: "adoptable_data sys adopted" by blast+
    from sip_step_root_resolved[OF sip] have safe: "safe_generation sip_after = candidate" by simp
    from sip_step_entry_snapshots[OF sip] have entries_sub: "entry_snapshots sip_after \<subseteq> entry_snapshots (system_sip sys)"
      by simp
    have claim: "history_sound (system_store (system_common sys)) adopted
                 \<and> inj_on snapshot_name_of (snapshots adopted \<union> entry_snapshots (system_sip sys))"
    proof (cases "register_data sys = Some adopted")
      case True
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some adopted"
        using register by (simp add: register_data_def link_register_safe_def)
      from sound at show ?thesis by (auto simp: link_history_sound_def)
    next
      case False
      with adoptable have member: "adopted \<in> system_unresolved sys" by (simp add: adoptable_data_def)
      have "generation (system_metadata (system_common sys)) < candidate"
      proof (rule ccontr)
        assume "\<not> generation (system_metadata (system_common sys)) < candidate"
        with above have "candidate = generation (system_metadata (system_common sys))" by simp
        with at_candidate have "register_data sys = Some adopted" by (simp add: register_data_def)
        with False show False by simp
      qed
      from usound[unfolded link_unresolved_sound_def, rule_format, OF member] at_candidate this
      show ?thesis by blast
    qed
    show ?thesis unfolding link_history_sound_def
    proof (intro allI impI)
      fix data
      assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
      with store sipeq safe at_candidate have data: "data = adopted" by simp
      have subset: "snapshots adopted \<union> entry_snapshots sip_after
                    \<subseteq> snapshots adopted \<union> entry_snapshots (system_sip sys)" using entries_sub by auto
      from claim have hs: "history_sound (system_store (system_common sys)) adopted"
        and inj: "inj_on snapshot_name_of (snapshots adopted \<union> entry_snapshots (system_sip sys))" by blast+
      from inj_on_subset[OF inj subset] hs data store sipeq
      show "history_sound (system_store (system_common sys')) data
            \<and> inj_on snapshot_name_of (snapshots data \<union> entry_snapshots (system_sip sys'))" by simp
    qed
  qed
qed

theorem history_sound_invariants:
  assumes "system_reachable sys"
  shows "link_history_sound sys \<and> link_unresolved_sound sys"
  using assms
proof (induction rule: system.reachable.induct)
  case (reachable_initial state)
  then show ?case by (simp add: link_history_sound_initial link_unresolved_sound_initial)
next
  case (reachable_step state state')
  then obtain participants where step: "system_step participants state state'"
    by (auto simp: system_any_step_def)
  from reachable_step have reachable: "system_reachable state" and sound: "link_history_sound state"
    and usound: "link_unresolved_sound state" by auto
  have reachable': "system_reachable state'"
    using reachable_step system.reachable.reachable_step by blast
  from link_history_sound_step[OF reachable reachable' sound usound step]
  have sound': "link_history_sound state'" .
  from link_unresolved_sound_step[OF reachable reachable' sound usound step]
  show ?case using sound' by blast
qed

theorem history_sound_at_safe_generation:
  assumes "system_reachable sys"
  shows "link_history_sound sys"
  using history_sound_invariants[OF assms] by blast


section \<open>The start guards of a delete that the system implies\<close>

text \<open>
  The guards of @{const delete_start} that are facts about the state: the expected generation is the
  safe generation of the master, it is intact, and the data at it is sound for the delete
  (@{const delete_data_sound}, DC-R7). Every request the master can send in a reachable state satisfies
  them, so they exclude no execution of the system. The other two guards, that the targets are not
  empty and are snapshots of the data, concern the request the master resolved from the repository
  data (@{text SnapshotsService.java} resolves the names, and @{text removeSnapshots} refuses a
  snapshot that is not there); the model takes the targets of a delete as an input of the master and
  does not tie them to the data, so they remain a condition of the delete that the model does not
  prove (recorded in doc/contracts/status.md).
\<close>

theorem delete_start_guards_implied:
  assumes reachable: "system_reachable sys"
    and "sip_step
             (system_sip sys)
             (Some (Send_delete_request (Delete_start targets expected)))
             sip_after"
  shows "expected = safe_generation (system_sip sys)
         \<and> intact (system_store (system_common sys)) expected
         \<and> (\<forall>old. repository_data_at (system_store (system_common sys)) expected = Some old
                \<longrightarrow> delete_data_sound (system_store (system_common sys)) old)"
proof -
  from sip_step_send_delete[OF assms(2)] have expected: "expected = safe_generation (system_sip sys)" by simp
  from history_sound_at_safe_generation[OF reachable] expected
  show ?thesis
    using repository_never_corrupted[OF reachable]
    by (auto simp: link_history_sound_def delete_data_sound_def intro: inj_on_subset)
qed

end
