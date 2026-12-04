theory System_Headline
  imports "Elasticsearch_Snapshots.System_Data_Agreement"
begin

section \<open>The headline theorems of the snapshot model\<close>

text \<open>
  Every theorem below is about every reachable state of the system (@{const system_reachable}), or
  every step from one. Each is proved by citing the theorem of the use-case theories that states it,
  and those are proved from the unconditional closure, @{thm system_guarantee_and_live_set}: no
  locale hypothesis and no @{text sorry} stands behind them.

  \<^bold>\<open>What the theorems assume.\<close> They hold for the executions of the model, so they are as strong as
  these assumptions, which @{text "doc/invariants.md"} section 9 maps to the invariants that use them.

  \<^item> The model's steps (@{const system_step}): the master, the shard snapshotters, the finalizer, the
    delete, the removal tails (which also receive the list of a repository cleanup, @{text repository_cleanup_list}), the restores, the root protocol and the cluster-state update that
    commits a finalize or a delete are the only actors. The steps include the failure outcomes of the
    blob store: an ambiguous write that took effect but was reported failed, a write that leaves a
    partial blob, a bulk delete that removes only some blobs, a root write that lands late, a failed
    finalize, a failed delete and the resolution of an indeterminate root generation (JAVA-6). The failure of
    a shard or a node and the abort of an in-progress snapshot by a delete are steps; a clone of a
    snapshot is the create of a snapshot with a source (its shards are run by the shard snapshotter's
    clone positions, and the source is not deleted while an entry names it); the pause of a
    shard for node removal and its resume on a second node are the node's abandoning of the shard
    followed by the publication of its status. The takeover of an older session's snapshots
    and deletions is modelled with the old master's finalize, delete and root write in flight: the new master starts with a free
    write slot and re-runs the entries, and the old operation's blob writes continue as a zombie. A21 excludes one interleaving (the
    takeover while a finalize is in flight and an earlier entry has a success where the finalized snapshot has one: JAVA-16), and the data
    nodes' shard snapshots and the old master's clones are not dropped (they report to the master of the day), the
    writes of a dropped finalize, delete or clone that were not yet issued are idempotent rewrites or fresh-named orphans (A22, not steps). The full-cluster restart (@{const system_restart}, the rule @{text full_cluster_restart}) loses the queues, the statuses and the restores, keeps the register and the store, and is a step of the system, so every theorem here holds across it (@{text restart_reachable}, and the restart theorems of @{text System_Zombies}); it needs no assumption beyond those of the takeover. A finalize whose snapshot is
    already in the data it reads goes on and publishes the data unchanged (@{const finalize_add_snapshot}) when the data lists the
    shard generations that the entry names (@{const results_listed}, a guard of @{const finalize_read_existing_data}; the
    delete of another snapshot does not start while an entry waits for its finalization, so the data cannot have moved on);
    the guard always holds in a reachable state (@{text finalize_guard_implied}), so it excludes no execution. A snapshot with an entry has no partial @{text "snap-"} or @{text "meta-"} blob
    (@{text snapshot_metadata_whole}). The finalize of the same snapshot run again writes the same metadata blobs
    with the same content (a metadata blob is a function of its name), so the ghost @{text overwrote_blob} records a
    write that changed the content of a blob. The zombie master (a deposed master whose operations
    still write, and whose cluster-state tasks fail) is in @{text System_Zombies}, where every theorem is
    restated; a new master takes office at any point (A21 aside), with the cluster state as the old master left it.
    One cluster writes the repository (A4), and cluster-state updates are linearizable
    compare-and-set (A2), so one task is one step and the write slot has one holder.
  \<^item> A9 and JAVA-4: a write that creates a blob on a store that is not atomic may fail and leave a partial
    blob, and the rewrite of an existing metadata blob never loses the old one (A23: the file store's overwrite
    deletes and writes again, and a read that overlaps it fails cleanly). The root generation blob is written atomically.
    A24: every write of the repository data is at the one format at which it loses nothing (the model has no format version;
    @{text Repository_Format} and @{text Blob_Container_Store_Types} state the format arithmetic and the store types at the data level and
    no system theorem imports them).
    A blob is referenced only after its writer was told success (@{text written_before_referenced}).
  \<^item> A1: nobody outside Elasticsearch changes a blob, and a successful write stays durable. A5 and A6
    keep the model keyed by snapshot and index ids and make a shard upload faithful or failed. A7 is
    not an assumption of this theory, which is about one repository: the theories
    @{text Repositories_Service} and @{text Repositories_Headline} restate every theorem below for
    each repository of a world of repositories, under the hypothesis that the container paths of
    distinct repositories are disjoint.
  \<^item> A3 and A11, as the freshness of names and the rules that encode them: a snapshot id, a blob UUID and a
    shard generation never repeat (the ghosts @{text system_created}, @{text system_minted_indices} and the
    clauses L1a, L1b); an index id is fresh when the index first enters the data or the entries, and a
    delete preserves every index id an entry names (the event carries @{text "preserved = entry_indices"}).
    The create's guard @{const create_indices_ok} says that it resolves index names against the safe data
    current when its task runs, and @{text create_name_ok} that it refuses a name already in the data.
  \<^item> A9: the store holds whole contents at every step, a read returns one of them or fails (a failed read
    ends a restore and writes nothing), and any version of a snapshot's metadata is valid. A10: a remote reader finds a root by listing and takes the
    highest root blob; the headline theorems of this theory are about the safe generation, and the
    theorem about what a remote reader observed (@{text remote_observed_snapshot_restorable}, with
    the reader as a world beside the system, A18: the read finds the data that the listing showed) is
    in @{text System_Remote_Reader}, which imports this theory.
    A12 needs no guard: the shard-level blob of a result is covered by its generation
    blob, which is a theorem (@{text chain_covered}).
  \<^item> Java changes the theorems depend on: JAVA-6 (the root generation is resolved before any write),
    JAVA-8 (a create generates its snapshot UUID afresh in its task), JAVA-9 (the marker task of a restore checks that the
    data the master read is the safe data, @{const restore_task_checks}, A26), JAVA-10 (the delete's commit preserves the index ids of
    the entries), JAVA-12 (the create's data matches the repository metadata, A25; with it the guard
    @{const create_indices_ok} is implied by the repository object's view, @{text System_Repository_View}). JAVA-11 (a delete that
    survives a loss and regain of mastership) is not an issue, and is a proof obligation of the takeover model.
  \<^item> Assumptions found by the model about behaviour the Java may not guarantee, each a candidate Java
    issue recorded in @{text "JAVA_ISSUES.md"} and asked of the maintainer in
    @{text "doc/questions-for-maintainer.md"}: JAVA-13 and A13 (a restore starts only when no root blob lies
    above the safe generation, because an ambiguously failed delete whose root a later write adopts
    would otherwise let a later delete drop an index under the running restore); JAVA-14 and A14 (a
    create refuses the name of a snapshot in an unresolved root, because the name is checked when a
    create starts and not when it finalizes); A15 (the root generation blob is written atomically);
    A17 (a late write of a data, metadata or shard generation blob has a fresh name, so it only leaks);
    A19 (the same for the late writes of a data node that left, and a late report of it is rejected);
    JAVA-15 and A18 (the remote reader's read of a root blob finds the data its listing showed, or
    fails: a root removed by a cleanup could otherwise be re-created by the late landing of a failed
    write, with data naming a snapshot that was never committed).
    The remaining open questions are Q1 to Q7 of that file, each with the model's standing answer.
  \<^item> The remaining modelling guards, which restrict the executions: the delete's targets are among the
    snapshots of the data it reads (@{text "targets \<subseteq> snapshots old"}), @{const restore_task_checks}
    (A26, the fix of JAVA-9), @{const create_indices_ok} (JAVA-12) and @{text create_name_ok}. The guards on the start of
    a finalize and of a delete that say the data is intact and sound are proved implied by every request
    the master can send (@{thm finalize_start_guards_implied}, @{thm delete_start_guards_implied}).

  \<^bold>\<open>What changed under failures.\<close> Every theorem below holds with its stated form, except
  @{text no_lost_updates}: a write that lands late at a generation the safe generation has already
  reached creates a stale root whose data lacks a later finalized snapshot, so the statement admits
  either the snapshot in the written data or a written blob that is an in-flight write at a generation not
  above the safe generation; such a root is never the greatest above the safe generation, so no
  resolution adopts it.

  The headline theorems of the plan that are not here: @{text failed_shard_not_claimed} (it needs the failure of a shard
  and a node) and @{text remote_observed_snapshot_restorable} (it needs the remote reader).
\<close>

subsection \<open>The repository is never corrupted\<close>

text \<open>The data at the safe generation, which every reader and every restore uses, is intact.\<close>

theorem repository_never_corrupted:
  assumes "system_reachable sys"
  shows "intact (system_store (system_common sys)) (safe_generation (system_sip sys))"
  using System_Create_Safety.repository_never_corrupted[OF assms] .

subsection \<open>A blob is referenced only after its writer was told success\<close>

text \<open>
  A write that is not atomic can fail and leave a partial blob under its final name (JAVA-4). The
  model counts only complete blobs as present (@{const present_blobs}), and every reference graph
  the theorems speak of is present, so no partial blob is referenced: every blob the data at the
  safe generation reaches holds complete content. A step never turns a complete blob into a partial
  one, since no step changes the content of a stored blob (it may only remove it): a partial blob
  appears only under a name that held no blob, whose writer was told failure.
\<close>

theorem written_before_referenced:
  assumes "system_reachable sys"
  shows "\<exists>repository_data.
           repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
             = Some repository_data
           \<and> (\<forall>blob_name \<in> reachable_blobs (system_store (system_common sys)) repository_data.
                \<exists>content. system_store (system_common sys) blob_name = Some content
                          \<and> content \<noteq> Partial_blob_content)"
proof -
  from repository_never_corrupted[OF assms] obtain repository_data where
    at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
           = Some repository_data"
    and reach: "reachable_blobs (system_store (system_common sys)) repository_data
                  \<subseteq> present_blobs (system_store (system_common sys))"
    by (auto simp: intact_def)
  show ?thesis
  proof (rule exI[of _ repository_data], intro conjI ballI)
    show "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
            = Some repository_data" by (rule at)
  next
    fix blob_name
    assume "blob_name \<in> reachable_blobs (system_store (system_common sys)) repository_data"
    with reach have "blob_name \<in> present_blobs (system_store (system_common sys))" by blast
    then show "\<exists>content. system_store (system_common sys) blob_name = Some content
                         \<and> content \<noteq> Partial_blob_content"
      by (auto simp: present_blobs_def)
  qed
qed

theorem complete_blobs_stay:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "blob_name \<in> present_blobs (system_store (system_common sys))"
  shows "blob_name \<in> present_blobs (system_store (system_common sys'))
         \<or> system_store (system_common sys') blob_name = None"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have "system_guarantee sys" by blast
  from System_Step_Writes.system_step_store(1)[OF this assms(2), rule_format, of blob_name] assms(3)
  show ?thesis by (auto simp: present_blobs_def)
qed

subsection \<open>A finalized snapshot is restorable\<close>

text \<open>
  Every blob a restore of a finalized snapshot reads is present (finalized: in the data at the safe
  generation). No premise that no delete has started is needed: the data at the safe generation is
  intact, whatever a delete has done. A delete of the snapshot removes it from that data before any of
  its blobs, and @{thm delete_is_all_or_nothing} says so.
\<close>

theorem created_snapshot_restorable:
  assumes "system_reachable sys" and "finalized sys snapshot_id"
  shows "restorable
             (system_store (system_common sys))
             (safe_generation (system_sip sys))
             snapshot_id"
  using System_Snapshot_Safety.created_snapshot_restorable[OF assms] .

subsection \<open>Root blobs are written once\<close>

text \<open>No create-if-absent write of a root blob ever finds the blob present, and no write replaces a blob.\<close>

theorem index_blobs_write_once:
  assumes "system_reachable sys"
  shows "\<not> root_index_blob_written_twice (system_root sys)"
    and "\<not> overwrote_blob (system_common sys)"
  using System_Create_Safety.index_blobs_write_once[OF assms]
    System_Create_Safety.blobs_never_overwritten[OF assms] by blast+

subsection \<open>A delete is all or nothing\<close>

text \<open>
  After a delete of a snapshot has started, including one whose outcome the master never learned, the
  snapshot is in the data at the safe generation either not at all or fully restorable, and no other
  snapshot is affected (@{thm delete_leaves_others}). Restated over both generations when a pending
  generation is readable.
\<close>

theorem delete_is_all_or_nothing:
  assumes "system_reachable sys" and "delete_started sys snapshot_id"
  shows "\<not> finalized sys snapshot_id
         \<or> restorable
               (system_store (system_common sys))
               (safe_generation (system_sip sys))
               snapshot_id"
  using System_Delete_Safety.delete_is_all_or_nothing[OF assms] .

subsection \<open>No lost updates\<close>

text \<open>
  A root generation blob that a step writes holds data that contains every snapshot that is finalized
  when it is written, unless a delete of it has started; the one exception is the late landing of a
  root write that was reported failed (assumption A17 and the contract of the root protocol): it
  creates a root blob at a generation that the safe generation has already reached, a stale root
  that is never the greatest and that no resolution adopts. A finalized snapshot stays finalized in
  every step until a delete of it starts (@{thm finalized_stays}).
\<close>

theorem no_lost_updates:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "finalized sys snapshot_id" and "\<not> delete_started sys snapshot_id"
    and "system_store (system_common sys) (Index_generation_blob root_generation) = None"
    and "system_store (system_common sys') (Index_generation_blob root_generation) = Some (Repository_data_blob written)"
  shows "snapshot_id \<in> snapshots written
         \<or> ((root_generation, written) \<in> root_inflight (system_root sys)
            \<and> root_generation \<le> generation (system_metadata (system_common sys)))"
  using System_Snapshot_Safety.no_lost_updates[OF assms] .

subsection \<open>The safe generation is monotonic\<close>

text \<open>
  In every step the safe generation does not decrease, and over any run it does not (@{thm safe_generation_never_decreases}).
  The pending generation is never below it and it is never the corrupted sentinel (@{thm generations_ordered}).
\<close>

theorem generation_monotonic:
  assumes "system_reachable sys" and "system_step participants sys sys'"
  shows "safe_generation (system_sip sys) \<le> safe_generation (system_sip sys')"
  using System_Create_Safety.generation_monotonic[OF assms] .

subsection \<open>Scheduling\<close>

text \<open>
  At most one shard snapshot is active per shard, a delete overlaps neither a snapshot nor another delete,
  a cleanup is exclusive, and at most one writer holds the root.
\<close>

theorem scheduling_exclusion:
  assumes "system_reachable sys"
  shows "at_most_one_active_shard_snapshot sys" and "no_delete_overlap sys"
    and "cleanup_exclusive sys" and "at_most_one_root_writer sys"
  using System_Scheduling_Safety.scheduling_exclusion[OF assms] by blast+

subsection \<open>The repository cleanup\<close>

text \<open>
  The repository cleanup (@{text TransportCleanupRepositoryAction}, @{text BlobStoreRepository.cleanup}) lists the root and the index containers, reads the data at the safe generation, and hands to the removal tails the root blobs of snapshots that data does not record, the
  root generations below it, and the index containers it does not name (@{const repository_cleanup_removals}). The entry of the
  cleanup excludes every snapshot, clone and delete (@{thm scheduling_exclusion}). Its list is DC-G1: no blob of it is reachable from
  the data it read, and, for the containers, no blob of a dropped container is protected (DC-G2: the protected set only holds
  blobs of live indices, and no index of the list is live). Whatever the tails then remove, they remove only unprotected blobs
  (@{thm removal_removes_only_unprotected}), so a cleanup never removes a blob of a restorable snapshot.
\<close>

theorem repository_cleanup_list_unreferenced:
  assumes "system_reachable sys" and "repository_cleanup_ready sys old"
    and "repository_cleanup_removals
             (system_store (system_common sys))
             old
             (safe_generation (system_sip sys))
             (held_indices (system_sip sys))
         =
          (blobs, containers)"
  shows "blobs \<inter> reachable_blobs (system_store (system_common sys)) old = {}"
  using assms(3) stale_root_blobs_unreferenced
  by (auto simp: repository_cleanup_removals_def)

theorem repository_cleanup_containers_unprotected:
  assumes "system_reachable sys" and "repository_cleanup_ready sys old"
    and "repository_cleanup_removals
             (system_store (system_common sys))
             old
             (safe_generation (system_sip sys))
             (held_indices (system_sip sys))
         =
          (blobs, containers)"
    and "index \<in> containers" and "blob_index blob_name = Some index"
  shows "blob_name \<notin> system_protected (removal_shared_of sys)"
proof
  assume protected: "blob_name \<in> system_protected (removal_shared_of sys)"
  from system_guarantee_and_live_set[OF assms(1)] have guarantee: "system_guarantee sys" and live: "live_set sys"
    by blast+
  from live have base: "live_set_base sys" by (simp add: live_set_def live_set_held_def)
  from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and restore_g: "restore_guarantee (system_restore sys) (restore_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from protected_blob_index_live[OF shard_g restore_g base protected assms(5)]
  have live_index: "index \<in> live_indices sys" .
  from base have register: "link_register_safe sys" and records: "link_records_active sys"
    and rows: "link_restore_rows sys" and minted: "link_store_minted sys"
    by (simp_all add: live_set_base_def container_links_def)
  have "index \<in> cleanup_dropped sys" using assms(2,3,4) by (auto simp: cleanup_dropped_def)
  from cleanup_dropped_ok[OF guarantee register records rows minted this] live_index
  show False by blast
qed

theorem repository_cleanup_list_keeps_restore_snapshot_blobs:
  assumes "system_reachable sys" and "repository_cleanup_ready sys old"
    and "repository_cleanup_removals
             (system_store (system_common sys))
             old
             (safe_generation (system_sip sys))
             (held_indices (system_sip sys))
         =
          (blobs, containers)"
    and "restore_runs (system_restore sys) key = Some run"
  shows "Snapshot_info_blob (restore_run_snapshot run) \<notin> blobs"
    and "Global_metadata_blob (restore_run_snapshot run) \<notin> blobs"
proof -
  from link_restore_snapshot_in_data[OF assms(1,4)]
  obtain data
    where "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
      and member: "restore_run_snapshot run \<in> snapshots data"
    by (auto simp: finalized_def)
  with assms(2) have "old = data" by (simp add: repository_cleanup_ready_def)
  with member assms(3) show "Snapshot_info_blob (restore_run_snapshot run) \<notin> blobs"
    and "Global_metadata_blob (restore_run_snapshot run) \<notin> blobs"
    by (auto simp: repository_cleanup_removals_def stale_root_blobs_def)
qed

theorem repository_cleanup_keeps_restorable_blobs:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
  shows "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
  using removal_keeps_safe_data_blobs[OF assms] .

end
