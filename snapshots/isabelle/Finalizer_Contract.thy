theory Finalizer_Contract
  imports Contract_Events Boundary_Events Repository_Data_Cleanup Repository_Data_References Repository_Ghosts
begin

section \<open>The finalizer as a component: state, rules, rely and guarantee\<close>

text \<open>
  The finalizer (FN, @{text "doc/contracts/finalizer.md"}) is a component with its own state types
  and its own rules. It imports only data-level theories: the blob container, the repository data,
  the cleanup list and the boundary events. It models @{text "BlobStoreRepository.finalizeSnapshot"}
  (one finalize at a time, SIP-G5). The root protocol is a black box to it: the finalizer sends the
  request @{const Write_index_gen} and receives @{const Published}, and the cleanup tail is not its
  own: it only emits the list.

  The local state is the finalize in flight. The shared state (@{text finalize_shared}) is the
  footprint of the rules:

  \<^item> the blob store, of which the rules read the root blob @{text "index-<expected generation>"} and
    write the metadata blobs of the snapshot (the root @{text "meta-"} and @{text "snap-"} blobs and
    the index @{text "meta-"} blobs), and which the clauses read through the references of the data;
  \<^item> two ghosts of the proofs: the UUIDs used so far (the supply of fresh names, A3) and whether a
    write replaced a blob;
  \<^item> a read-only view of the shard results of each snapshot in progress (the generation each shard
    reported). The shard blobs they name are in the blob store, written by the shard snapshotter.
    The master's snapshots-in-progress machine owns the view, and the Java reads it from the
    snapshot's entry. The finalizer copies the results of its snapshot when it starts, so it
    depends on nothing else in the view.

  Not in the footprint: the repository metadata register. The root protocol owns it. What the
  finalizer needs of the register is expressed through the root blobs: the expected generation is
  intact, and @{const Published} names a root blob that holds the data sent.

  Abstractions. The maximum snapshot count check, the legacy index metadata blob named after the
  snapshot, the resharding-adjusted metadata (always a fresh blob, and a case of the fresh choice
  below) and the identifier of the index metadata (see the rule that reads the existing data) are
  not modelled. Every failure outcome is not modelled: a metadata write or the root write that
  fails has no step, so @{const Finalize_failed} is never produced (FN-G3 is not modelled). The
  obsolete shard generations of the finalize context (clone, replaced statuses) are empty.
\<close>

subsection \<open>The state\<close>

text \<open>
  The positions of one @{text finalizeSnapshot} call, one per effect on a shared object, carrying
  the local variables live there (@{text "BlobStoreRepository.java:1942-2147"}).

  \<^item> @{text Read_existing_data}: the snapshot, its shard results and the expected generation, about
    to read the existing data and to choose the names of the index metadata blobs;
  \<^item> @{text Write_snapshot_metadata}: holds the existing data, the index metadata blob of each index
    and the set of blobs still to write. The root @{text "meta-"}, the index @{text "meta-"} and the
    root @{text "snap-"} blobs are written concurrently, in any order, one per step. When the set is
    empty the data is built and the request is sent;
  \<^item> @{text Await_publication}: the request is sent. Holds the expected generation, the existing
    data and the new data;
  \<^item> @{text Report_finalized}: the new root is committed. Holds the generation it was published
    as and the cleanup list, which is fixed here and never recomputed;
  \<^item> @{text Emit_cleanup_list}: the finalize has been reported done, the list is about to go out.
\<close>

datatype finalize_position =
    Read_existing_data snapshot_id shard_results generation
  | Write_snapshot_metadata snapshot_id shard_results generation repository_data
      "index_id \<Rightarrow> uuid option" "blob_name set"
  | Await_publication snapshot_id generation repository_data repository_data
  | Report_finalized snapshot_id generation repository_data repository_data generation "blob_name set"
  | Emit_cleanup_list snapshot_id generation repository_data repository_data generation "blob_name set"

text \<open>The local state: the finalize in flight, at most one (SIP-G5).\<close>

type_synonym finalize_local = "finalize_position option"

record finalize_shared = repository_ghosts +
  finalize_store :: repository_blob_store

text \<open>
  The events at the interface: the request that starts a finalize, the request sent to the root
  protocol, the result that comes back, the report to the master and the cleanup list.
\<close>

datatype finalizer_event =
    Finalize_requested finalize_request
  | Root_write_sent root_write_request
  | Root_published root_write_result
  | Finalize_reported finalize_response
  | Cleanup_emitted cleanup_request

subsection \<open>Data-level definitions\<close>

text \<open>
  The kinds of blob a finalize writes: the root @{text "meta-"} and @{text "snap-"} blobs and the
  index metadata blobs. The kinds that no other component writes.
\<close>

primrec is_metadata_blob :: "blob_name \<Rightarrow> bool"
  where "is_metadata_blob (Index_generation_blob generation) = False"
  | "is_metadata_blob (Snapshot_info_blob snapshot) = True"
  | "is_metadata_blob (Global_metadata_blob snapshot) = True"
  | "is_metadata_blob (Index_metadata_blob index uuid) = True"
  | "is_metadata_blob (Shard_generation_blob index shard uuid) = False"
  | "is_metadata_blob (Shard_snapshot_blob index shard snapshot) = False"
  | "is_metadata_blob (Data_blob index shard uuid) = False"

text \<open>
  The Java returns the data unchanged if the snapshot is already in it
  (@{text "RepositoryData.addSnapshot"}, @{text "RepositoryData.java:358-363"}), which is FN-G4.
  The data-level @{const add_snapshot} does not have that case. The case is unreachable while
  snapshot ids are fresh (A3, JAVA-8).
\<close>

definition finalize_add_snapshot ::
  "snapshot_id \<Rightarrow> shard_results \<Rightarrow> (index_id \<Rightarrow> uuid option) \<Rightarrow> repository_data \<Rightarrow> repository_data"
  where "finalize_add_snapshot snapshot results metas repository_data =
    (if snapshot \<in> snapshots repository_data then repository_data
     else add_snapshot snapshot results metas repository_data)"

text \<open>
  The existing data already maps an index to this index metadata blob: some snapshot of the data
  uses it. The Java looks the blob up by the identifier of the index metadata
  (@{text "IndexMetaDataGenerations.buildUniqueIdentifier"}), which the model does not have. An
  identifier is in the Java's map exactly while some snapshot uses its blob, so the model lets the
  choice between reuse and a fresh blob be free for each index, and restricts a reuse to a blob the
  data already maps.
\<close>

definition reuses_index_metadata :: "repository_data \<Rightarrow> index_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "reuses_index_metadata existing index uuid =
    (\<exists>other \<in> snapshots existing. index_meta_data_generations existing other index = Some uuid)"

text \<open>The index metadata blobs a finalize writes: the ones that are not reused. Each has a fresh UUID.\<close>

definition fresh_index_metadata ::
  "repository_data \<Rightarrow> (index_id \<Rightarrow> uuid option) \<Rightarrow> (index_id \<times> uuid) set"
  where "fresh_index_metadata existing metas =
    {(index, uuid). metas index = Some uuid \<and> \<not> reuses_index_metadata existing index uuid}"

text \<open>The blobs a finalize writes: the root blobs of the snapshot and the fresh index metadata blobs.\<close>

definition new_metadata_blobs ::
  "snapshot_id \<Rightarrow> repository_data \<Rightarrow> (index_id \<Rightarrow> uuid option) \<Rightarrow> blob_name set"
  where "new_metadata_blobs snapshot existing metas =
    {Snapshot_info_blob snapshot, Global_metadata_blob snapshot}
    \<union> {Index_metadata_blob index uuid | index uuid. (index, uuid) \<in> fresh_index_metadata existing metas}"

text \<open>
  The shard results of a snapshot are complete in the store: for each shard that reported, the shard
  snapshot blob, and the shard generation blob that the result names, are present with every data
  blob they list (SH-G1).
\<close>

definition finalize_results_ok :: "repository_blob_store \<Rightarrow> snapshot_id \<Rightarrow> shard_results \<Rightarrow> bool"
  where "finalize_results_ok repository_store snapshot results =
    (\<forall>index shard generation. results (index, shard) = Some generation
       \<longrightarrow> shard_snapshot_blob_ok repository_store index shard snapshot
         \<and> (\<forall>uuid. generation = Shard_generation uuid
              \<longrightarrow> shard_generation_blob_ok repository_store index shard uuid))"

text \<open>
  The shard-level @{text "snap-"} blob of a result lists data blobs of the shard generation blob the
  result names: the generation blob lists every file of every snapshot it holds (SH-G1, the write of
  the shard generation blob precedes that of the @{text "snap-"} blob and lists the same files).
  Every result names a generation (the shard snapshotter reports no other). D65: this is a guard of
  the start, a precondition of the same kind as @{const finalize_results_ok}; it excludes nothing in
  the model, where the two blobs are written from one set of files, and it is what lets the system
  show that a finalize does not newly protect a listed data blob.
\<close>

definition finalize_results_covered :: "repository_blob_store \<Rightarrow> snapshot_id \<Rightarrow> shard_results \<Rightarrow> bool"
  where "finalize_results_covered repository_store snapshot results =
    (\<forall>index shard generation. results (index, shard) = Some generation
       \<longrightarrow> (\<exists>uuid. generation = Shard_generation uuid
                  \<and> blob_children repository_store (Shard_snapshot_blob index shard snapshot)
                      \<subseteq> blob_children repository_store (Shard_generation_blob index shard uuid)))"

subsection \<open>The rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a blob-store call is
  one step, and local computation merges into the neighbouring effect.
\<close>

text \<open>
  Start of @{text finalizeSnapshot} (@{text "BlobStoreRepository.java:1942-1973"}), the event
  @{const Finalize_start}. The event carries the snapshot, the expected generation and the shard
  results that the master's entry holds (the finalizer does not read them from elsewhere). The guard is the precondition of the event:

  \<^item> the expected generation is intact (it is the safe generation, RP-G5, which SIP-G5 re-bases the
    finalize on);
  \<^item> the root @{text "meta-"} and @{text "snap-"} blobs of the snapshot are absent (FN-R3: the id
    is fresh, A3 and JAVA-8, SIP-G9);
  \<^item> the shard results are complete (FN-R1 at the start: SH-G1 when each was accepted).
\<close>

definition finalize_start ::
  "snapshot_id \<Rightarrow> generation \<Rightarrow> shard_results \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local \<Rightarrow> finalize_shared
    \<Rightarrow> bool"
  where "finalize_start snapshot expected request_results local shared local' shared' =
    (local = None
     \<and> intact (finalize_store shared) expected
     \<and> finalize_store shared (Snapshot_info_blob snapshot) = None
     \<and> finalize_store shared (Global_metadata_blob snapshot) = None
     \<and> finalize_results_ok (finalize_store shared) snapshot request_results
     \<and> finalize_results_covered (finalize_store shared) snapshot request_results
     \<and> local' = Some (Read_existing_data snapshot request_results expected)
     \<and> shared' = shared)"

text \<open>
  Step 1 of @{text finalizeSnapshot} (@{text "BlobStoreRepository.java:1974"}), and the choice of the
  index metadata blobs (@{text "lines 2040-2090"}). The Java reads @{text getRepositoryData}, which
  is normally the cached copy. The model reads the root blob @{text "index-<expected>"}, or takes
  the empty data for the empty generation, which has no blob. The Java reads the cache, so the model
  is a deliberate over-approximation: it lets the data be as fresh as the read. In the Java the
  existing data is a local variable that never changes. The model keeps what it read.

  For each index of the snapshot, @{text metas} gives the index metadata blob. Either the existing
  data already maps the index to it and nothing is written for it (the deduplication of
  @{text "lines 2070-2072"}), or its UUID is fresh and a blob is written. The choice is free
  for each index (see @{const reuses_index_metadata}). The fresh UUIDs go into the used set in the
  same step, because the choice is local and the supply is a ghost of the model.
\<close>

definition finalize_read_existing_data ::
  "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_read_existing_data local shared local' shared' =
    (\<exists>snapshot results expected existing metas repository_store'.
       local = Some (Read_existing_data snapshot results expected)
       \<and> (if expected = empty_repo_gen
          then existing = empty_repository_data \<and> repository_store' = finalize_store shared
          else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                 read_blob (Index_generation_blob expected) (finalize_store shared))
       \<and> (\<forall>index. (metas index \<noteq> None) = (\<exists>shard. results (index, shard) \<noteq> None))
       \<and> (\<forall>index uuid. (index, uuid) \<in> fresh_index_metadata existing metas
             \<longrightarrow> uuid \<notin> chosen_uuids shared)
       \<and> local' = Some (Write_snapshot_metadata
                            snapshot
                            results
                            expected
                            existing
                            metas
                            (new_metadata_blobs snapshot existing metas))
       \<and> shared' = shared\<lparr>
         finalize_store := repository_store',
         chosen_uuids   := chosen_uuids shared
                                  \<union> {uuid. \<exists>index. (index, uuid) \<in> fresh_index_metadata existing metas}
       \<rparr>)"

text \<open>
  One of the concurrent writes of step 3 (@{text "BlobStoreRepository.java:1996-2102"}): the root
  @{text "meta-<snapshot uuid>.dat"}, an index @{text "meta-<uuid>.dat"} or the root
  @{text "snap-<snapshot uuid>.dat"}. They are format writes with @{text failIfAlreadyExists}
  false, forked on the snapshot pool in any order, so each step writes one blob of the outstanding
  set. A metadata blob that was written is not written again. The overwrite ghost records a write
  that replaced a blob, which the guarantee shows never happens (FN-R5, A9, for the derived names).
\<close>

definition finalize_write_metadata_blob ::
  "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_write_metadata_blob local shared local' shared' =
    (\<exists>snapshot results expected existing metas outstanding blob_name response repository_store'.
       local = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding)
       \<and> blob_name \<in> outstanding
       \<and> (response, repository_store') \<in>
           write_blob False blob_name (metadata_blob_content blob_name) (finalize_store shared)
       \<and> local' = Some (Write_snapshot_metadata
                            snapshot
                            results
                            expected
                            existing
                            metas
                            (outstanding - {blob_name}))
       \<and> shared' = shared\<lparr>
         finalize_store := repository_store',
         overwrote_blob := (overwrote_blob shared
                            \<or> finalize_store shared blob_name \<noteq> None)
       \<rparr>)"

text \<open>
  Step 4 of @{text finalizeSnapshot} (@{text "BlobStoreRepository.java:2109-2133"}): when every
  metadata write is done, compute the new data with @{text addSnapshot} (local, merged into the
  effect that follows) and call @{text writeIndexGen} with the expected generation. The step is
  the event @{const Write_index_gen}. It changes no shared object.
\<close>

definition finalize_send_write_index_gen ::
  "repository_data \<Rightarrow> generation \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local
    \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_send_write_index_gen new_data expected local shared local' shared' =
    (\<exists>snapshot results existing metas.
       local = Some (Write_snapshot_metadata snapshot results expected existing metas {})
       \<and> new_data = finalize_add_snapshot snapshot results metas existing
       \<and> local' = Some (Await_publication snapshot expected existing new_data)
       \<and> shared' = shared)"

text \<open>
  The result of the root protocol (@{text "BlobStoreRepository.java:2135"}): the event
  @{const Published}. What the finalizer needs of the root protocol (FN-R2) is the guard: the
  generation is above the expected one and above the empty generation, and its root blob holds the
  data that was sent. The cleanup
  list is fixed here, from the expected and new generations and the existing and new data
  (@{text "cleanupOldMetadata"}, @{text "lines 2224-2262"}); the Java computes it after reporting
  done, in local computation that nothing can interfere with. The list is then carried unchanged.
\<close>

definition finalize_receive_published ::
  "generation \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_receive_published new_generation local shared local' shared' =
    (\<exists>snapshot expected existing new_data.
       local = Some (Await_publication snapshot expected existing new_data)
       \<and> expected < new_generation
       \<and> empty_repo_gen < new_generation
       \<and> finalize_store shared (Index_generation_blob new_generation)
           = Some (Repository_data_blob new_data)
       \<and> local' = Some (Report_finalized
                            snapshot
                            expected
                            existing
                            new_data
                            new_generation
                            (cleanup_old_metadata_blobs expected new_generation existing new_data))
       \<and> shared' = shared)"

text \<open>
  The report to the master (@{text "l.onResponse"}, @{text "BlobStoreRepository.java:2135-2147"}):
  the event @{const Finalize_done}, before the cleanup runs.
\<close>

definition finalize_report_done ::
  "snapshot_id \<Rightarrow> generation \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local
    \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_report_done snapshot new_generation local shared local' shared' =
    (\<exists>expected existing new_data cleanup_list.
       local = Some (Report_finalized
                         snapshot
                         expected
                         existing
                         new_data
                         new_generation
                         cleanup_list)
       \<and> local' = Some (Emit_cleanup_list
                            snapshot
                            expected
                            existing
                            new_data
                            new_generation
                            cleanup_list)
       \<and> shared' = shared)"

text \<open>
  The hand-over of the list to the cleanup tail (@{text "cleanupOldMetadata"} schedules the removal,
  @{text "BlobStoreRepository.java:2263-2285"}): the event @{const Cleanup_list}. The removals are
  not the finalizer's. The finalize ends.
\<close>

definition finalize_emit_cleanup_list ::
  "blob_name set \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_emit_cleanup_list cleanup_list local shared local' shared' =
    (\<exists>snapshot expected existing new_data new_generation.
       local = Some (Emit_cleanup_list
                         snapshot
                         expected
                         existing
                         new_data
                         new_generation
                         cleanup_list)
       \<and> local' = None
       \<and> shared' = shared)"

subsection \<open>The labelled step and the initial states\<close>

definition finalizer_step ::
  "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalizer_event option \<Rightarrow> finalize_local \<Rightarrow> finalize_shared
    \<Rightarrow> bool"
  where "finalizer_step local shared event local' shared' =
    ((event = None
      \<and> (finalize_read_existing_data local shared local' shared'
         \<or> finalize_write_metadata_blob local shared local' shared'))
     \<or> (\<exists>snapshot expected request_results.
          event = Some (Finalize_requested (Finalize_start snapshot expected request_results))
          \<and> finalize_start snapshot expected request_results local shared local' shared')
     \<or> (\<exists>new_data expected.
          event = Some (Root_write_sent (Write_index_gen new_data expected))
          \<and> finalize_send_write_index_gen new_data expected local shared local' shared')
     \<or> (\<exists>new_generation.
          event = Some (Root_published (Published new_generation))
          \<and> finalize_receive_published new_generation local shared local' shared')
     \<or> (\<exists>snapshot new_generation.
          event = Some (Finalize_reported (Finalize_done snapshot new_generation))
          \<and> finalize_report_done snapshot new_generation local shared local' shared')
     \<or> (\<exists>cleanup_list.
          event = Some (Cleanup_emitted (Cleanup_list cleanup_list))
          \<and> finalize_emit_cleanup_list cleanup_list local shared local' shared'))"

text \<open>The view of the shard results is whatever the master has; the rest of the state is empty.\<close>

definition finalizer_initial :: "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalizer_initial local shared =
    (local = None
     \<and> finalize_store shared = Map.empty
     \<and> chosen_uuids shared = {}
     \<and> \<not> overwrote_blob shared)"

subsection \<open>The rely\<close>

text \<open>
  The environment is every other component. What the finalizer assumes of it is a relation on the
  shared state, indexed by the local state, in named conjuncts. Each cites its contract id and the
  component whose guarantee discharges it. No conjunct says anything about the view of the shard
  results, which the finalizer copies when it starts.
\<close>

text \<open>
  The shard results of the finalize in flight, up to the build of the data (FN-R1): every blob of
  the shard results of the snapshot, with the data blobs they name, that is present stays present.
  Discharged by SH-G1 (present when reported), DC-G2 and SIP-G3 (nothing removes them meanwhile).
\<close>

primrec finalize_position_results :: "finalize_position \<Rightarrow> (snapshot_id \<times> shard_results) option"
  where "finalize_position_results (Read_existing_data snapshot results expected) = Some (snapshot, results)"
  | "finalize_position_results (Write_snapshot_metadata
                                    snapshot
                                    results
                                    expected
                                    existing
                                    metas
                                    outstanding)
     =
      Some (snapshot, results)"
  | "finalize_position_results (Await_publication snapshot expected existing new_data) = None"
  | "finalize_position_results (Report_finalized
                                    snapshot
                                    expected
                                    existing
                                    new_data
                                    published
                                    cleanup_list)
     =
      None"
  | "finalize_position_results (Emit_cleanup_list
                                    snapshot
                                    expected
                                    existing
                                    new_data
                                    published
                                    cleanup_list)
     =
      None"

definition rely_finalize_shard_results_stay :: "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "rely_finalize_shard_results_stay local shared shared' =
    (\<forall>position snapshot results. local = Some position
       \<longrightarrow> finalize_position_results position = Some (snapshot, results)
       \<longrightarrow> (\<forall>blob_name \<in> blob_closure
                              (finalize_store shared)
                              (snapshot_shard_blobs snapshot results).
              finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None))"

text \<open>The expected generation of a finalize that has not yet sent its request.\<close>

primrec finalize_position_expected :: "finalize_position \<Rightarrow> generation option"
  where "finalize_position_expected (Read_existing_data snapshot results expected) = Some expected"
  | "finalize_position_expected (Write_snapshot_metadata
                                     snapshot
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)
     =
      Some expected"
  | "finalize_position_expected (Await_publication snapshot expected existing new_data) = None"
  | "finalize_position_expected (Report_finalized
                                     snapshot
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      None"
  | "finalize_position_expected (Emit_cleanup_list
                                     snapshot
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      None"

text \<open>
  The expected generation, until the request is sent (FN-R2, RP-G5, RP-R4): while the finalize
  builds on it, it is the safe generation. Its root blob and every blob its data reaches that are
  present stay present. Discharged by RP-G5 (the safe generation is intact) and DC-G2 (a removal
  skips the blobs of the safe generation).
\<close>

definition rely_finalize_expected_stays :: "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "rely_finalize_expected_stays local shared shared' =
    (\<forall>position expected repository_data. local = Some position
       \<longrightarrow> finalize_position_expected position = Some expected
       \<longrightarrow> repository_data_at (finalize_store shared) expected = Some repository_data
       \<longrightarrow> (expected \<noteq> empty_repo_gen
             \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None)
         \<and> (\<forall>blob_name \<in> reachable_blobs (finalize_store shared) repository_data.
              finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None))"

text \<open>
  The blobs the position has written or built a reference to, which must stay until the commit and
  until it reports. Before the data is built, the metadata blobs the snapshot will name. Once it is
  built, every blob the new data reaches. After the commit, also the root blob that holds the new
  data.
\<close>

primrec finalize_position_protected :: "repository_blob_store \<Rightarrow> finalize_position \<Rightarrow> blob_name set"
  where "finalize_position_protected repository_store (Read_existing_data snapshot results expected) = {}"
  | "finalize_position_protected repository_store
       (Write_snapshot_metadata snapshot results expected existing metas outstanding)
     = snapshot_metadata_blobs snapshot metas"
  | "finalize_position_protected repository_store (Await_publication
                                                       snapshot
                                                       expected
                                                       existing
                                                       new_data)
     =
      reachable_blobs repository_store new_data"
  | "finalize_position_protected repository_store
       (Report_finalized snapshot expected existing new_data published cleanup_list)
     = insert (Index_generation_blob published) (reachable_blobs repository_store new_data)"
  | "finalize_position_protected repository_store
       (Emit_cleanup_list snapshot expected existing new_data published cleanup_list) = {}"

text \<open>
  FN-G2's counterpart in the rely, the blobs FN adds to the protected set (the finalizer contract,
  @{text "Protected blobs it adds"}): nothing removes the blobs the finalize wrote, or that its
  data references, from the moment it has them until the new root is committed and reported.
  Discharged by DC-G2 (the removal skips the protected set) and SIP-G3, SIP-G4 (no delete or cleanup
  runs).
\<close>

definition rely_finalize_references_stay :: "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "rely_finalize_references_stay local shared shared' =
    (\<forall>position. local = Some position
       \<longrightarrow> (\<forall>blob_name \<in> finalize_position_protected (finalize_store shared) position.
              finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None))"

text \<open>
  FN-R3 and FN-R4: nobody else creates a metadata blob. Only a finalize writes these kinds, one at
  a time (SIP-G5), and the shard snapshotter, the root protocol, the removal and the restore write
  none. Discharged by SH-G2 (confinement to shard containers), RP (root blobs only), DC (removes
  only), SIP-G5 (serial).
\<close>

definition rely_finalize_metadata_unwritten :: "finalize_shared \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "rely_finalize_metadata_unwritten shared shared' =
    (\<forall>blob_name. is_metadata_blob blob_name \<and> finalize_store shared blob_name = None
       \<longrightarrow> finalize_store shared' blob_name = None)"

text \<open>
  FN-R5 (A9, BC-G3): no present blob changes its content. The environment may remove a blob and
  create an absent one, never replace one. Discharged by BC-G3 and the no-overwrite guarantees of
  SH, RP and DC.
\<close>

definition rely_finalize_blobs_write_once :: "finalize_shared \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "rely_finalize_blobs_write_once shared shared' =
    (\<forall>blob_name. finalize_store shared blob_name \<noteq> None
       \<longrightarrow> finalize_store shared' blob_name = finalize_store shared blob_name
         \<or> finalize_store shared' blob_name = None)"

text \<open>
  FN-R3 (A3): the supply of UUIDs. The used set only grows, a blob named by a UUID exists only for a
  used UUID, and the environment replaces no blob. Discharged by A3 for the supply, and by the
  no-overwrite guarantees of the other components for the ghost.
\<close>

definition rely_finalize_fresh :: "finalize_shared \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "rely_finalize_fresh shared shared' =
    (chosen_uuids shared \<subseteq> chosen_uuids shared'
     \<and> (overwrote_blob shared' \<longrightarrow> overwrote_blob shared)
     \<and> (\<forall>blob_name uuid. finalize_store shared' blob_name \<noteq> None
          \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared'))"

definition finalizer_rely :: "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalizer_rely local shared shared' =
    (rely_finalize_shard_results_stay local shared shared'
     \<and> rely_finalize_expected_stays local shared shared'
     \<and> rely_finalize_references_stay local shared shared'
     \<and> rely_finalize_metadata_unwritten shared shared'
     \<and> rely_finalize_blobs_write_once shared shared'
     \<and> rely_finalize_fresh shared shared')"

interpretation finalizer:
  labelled_rely_guarantee finalizer_initial finalizer_step finalizer_rely .

subsection \<open>The guarantee\<close>

text \<open>The store holds a blob named by a UUID only for a UUID that has been used.\<close>

definition finalize_uuid_blobs_used :: "finalize_shared \<Rightarrow> bool"
  where "finalize_uuid_blobs_used shared =
    (\<forall>blob_name uuid. finalize_store shared blob_name \<noteq> None \<longrightarrow> blob_uuid blob_name = Some uuid
       \<longrightarrow> uuid \<in> chosen_uuids shared)"

text \<open>
  The shard generation blobs that the existing data names have used UUIDs. They are present when the
  existing data is read, and the cleanup list at the end names some of them after they may be gone.
\<close>

definition shard_generations_used :: "finalize_shared \<Rightarrow> repository_data \<Rightarrow> bool"
  where "shard_generations_used shared existing =
    (\<forall>index shard uuid. shard_generations existing index shard = Some (Shard_generation uuid)
       \<longrightarrow> uuid \<in> chosen_uuids shared)"

text \<open>
  What holds at each position (FN-G1, FN-G2, FN-G5).

  \<^item> Before the existing data is read, the expected generation is intact, the shard results are
    complete and the root blobs of the snapshot are absent.
  \<^item> While the metadata is written, the existing data is the data of the expected generation and its
    references are present, the outstanding blobs are absent and have used names, and every other
    blob the snapshot names is present.
  \<^item> Once the data is built, its references are present (write-before-reference), it contains the
    snapshot and keeps every snapshot of the existing data.
  \<^item> After the commit, the root blob of the generation holds the data, and the cleanup list is the
    function of the expected generation, the new generation and the two data that it was fixed as.
\<close>

primrec finalize_position_ok :: "finalize_shared \<Rightarrow> finalize_position \<Rightarrow> bool"
  where "finalize_position_ok shared (Read_existing_data snapshot results expected) =
    (intact (finalize_store shared) expected
     \<and> finalize_results_ok (finalize_store shared) snapshot results
     \<and> finalize_store shared (Snapshot_info_blob snapshot) = None
     \<and> finalize_store shared (Global_metadata_blob snapshot) = None)"
  | "finalize_position_ok shared (Write_snapshot_metadata
                                      snapshot
                                      results
                                      expected
                                      existing
                                      metas
                                      outstanding)
     =
    (repository_data_at (finalize_store shared) expected = Some existing
     \<and> references_present (finalize_store shared) existing
     \<and> finalize_results_ok (finalize_store shared) snapshot results
     \<and> outstanding \<subseteq> snapshot_metadata_blobs snapshot metas
     \<and> (\<forall>blob_name \<in> outstanding. finalize_store shared blob_name = None
                                  \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared))
     \<and> snapshot_metadata_blobs snapshot metas - outstanding \<subseteq> present_blobs (finalize_store shared))"
  | "finalize_position_ok shared (Await_publication snapshot expected existing new_data) =
    (shard_generations_used shared existing
     \<and> references_present (finalize_store shared) new_data
     \<and> snapshot \<in> snapshots new_data
     \<and> keeps_snapshots existing new_data)"
  | "finalize_position_ok shared (Report_finalized
                                      snapshot
                                      expected
                                      existing
                                      new_data
                                      published
                                      cleanup_list)
     =
    (empty_repo_gen < published
     \<and> shard_generations_used shared existing
     \<and> finalize_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)
     \<and> references_present (finalize_store shared) new_data
     \<and> snapshot \<in> snapshots new_data
     \<and> keeps_snapshots existing new_data
     \<and> cleanup_list = cleanup_old_metadata_blobs expected published existing new_data)"
  | "finalize_position_ok shared (Emit_cleanup_list
                                      snapshot
                                      expected
                                      existing
                                      new_data
                                      published
                                      cleanup_list)
     =
    (shard_generations_used shared existing
     \<and> snapshot \<in> snapshots new_data
     \<and> keeps_snapshots existing new_data
     \<and> cleanup_list = cleanup_old_metadata_blobs expected published existing new_data)"

definition finalizer_guarantee :: "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalizer_guarantee local shared =
    (\<not> overwrote_blob shared
     \<and> finalize_uuid_blobs_used shared
     \<and> (\<forall>position. local = Some position \<longrightarrow> finalize_position_ok shared position))"

end
