theory Removal_Tails_Contract
  imports Contract_Events Boundary_Events Repository_Data_Remove
begin

section \<open>The removal tails as a component: state, rules, rely and guarantee\<close>

text \<open>
  The removal tails (DC, @{text "doc/contracts/delete-and-cleanup.md"}) are the activity that removes
  blobs from the blob container after an operation has reported completion. The finalizer fixes a
  list of blobs when it commits its new root and the delete fixes a list of blobs and index
  containers when it commits its own. Each emits the list as an event, and the tail runs from it:
  @{text "BlobStoreRepository.cleanupOldMetadata"} for a finalize and
  @{text "cleanupUnlinkedShardLevelBlobs"} with @{text "cleanupUnlinkedRootAndIndicesBlobs"} for a
  delete (the Java is read in @{text "steps/M5-2-java-notes.md"}). A tail outlives the operation
  that emitted it (SIP-G10), overlaps the operations that follow and the tails of earlier
  operations, and removes one blob at a time in any order.

  The local state is the removal records, as many as there are tails running. The shared state is
  the blob container, which the tails only read (the listing of a container) and remove from, and
  @{text removal_view}, whatever else the protected set reads. The component never changes the
  view. It has no say in what is protected: the protected set is a parameter, a function
  @{text protected_blobs} of the shared state (locale @{text removal_tails}), which the composition
  instantiates with the real set, built from the states of the shard snapshotter, the finalizer,
  the restore and the root protocol. The component's guarantee DC-G2 says that no removal step
  removes a blob of that set. It follows from the rely, which says what the environment may do to
  the set (@{text "Removal_Tails_Rely"} lists the conjuncts and who discharges each).

  Events in: the lists of the finalizer (@{const Cleanup_list}) and of the delete
  (@{const Delete_cleanup_list}). Events out: none.

  Abstractions. The Java deletes with bulk calls whose blobs disappear one by one, in order or in
  batches; the model removes one blob per step in any order, which includes every such run. A
  failed bulk delete has removed any subset of what it was given; the tail logs it and does not
  retry, so what stayed is leaked, an orphan, and nothing else changes (@{text removal_abandon}).
  A retried removal and the tails running while the master changes are not modelled. A container drop
  is one listing effect followed by the removal of what was found (the Java lists and deletes in
  pages, which only differs when something writes into the container, and the rely says nothing
  does). A container that is already gone lists nothing, so its drop does nothing. DC-G7 (no
  retention window) is an argument about stale readers and zombies and belongs to phase F.
\<close>

subsection \<open>The state\<close>

text \<open>
  The shared state: the blob container, and the view, the part of the system's shared state that
  the protected set reads and that this component never changes. The view is a type parameter
  because the component does not know what the composition keeps in it.
\<close>

record 'view removal_shared =
  removal_store :: repository_blob_store
  removal_view :: 'view

text \<open>
  One tail. The first two fields are the list the operation fixed, as received, and they never
  change. The other two are the work left: the blobs still to remove, and the index containers still
  to list and drop. Listing a container moves the blobs it holds into the first of them.
\<close>

record removal_record =
  removal_list_blobs :: "blob_name set"
  removal_list_containers :: "index_id set"
  removal_blobs_left :: "blob_name set"
  removal_containers_left :: "index_id set"

text \<open>
  The local state: the tails in flight, keyed by a number that only tells them apart, and a ghost,
  the lists received so far (@{text removal_received}), which lets DC-G3 say that a record exists
  only because its list was emitted.
\<close>

record removal_local =
  removal_records :: "nat \<Rightarrow> removal_record option"
  removal_received :: "(blob_name set \<times> index_id set) set"

text \<open>
  The events at the interface: the two lists, each from the operation that fixed it. A finalize
  list names blobs only, so it is received with no containers.
\<close>

datatype removal_event =
    Finalize_list_received cleanup_request
  | Delete_list_received delete_cleanup_request

subsection \<open>Data-level definitions\<close>

text \<open>
  The blobs whose names put them in one of the index containers, @{text "indices/<index id>/"}: the
  index metadata blobs and everything in the shard containers of the index.
\<close>

definition blobs_in_containers :: "index_id set \<Rightarrow> blob_name set"
  where "blobs_in_containers containers = {blob_name. \<exists>index \<in> containers. blob_index blob_name = Some index}"

text \<open>The blobs that are present in the store and are in one of the index containers.\<close>

definition container_blobs :: "repository_blob_store \<Rightarrow> index_id set \<Rightarrow> blob_name set"
  where "container_blobs repository_store containers =
    {blob_name \<in> blobs_in_containers containers. repository_store blob_name \<noteq> None}"

subsection \<open>The component, parameterised by the protected set\<close>

text \<open>
  The protected set is a function of the shared state, and the only thing the component needs to
  know about it is that removing blobs never adds a blob to it: a removal leaves the set as it was
  or smaller. The real set is built from the references of the data and the history a shard
  snapshot reads, which are protected through the store only as the closure of a set of roots, so
  that removing a blob can only shrink the closure. The composition proves this for the real set.
\<close>

locale removal_tails =
  fixes protected_blobs :: "'view removal_shared \<Rightarrow> blob_name set"
  assumes protected_blobs_shrink_on_removal:
    "protected_blobs (shared\<lparr>removal_store := delete_blobs_effect blob_names (removal_store shared)\<rparr>)
       \<subseteq> protected_blobs shared"
begin

subsection \<open>The rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a listing is one step,
  and so is the removal of one blob.
\<close>

text \<open>
  A tail starts: the list of an operation arrives. The Java creates the tasks after the operation's
  response, so the record cannot exist before the list was emitted (DC-G3). The guard is the
  precondition of the event: the list names no protected blob, and no present blob of a container to
  drop is protected, at the state in which the list is received. That is a fact about the emitter's
  list (FN-G5 and the delete's list properties for the data side, the composition for the in-flight
  side), and the rely keeps it true afterwards. The record is new: the key is unused.
\<close>

definition removal_create_record ::
  "blob_name set \<Rightarrow> index_id set \<Rightarrow> removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> removal_local \<Rightarrow>
    'view removal_shared \<Rightarrow> bool"
  where "removal_create_record blobs containers local shared local' shared' =
    (\<exists>key. removal_records local key = None
           \<and> blobs \<inter> protected_blobs shared = {}
           \<and> container_blobs (removal_store shared) containers \<inter> protected_blobs shared = {}
           \<and> local' = local\<lparr>
             removal_records  := (removal_records local)
                (key \<mapsto> \<lparr>
                  removal_list_blobs      = blobs,
                  removal_list_containers = containers,
                  removal_blobs_left      = blobs,
                  removal_containers_left = containers
                \<rparr>),
             removal_received := insert (blobs, containers) (removal_received local)
           \<rparr>
           \<and> shared' = shared)"

text \<open>
  Remove one blob of a tail (@{text "deleteFromContainer"}, @{text "BlobStoreRepository.java:2386-2405"},
  which calls @{text deleteBlobsIgnoringIfNotExists}): a blob that is absent is not an error and the
  store is unchanged. The bulk call of the Java is one such step per blob, in any order.
\<close>

definition removal_remove_blob ::
  "nat \<Rightarrow> blob_name \<Rightarrow> removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> removal_local \<Rightarrow>
    'view removal_shared \<Rightarrow> bool"
  where "removal_remove_blob key blob_name local shared local' shared' =
    (\<exists>record response repository_store'.
       removal_records local key = Some record
       \<and> blob_name \<in> removal_blobs_left record
       \<and> (response, repository_store') \<in>
           delete_blobs_ignoring_if_not_exists {blob_name} (removal_store shared)
       \<and> response = Blob_Container.Delete_succeeded
       \<and> local' = local\<lparr>
                      removal_records := (removal_records local)
                        (key \<mapsto> record\<lparr>removal_blobs_left := removal_blobs_left record - {blob_name}\<rparr>)
                    \<rparr>
       \<and> shared' = shared\<lparr>removal_store := repository_store'\<rparr>)"

text \<open>
  Drop an index container, first half (@{text "cleanupUnlinkedRootAndIndicesBlobs"},
  @{text "BlobStoreRepository.java:1650-1664"}, @{text "BlobContainer.delete"}): list the blobs that
  are in the container when the task runs. The blobs found are then removed one by one like any
  other. A container that is already gone is listed as empty. The container leaves the tail's work
  left in the same step.
\<close>

definition removal_list_container ::
  "nat \<Rightarrow> index_id \<Rightarrow> removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> removal_local \<Rightarrow>
    'view removal_shared \<Rightarrow> bool"
  where "removal_list_container key container local shared local' shared' =
    (\<exists>record found repository_store'.
       removal_records local key = Some record
       \<and> container \<in> removal_containers_left record
       \<and> (found, repository_store') \<in>
           list_blobs_by_prefix
               (\<lambda>blob_name index. blob_index blob_name = Some index)
               container
               (removal_store shared)
       \<and> local' = local\<lparr>
                      removal_records := (removal_records local)
                        (key \<mapsto> record\<lparr>
                          removal_blobs_left      := removal_blobs_left record \<union> found,
                          removal_containers_left := removal_containers_left record - {container}
                        \<rparr>)
                    \<rparr>
       \<and> shared' = shared\<lparr>removal_store := repository_store'\<rparr>)"

text \<open>
  A bulk delete of the tail fails part way (@{text "deleteFromContainer"}, @{text "BlobContainer.delete"}
  of an index container; the tail catches the exception, logs it and does not retry,
  @{text "BlobStoreRepository.java:1604-1613"}, @{text "1630-1640"} and @{text "1650-1664"}). The
  call was given some of the blobs left. It removed any subset of them and the rest stay in the
  store. A container drop that fails is abandoned without effect here: a drop that failed after it
  removed some blobs is the listing of the container, the removal of those blobs one by one, and
  then this step for the others. The record no longer has the abandoned blobs and containers to
  remove: the blobs that stayed, and the blobs of an abandoned container, are leaked, orphans
  (D81). The tasks of one record run apart from each other, so a record can lose some of its work
  this way and carry on with the rest.
\<close>

definition removal_abandon ::
  "nat \<Rightarrow> blob_name set \<Rightarrow> index_id set \<Rightarrow> removal_local \<Rightarrow> 'view removal_shared \<Rightarrow>
    removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "removal_abandon key blobs containers local shared local' shared' =
    (\<exists>record response repository_store'.
       removal_records local key = Some record
       \<and> blobs \<subseteq> removal_blobs_left record
       \<and> containers \<subseteq> removal_containers_left record
       \<and> (response, repository_store') \<in>
           delete_blobs_ignoring_if_not_exists blobs (removal_store shared)
       \<and> response = Blob_Container.Delete_failed
       \<and> local' = local\<lparr>
                      removal_records := (removal_records local)
                        (key \<mapsto> record\<lparr>
                          removal_blobs_left      := removal_blobs_left record - blobs,
                          removal_containers_left := removal_containers_left record - containers
                        \<rparr>)
                    \<rparr>
       \<and> shared' = shared\<lparr>removal_store := repository_store'\<rparr>)"

text \<open>
  A tail ends when nothing is left (the listeners complete, @{text "onAfter"} of the finalize tail,
  @{text "BlobStoreRepository.java:2278"}). The record goes.
\<close>

definition removal_finish_record ::
  "nat \<Rightarrow> removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "removal_finish_record key local shared local' shared' =
    (\<exists>record.
       removal_records local key = Some record
       \<and> removal_blobs_left record = {}
       \<and> removal_containers_left record = {}
       \<and> local' = local\<lparr>removal_records := (removal_records local)(key := None)\<rparr>
       \<and> shared' = shared)"

text \<open>
  The labelled step: the two receive rules carry their event, the others are internal. The list of a
  finalize names blobs only.
\<close>

definition removal_step ::
  "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> removal_event option \<Rightarrow> removal_local \<Rightarrow>
    'view removal_shared \<Rightarrow> bool"
  where "removal_step local shared event local' shared' =
    ((\<exists>blobs. event = Some (Finalize_list_received (Cleanup_list blobs))
              \<and> removal_create_record blobs {} local shared local' shared')
     \<or> (\<exists>blobs containers.
          event = Some (Delete_list_received (Delete_cleanup_list blobs containers))
          \<and> removal_create_record blobs containers local shared local' shared')
     \<or> (event = None
        \<and> ((\<exists>key blob_name. removal_remove_blob key blob_name local shared local' shared')
           \<or> (\<exists>key container. removal_list_container key container local shared local' shared')
           \<or> (\<exists>key blobs containers. removal_abandon
                                         key
                                         blobs
                                         containers
                                         local
                                         shared
                                         local'
                                         shared')
           \<or> (\<exists>key. removal_finish_record key local shared local' shared'))))"

text \<open>
  Initially no tail is running and no list has been received. The shared state is arbitrary: the
  guarantee does not depend on what the container holds at the start.
\<close>

definition removal_initial :: "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "removal_initial local shared =
    (removal_records local = Map.empty \<and> removal_received local = {})"

subsection \<open>The rely\<close>

text \<open>
  The environment is every other component and every operation that has started since the lists were
  fixed. What the removal assumes of it is a relation on the shared state, indexed by the local
  state, in three named conjuncts. Each is as weak as DC-G2 allows: it constrains the environment
  only on the blobs that some record can still remove, only in the direction that matters (a blob
  that is not protected does not become so, a container that is not listed is not written into),
  and says nothing about the blobs that nothing can remove. Each cites its contract id and the
  component that discharges it. Nothing in the rely forbids the environment from creating blobs,
  removing blobs, or changing the view as long as the protected set keeps off the blobs the
  records can still remove. What the composition must prove for each conjunct is
  proved in @{text System_Removal_Obligations}.
\<close>

text \<open>
  A blob that a tail still has to remove, and that is not protected, does not become protected
  (DC-G2, DC-R6, DC-R4). The list is fixed when the operation commits and is disjoint from the
  protected set then. After that the names on it do not come back: a generated name (an index
  metadata blob, a shard generation blob, a data blob) is never chosen again (A3), a root
  @{text "index-<N>"} below the safe generation is never referenced again (generations only grow, and
  the data of a newer generation does not reference an older root), and a shard generation blob that
  the new data replaced is never referenced again. A name derived from a snapshot id
  (@{text "snap-<uuid>.dat"}, @{text "meta-<uuid>.dat"}) comes back only if the snapshot id is reused,
  which A3 excludes and JAVA-8 shows is not so across sessions (DC-R4, open). Discharged by: FN-G5
  and the delete's list properties (what is on the list), A3, RP-G5 and RP-G6 (what the data
  references), DC-R4. The protected set read at the next state is the one the composition
  instantiates.
\<close>

definition rely_removal_listed_blobs_unprotected ::
  "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "rely_removal_listed_blobs_unprotected local shared shared' =
    (\<forall>key record blob_name. removal_records local key = Some record
       \<longrightarrow> blob_name \<in> removal_blobs_left record
       \<longrightarrow> blob_name \<notin> protected_blobs shared
       \<longrightarrow> blob_name \<notin> protected_blobs shared')"

text \<open>
  The same for a blob inside an index container that a tail has not yet listed: a present blob of an
  index container to drop is not protected, and does not become so. The index id of a dropped
  container is one that the new data of the delete does not name, and no later snapshot reuses it (A3
  for index ids, D13), so nothing that is protected can be put into it. Discharged by: the delete's
  container list (@{const removed_containers}, DC-G6), A3 for index ids, SIP-G3 (no snapshot is in
  flight while the delete reads its listing).
\<close>

definition rely_removal_container_blobs_unprotected ::
  "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "rely_removal_container_blobs_unprotected local shared shared' =
    (\<forall>key record blob_name. removal_records local key = Some record
       \<longrightarrow> blob_name \<in> container_blobs (removal_store shared) (removal_containers_left record)
       \<longrightarrow> blob_name \<notin> protected_blobs shared
       \<longrightarrow> blob_name \<notin> protected_blobs shared')"

text \<open>
  A container that a tail has not yet listed is not written into: an absent blob of it stays absent
  (DC-R6). Index container names are not reused (A3 for index ids, D13) and no operation writes into
  the container of an index the data no longer names. Discharged by: A3 for index ids, SIP-G3, and
  that every writer of a blob names the index of the snapshot it belongs to (SH-G2 confinement for
  the shard snapshotter, the finalizer's index metadata blobs).
\<close>

definition rely_removal_containers_unwritten ::
  "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "rely_removal_containers_unwritten local shared shared' =
    (\<forall>key record blob_name. removal_records local key = Some record
       \<longrightarrow> blob_name \<in> blobs_in_containers (removal_containers_left record)
       \<longrightarrow> removal_store shared blob_name = None
       \<longrightarrow> removal_store shared' blob_name = None)"

definition removal_rely ::
  "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "removal_rely local shared shared' =
    (rely_removal_listed_blobs_unprotected local shared shared'
     \<and> rely_removal_container_blobs_unprotected local shared shared'
     \<and> rely_removal_containers_unwritten local shared shared')"

sublocale removal: labelled_rely_guarantee removal_initial removal_step removal_rely .

subsection \<open>The guarantee\<close>

text \<open>
  Local. What a record has left is inside what it was given: the blobs it still has to remove are
  on its list or in one of its containers, and the containers it still has to list are among its
  containers. The list itself never changes (no rule writes it), so the record never grows beyond it:
  this is DC-G1's local half and the statement that the list is fixed, not recomputed.
\<close>

definition removal_record_within_list :: "removal_record \<Rightarrow> bool"
  where "removal_record_within_list record =
    (removal_blobs_left record
       \<subseteq> removal_list_blobs record \<union> blobs_in_containers (removal_list_containers record)
     \<and> removal_containers_left record \<subseteq> removal_list_containers record)"

definition removal_records_within_lists :: "removal_local \<Rightarrow> bool"
  where "removal_records_within_lists local =
    (\<forall>key record. removal_records local key = Some record \<longrightarrow> removal_record_within_list record)"

text \<open>
  Local. A record's list is one that was received (DC-G3): a record exists only after the emission of
  its list, so a removal never precedes the report of the operation that fixed the list.
\<close>

definition removal_records_received :: "removal_local \<Rightarrow> bool"
  where "removal_records_received local =
    (\<forall>key record. removal_records local key = Some record
       \<longrightarrow> (removal_list_blobs record, removal_list_containers record) \<in> removal_received local)"

text \<open>
  Mixed (local and shared). Nothing a record can still remove is protected: the blobs left, and the
  blobs that are present in a container it has not yet listed. This is DC-G2 as a state clause; the
  rely preserves it and the rules keep it.
\<close>

definition removal_unprotected :: "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "removal_unprotected local shared =
    (\<forall>key record. removal_records local key = Some record
       \<longrightarrow> removal_blobs_left record \<inter> protected_blobs shared = {}
         \<and> container_blobs (removal_store shared) (removal_containers_left record)
             \<inter> protected_blobs shared = {})"

definition removal_guarantee :: "removal_local \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "removal_guarantee local shared =
    (removal_records_within_lists local
     \<and> removal_records_received local
     \<and> removal_unprotected local shared)"

end

end
