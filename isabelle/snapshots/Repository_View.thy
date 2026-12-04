theory Repository_View
  imports Cluster_State Repository_Data
begin

section \<open>The repository object's local view of the repository data\<close>

text \<open>
  Every node has a @{text BlobStoreRepository} object per registered repository. It keeps its own
  record of the register (@{text "BlobStoreRepository.metadata"}), the generation it believes is
  current (@{text latestKnownRepoGen}), a cache of the data of one generation
  (@{text latestKnownRepositoryData}) and two mode flags (@{text uncleanStart},
  @{text bestEffortConsistency}). Operations ask this object for the data
  (@{text "BlobStoreRepository.getRepositoryData"}) and never read the register for it. The view is
  local state: it changes only by the steps below, and it is never ahead of the store (every
  generation it reads is the generation of a root blob that was present).

  The register's generation @{text UNKNOWN_REPO_GEN} (the Java's `no generation tracked yet') never
  occurs in the model (the register starts at @{const empty_repo_gen}); the object's own
  @{text latestKnownRepoGen} starts at it, and a restart resets to it.
\<close>

definition unknown_repo_gen :: generation
  where "unknown_repo_gen = -2"

record repository_view =
  view_metadata :: repository_metadata
  view_known_generation :: generation
  view_cache :: "(generation \<times> repository_data) option"
  view_unclean :: bool
  view_read_only :: bool

text \<open>
  @{text bestEffortConsistency} (@{text "BlobStoreRepository.java:520, 811"}): the object cannot rely
  on its tracked generation alone and lists the root as well. The model derives it from the other
  fields; the Java assigns it after the metadata in @{text updateState}, a gap that no reader
  depends on in the model.
\<close>

definition view_best_effort :: "repository_view \<Rightarrow> bool"
  where "view_best_effort view =
    (view_unclean view
     \<or> view_read_only view
     \<or> generation (view_metadata view) = unknown_repo_gen)"

subsection \<open>Creating the object: a node start or a registration\<close>

text \<open>
  @{text "RepositoriesService.createRepository"} then @{text "BlobStoreRepository.doStart"}
  (@{text "BlobStoreRepository.java:605-607"}): the generation is unknown, the cache is empty and
  @{text uncleanStart} is decided once from the metadata the object is created with.
\<close>

definition view_start :: "repository_metadata \<Rightarrow> bool \<Rightarrow> repository_view"
  where "view_start metadata read_only =
    \<lparr>
      view_metadata         = metadata,
      view_known_generation = unknown_repo_gen,
      view_cache            = None,
      view_unclean          = (empty_repo_gen < pending_generation metadata
                               \<and> generation metadata \<noteq> pending_generation metadata),
      view_read_only        = read_only
    \<rparr>"

subsection \<open>What a read returns\<close>

text \<open>
  @{text "BlobStoreRepository.getRepositoryData"} (2557-2600) and @{text doGetRepositoryData}
  (2740-2837), for the generation and data it returns.

  \<^item> Normal mode: the cache if it holds the tracked generation, otherwise the data of the tracked
    generation (@{text "genToLoad = latestKnownRepoGen.get()"}, 2770), read from its root blob.
  \<^item> Best-effort mode: the root is listed and the highest generation of the listing and the tracked
    generation is loaded (2748-2760). The listing may miss blobs (any present root, or none: the
    empty generation); the cache is not used (2579).

  A read of a root blob that is absent fails and returns nothing. In normal mode the cache hit
  returns the data that was cached, not the current content of the blob.
\<close>

definition view_reads ::
  "repository_blob_store \<Rightarrow> repository_view \<Rightarrow> generation \<Rightarrow> repository_data \<Rightarrow> bool"
  where "view_reads repository_store view load_generation loaded =
    (load_generation \<noteq> unknown_repo_gen
     \<and> (if view_best_effort view
        then repository_data_at repository_store load_generation = Some loaded
             \<and> (\<exists>listed. (listed = empty_repo_gen
                          \<or> repository_store (Index_generation_blob listed) \<noteq> None)
                         \<and> load_generation = max (view_known_generation view) listed)
        else load_generation = view_known_generation view
             \<and> (view_cache view = Some (load_generation, loaded)
                \<or> repository_data_at repository_store load_generation = Some loaded)))"

text \<open>
  The cache the view holds after a load (@{text "BlobStoreRepository.cacheRepositoryData"}, 2845-2870):
  the load replaces an older cached generation and never a newer one.
\<close>

definition view_cache_after ::
  "(generation \<times> repository_data) option \<Rightarrow> generation \<Rightarrow> repository_data
   \<Rightarrow> (generation \<times> repository_data) option"
  where "view_cache_after cache load_generation loaded =
    (case cache of
       None \<Rightarrow> Some (load_generation, loaded)
     | Some (cached_generation, cached) \<Rightarrow>
         if cached_generation < load_generation then Some (load_generation, loaded)
         else Some (cached_generation, cached))"

subsection \<open>The steps of the view\<close>

text \<open>
  @{text "BlobStoreRepository.updateState"}, first half (802-811): the object records the register
  it was given and clears @{text uncleanStart} once the register no longer has a write in flight
  (it is never set again). The tracked generation has not moved yet.
\<close>

definition view_apply_metadata ::
  "repository_metadata \<Rightarrow> repository_view \<Rightarrow> repository_view \<Rightarrow> bool"
  where "view_apply_metadata register view view' =
    (view' = view\<lparr>
      view_metadata := register,
      view_unclean  := (view_unclean view
                        \<and> generation register \<noteq> pending_generation register)
    \<rparr>)"

text \<open>
  @{text updateState}, second half (812-835): a read-only repository returns without tracking. In
  best-effort mode the tracked generation is raised to the highest generation any operation of the
  cluster state names (@{text bestGeneration}: an entry's repository state id, which may be a
  generation not written yet) and the register's generation, never lowered; otherwise it is the
  register's generation of the metadata just recorded. The named generation is not constrained: it
  is only a hint, and a load that finds no blob fails.
\<close>

definition view_apply_generation :: "repository_view \<Rightarrow> repository_view \<Rightarrow> bool"
  where "view_apply_generation view view' =
    (if view_read_only view then view' = view
     else if view_best_effort view
     then \<exists>named. view' = view\<lparr>view_known_generation :=
                                  max (view_known_generation view)
                                      (max named (generation (view_metadata view)))\<rparr>
     else view' = view\<lparr>view_known_generation := generation (view_metadata view)\<rparr>)"

text \<open>
  A load records its result in the cache (@{text doGetRepositoryData} 2778-2783), and raises the
  tracked generation to the generation loaded in best-effort mode. The master's own commit of a
  root generation leaves the data it wrote in the cache (@{text "BlobStoreRepository.java:3269"}):
  that data is the root blob of the generation, so it is the same step.
\<close>

definition view_load :: "repository_blob_store \<Rightarrow> repository_view \<Rightarrow> repository_view \<Rightarrow> bool"
  where "view_load repository_store view view' =
    (\<exists>load_generation loaded.
       view_reads repository_store view load_generation loaded
       \<and> view' = view\<lparr>
         view_known_generation := load_generation,
         view_cache            := view_cache_after (view_cache view) load_generation loaded
       \<rparr>)"

text \<open>
  A load in best-effort mode that cannot read the root blob it wanted resets the tracked
  generation to the empty generation (@{text "BlobStoreRepository.java:2968-2975"}), so that a
  repository whose contents were removed starts over.
\<close>

definition view_reset_after_failed_load ::
  "repository_blob_store \<Rightarrow> repository_view \<Rightarrow> repository_view \<Rightarrow> bool"
  where "view_reset_after_failed_load repository_store view view' =
    (view_best_effort view
     \<and> (\<exists>missing. view_known_generation view \<le> missing
                  \<and> missing \<noteq> empty_repo_gen
                  \<and> repository_store (Index_generation_blob missing) = None)
     \<and> view' = view\<lparr>view_known_generation := empty_repo_gen\<rparr>)"

text \<open>
  A restart of the node or a new registration of the repository creates a new object
  (@{const view_start}). The view is not a participant of the system's restart: any node may lose
  its object at any time.
\<close>

definition view_restart ::
  "repository_metadata \<Rightarrow> repository_view \<Rightarrow> repository_view \<Rightarrow> bool"
  where "view_restart register view view' =
    (view' = view_start register (view_read_only view))"

definition view_step ::
  "repository_metadata \<Rightarrow> repository_blob_store \<Rightarrow> repository_view \<Rightarrow> repository_view \<Rightarrow> bool"
  where "view_step register repository_store view view' =
    (view_apply_metadata register view view'
     \<or> view_apply_generation view view'
     \<or> view_load repository_store view view'
     \<or> view_reset_after_failed_load repository_store view view'
     \<or> view_restart register view view')"

end
