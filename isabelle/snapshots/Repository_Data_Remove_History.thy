theory Repository_Data_Remove_History
  imports Repository_Data_Remove
begin

section \<open>The soundness of shard histories under a delete\<close>

text \<open>
  What a delete assumes of the shard generation blobs of the data it reads, and what it keeps of
  them: the history of a shard is sound for the data, a rewritten shard has the entries of the
  snapshots that stay, the new data keeps a sound history and present references, and the blobs of
  the removal list for a rewritten shard are not named by the new data.
\<close>

subsection \<open>What the delete assumes of the data it reads, and what it keeps\<close>

text \<open>
  The history of a shard is sound for the data when, for every snapshot the data records for a
  shard, the shard's generation blob has an entry under the snapshot's name that lists at least
  the files of the snapshot's shard-level @{text "snap-"} blob, and both blobs are present with
  their content. It is a lower bound, an inclusion: the entries may list more
  (the sound shard generation clause, SH-G6 and FN-G1 at the system level). The delete needs it to
  tell which data blobs the snapshots that stay use, since it keeps those that the new shard
  generation blob lists.
\<close>

definition history_sound :: "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> bool"
  where "history_sound repository_store repository_data =
    (\<forall>snapshot \<in> snapshots repository_data. \<forall>index shard.
       (index, shard) \<in> snapshot_shards repository_data snapshot
       \<longrightarrow> (\<exists>uuid entries files.
              shard_generations repository_data index shard = Some (Shard_generation uuid)
              \<and> repository_store (Shard_generation_blob index shard uuid)
                  = Some (Shard_generation_content entries)
              \<and> repository_store (Shard_snapshot_blob index shard snapshot)
                  = Some (Shard_snapshot_content files)
              \<and> entry_includes entries (snapshot_name_of snapshot) files))"

text \<open>
  The entries of the shard generation blob that the data records for a shard
  (@{text "buildBlobStoreIndexShardSnapshots"}, @{text "BlobStoreRepository.java:4250-4270"}): the
  content of the blob, or none for a shard whose generation is @{const New_shard_generation}.
\<close>

definition old_shard_entries ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_snapshot_files \<Rightarrow> bool"
  where "old_shard_entries repository_store repository_data index shard entries =
    ((shard_generations repository_data index shard = Some New_shard_generation
      \<and> entries_empty entries)
     \<or> (\<exists>uuid. shard_generations repository_data index shard = Some (Shard_generation uuid)
               \<and> repository_store (Shard_generation_blob index shard uuid)
                   = Some (Shard_generation_content entries)))"

text \<open>
  What the delete did to one shard: the entries it kept, and either the new shard generation blob it
  wrote, which holds exactly those entries and lists at least one snapshot, or the deleted status,
  when none is left.
\<close>

definition rewrite_matches ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> snapshot_id set \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_update
    \<Rightarrow> shard_snapshot_files \<Rightarrow> bool"
  where "rewrite_matches repository_store old removed index shard update retained =
    (\<exists>entries. old_shard_entries repository_store old index shard entries
               \<and> retained = retain_entries (surviving_names old removed index) entries
               \<and> (case update of
                    Updated_shard_generation uuid \<Rightarrow>
                      \<not> entries_empty retained
                    \<and> repository_store (Shard_generation_blob index shard uuid)
                        = Some (Shard_generation_content retained)
                  | Deleted_shard_generation \<Rightarrow> entries_empty retained))"

text \<open>
  A snapshot that stays and has a shard keeps its entry. Its shard-level @{text "snap-"} blob is
  present, the files it lists are among those the retained entries list, and so the retained
  entries are not empty.
\<close>

lemma survivor_keeps_entry:
  assumes sound: "history_sound repository_store old"
    and member: "snapshot \<in> index_snapshots old index - removed"
    and covers: "(index, shard) \<in> snapshot_shards old snapshot"
    and entries: "old_shard_entries repository_store old index shard entries"
  shows "\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                  = Some (Shard_snapshot_content files)
                 \<and> files \<subseteq> listed_files (retain_entries (surviving_names old removed index) entries)
                 \<and> \<not> entries_empty (retain_entries (surviving_names old removed index) entries)"
proof -
  from member have snapshot_member: "snapshot \<in> snapshots old"
    and not_removed: "snapshot \<notin> removed" by (auto simp: index_snapshots_def)
  from sound snapshot_member covers obtain uuid entries' files where
    generation: "shard_generations old index shard = Some (Shard_generation uuid)"
    and blob: "repository_store (Shard_generation_blob index shard uuid)
                 = Some (Shard_generation_content entries')"
    and snapshot_blob: "repository_store (Shard_snapshot_blob index shard snapshot)
                          = Some (Shard_snapshot_content files)"
    and listed_in_entry: "entry_includes entries' (snapshot_name_of snapshot) files"
    unfolding history_sound_def by blast
  from entries generation blob have same: "entries = entries'"
    by (auto simp: old_shard_entries_def)
  from listed_in_entry same obtain listed where entry: "entries (snapshot_name_of snapshot) = Some listed"
    and subset: "files \<subseteq> listed" by (auto simp: entry_includes_def)
  have kept: "snapshot_name_of snapshot \<in> surviving_names old removed index"
    using member by (auto simp: surviving_names_def)
  have retained_entry: "retain_entries
                            (surviving_names old removed index)
                            entries
                            (snapshot_name_of snapshot)
                        =
                         Some listed"
    using kept entry by (simp add: retain_entries_def)
  have "files \<subseteq> listed_files (retain_entries (surviving_names old removed index) entries)"
    using subset retained_entry by (auto simp: listed_files_def)
  moreover have "\<not> entries_empty (retain_entries (surviving_names old removed index) entries)"
    using retained_entry by (auto simp: entries_empty_def)
  ultimately show ?thesis using snapshot_blob by blast
qed

text \<open>
  The history of the new data is sound, if the old is and each shard the delete updated has the
  new blob it says. A shard that was not updated keeps its generation blob and its snapshots. An
  updated shard has the new blob, which holds the entries of the snapshots that stay, each unchanged.
\<close>

lemma history_sound_remove_snapshots:
  assumes sound: "history_sound repository_store old"
    and match: "\<And>index shard update. updates (index, shard) = Some update
                  \<Longrightarrow> \<exists>retained. rewrite_matches
                                   repository_store
                                   old
                                   removed
                                   index
                                   shard
                                   update
                                   retained"
  shows "history_sound repository_store (remove_snapshots removed updates old)"
  unfolding history_sound_def
proof (intro ballI allI impI)
  fix snapshot index shard
  assume member: "snapshot \<in> snapshots (remove_snapshots removed updates old)"
    and covers: "(index, shard) \<in> snapshot_shards (remove_snapshots removed updates old) snapshot"
  from member have in_old: "snapshot \<in> snapshots old" and not_removed: "snapshot \<notin> removed" by simp_all
  from covers not_removed have covers_old: "(index, shard) \<in> snapshot_shards old snapshot"
    by (simp add: remove_snapshots_def)
  have survivor: "snapshot \<in> index_snapshots old index - removed"
    using in_old not_removed covers_old by (auto simp: index_snapshots_def)
  from sound in_old covers_old obtain uuid entries files where
    generation: "shard_generations old index shard = Some (Shard_generation uuid)"
    and blob: "repository_store (Shard_generation_blob index shard uuid)
                 = Some (Shard_generation_content entries)"
    and snapshot_blob: "repository_store (Shard_snapshot_blob index shard snapshot)
                          = Some (Shard_snapshot_content files)"
    and listed_in_entry: "entry_includes entries (snapshot_name_of snapshot) files"
    unfolding history_sound_def by blast
  have entries_ok: "old_shard_entries repository_store old index shard entries"
    using generation blob by (auto simp: old_shard_entries_def)
  show "\<exists>uuid entries files.
          shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)
          \<and> repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content entries)
          \<and> repository_store (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)
          \<and> entry_includes entries (snapshot_name_of snapshot) files"
  proof (cases "updates (index, shard)")
    case None
    with generation survivor show ?thesis
      using blob snapshot_blob listed_in_entry by (auto simp: remove_snapshots_def)
  next
    case (Some update)
    from match[OF Some] obtain retained where
      matches: "rewrite_matches repository_store old removed index shard update retained" by blast
    then obtain entries'' where old_entries: "old_shard_entries
                                                  repository_store
                                                  old
                                                  index
                                                  shard
                                                  entries''"
      and retained: "retained = retain_entries (surviving_names old removed index) entries''"
      and result: "case update of
            Updated_shard_generation uuid \<Rightarrow>
              \<not> entries_empty retained
            \<and> repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
      by (auto simp: rewrite_matches_def)
    from old_entries generation blob have same: "entries'' = entries"
      by (auto simp: old_shard_entries_def)
    from survivor_keeps_entry[OF sound survivor covers_old entries_ok]
    have nonempty: "\<not> entries_empty (retain_entries (surviving_names old removed index) entries)" by blast
    from listed_in_entry obtain listed where entry: "entries (snapshot_name_of snapshot) = Some listed"
      and subset: "files \<subseteq> listed" by (auto simp: entry_includes_def)
    have kept: "snapshot_name_of snapshot \<in> surviving_names old removed index"
      using survivor by (auto simp: surviving_names_def)
    show ?thesis
    proof (cases update)
      case (Updated_shard_generation new_uuid)
      with result retained same have
        new_blob: "repository_store (Shard_generation_blob index shard new_uuid)
                     = Some (Shard_generation_content (retain_entries (surviving_names
                                                                           old
                                                                           removed
                                                                           index) entries))"
        by simp
      have "entry_includes
                (retain_entries (surviving_names old removed index) entries)
                (snapshot_name_of snapshot)
                files"
        using kept entry subset by (auto simp: entry_includes_def retain_entries_def)
      with Some Updated_shard_generation new_blob snapshot_blob survivor
      show ?thesis
        by (auto simp: remove_snapshots_def)
    next
      case Deleted_shard_generation
      with result retained same nonempty show ?thesis by simp
    qed
  qed
qed

text \<open>
  The references of the new data are present, if the old data's are, and each shard the delete
  updated has the new blob it says, with the files it lists present. The files of the new blob are
  among those of the old one, which the old data reaches.
\<close>

lemma references_present_remove_snapshots:
  assumes present: "references_present repository_store old"
    and match: "\<And>index shard uuid. updates (index, shard) = Some (Updated_shard_generation uuid)
                  \<Longrightarrow> \<exists>retained. rewrite_matches
                                   repository_store
                                   old
                                   removed
                                   index
                                   shard
                                   (Updated_shard_generation uuid)
                                   retained"
  shows "references_present repository_store (remove_snapshots removed updates old)"
proof -
  have old_present: "reachable_blobs repository_store old \<subseteq> present_blobs repository_store"
    using present by (simp add: references_present_def)
  have written: "written_shard_generation_blobs updates \<subseteq> present_blobs repository_store"
  proof
    fix blob_name
    assume "blob_name \<in> written_shard_generation_blobs updates"
    then obtain index shard uuid where name: "blob_name = Shard_generation_blob index shard uuid"
      and update: "updates (index, shard) = Some (Updated_shard_generation uuid)"
      by (auto simp: written_shard_generation_blobs_def)
    from match[OF update] obtain retained where
      "rewrite_matches
           repository_store
           old
           removed
           index
           shard
           (Updated_shard_generation uuid)
           retained" by blast
    then show "blob_name \<in> present_blobs repository_store"
      using name by (auto simp: rewrite_matches_def present_blobs_def)
  qed
  have referenced: "referenced_blobs (remove_snapshots removed updates old) \<subseteq> present_blobs repository_store"
    using referenced_blobs_remove_snapshots[of removed updates old] old_present written
      referenced_blobs_reachable[of old repository_store] by blast
  have children: "\<And>root child. root \<in> referenced_blobs (remove_snapshots removed updates old)
        \<Longrightarrow> child \<in> blob_children repository_store root \<Longrightarrow> child \<in> present_blobs repository_store"
  proof -
    fix root child
    assume root: "root \<in> referenced_blobs (remove_snapshots removed updates old)"
      and child: "child \<in> blob_children repository_store root"
    from referenced_blobs_remove_snapshots root consider
        (old_root) "root \<in> referenced_blobs old"
      | (new_root) "root \<in> written_shard_generation_blobs updates" by blast
    then show "child \<in> present_blobs repository_store"
    proof cases
      case old_root
      with child old_present show ?thesis
        by (auto simp: reachable_blobs_def blob_closure_def)
    next
      case new_root
      then obtain index shard uuid where name: "root = Shard_generation_blob index shard uuid"
        and update: "updates (index, shard) = Some (Updated_shard_generation uuid)"
        by (auto simp: written_shard_generation_blobs_def)
      from match[OF update] obtain retained entries where
        old_entries: "old_shard_entries repository_store old index shard entries"
        and retained: "retained = retain_entries (surviving_names old removed index) entries"
        and nonempty: "\<not> entries_empty retained"
        and blob: "repository_store (Shard_generation_blob index shard uuid)
                     = Some (Shard_generation_content retained)"
        by (auto simp: rewrite_matches_def)
      from child name blob obtain uuid' where
        child_name: "child = Data_blob index shard uuid'" and listed_file: "Stored_file uuid' \<in> listed_files retained"
        by (auto simp: blob_children_def stored_data_blobs_def)
      have not_new: "\<not> (shard_generations old index shard = Some New_shard_generation
                        \<and> entries_empty entries)"
      proof
        assume "shard_generations old index shard = Some New_shard_generation
                \<and> entries_empty entries"
        then have "entries_empty retained" by (simp add: retained entries_empty_def retain_entries_def)
        with nonempty show False by blast
      qed
      from old_entries not_new obtain old_uuid where
        generation: "shard_generations old index shard = Some (Shard_generation old_uuid)"
        and old_blob: "repository_store (Shard_generation_blob index shard old_uuid)
                         = Some (Shard_generation_content entries)"
        by (auto simp: old_shard_entries_def)
      have root_old: "Shard_generation_blob index shard old_uuid \<in> referenced_blobs old"
        using generation by (auto simp: referenced_blobs_def shard_generation_blobs_def)
      from listed_file retained listed_files_retain_entries
      have "Stored_file uuid' \<in> listed_files entries" by blast
      with old_blob child_name have "child \<in> blob_children repository_store (Shard_generation_blob
                                                                                 index
                                                                                 shard
                                                                                 old_uuid)"
        by (auto simp: blob_children_def stored_data_blobs_def)
      with root_old old_present show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
    qed
  qed
  show ?thesis
    unfolding references_present_def reachable_blobs_def blob_closure_def
    using referenced children by blast
qed

text \<open>
  A shard that a delete rewrote has no removed blob that the new data reaches. The blobs of the
  removal list for the shard, from the listing of the shard container taken before the rewrite, are
  not named by the new data: not by a snapshot that stays, nor by the new shard generation blob, nor
  below either. The proof needs the soundness of the history for the snapshots that stay, which
  tells that the files they use are among those the retained entries list.
\<close>

lemma shard_removal_blobs_unreferenced:
  assumes sound: "history_sound repository_store old"
    and names: "\<forall>blob_name \<in> names. blob_shard blob_name = Some (index, shard)"
    and update: "updates (index, shard) = Some update"
    and match: "rewrite_matches repository_store old removed index shard update retained"
    and fresh: "\<forall>uuid. update = Updated_shard_generation uuid
                  \<longrightarrow> Shard_generation_blob index shard uuid \<notin> names"
  shows "shard_removal_blobs (index_snapshots old index - removed) retained names
           \<inter> reachable_blobs repository_store (remove_snapshots removed updates old) = {}"
proof (rule equals0I)
  fix blob_name
  assume member: "blob_name \<in> shard_removal_blobs
                                  (index_snapshots old index - removed)
                                  retained
                                  names
                    \<inter> reachable_blobs repository_store (remove_snapshots removed updates old)"
  then have removal: "blob_name \<in> shard_removal_blobs
                                      (index_snapshots old index - removed)
                                      retained
                                      names"
    and reach: "blob_name \<in> reachable_blobs repository_store (remove_snapshots removed updates old)"
    by blast+
  from removal have in_names: "blob_name \<in> names"
    by (auto simp: shard_removal_blobs_def split: if_splits)
  with names have shard_of: "blob_shard blob_name = Some (index, shard)" by blast
  from match obtain entries where old_entries: "old_shard_entries
                                                    repository_store
                                                    old
                                                    index
                                                    shard
                                                    entries"
    and retained: "retained = retain_entries (surviving_names old removed index) entries"
    and result: "case update of
            Updated_shard_generation uuid \<Rightarrow>
              \<not> entries_empty retained
            \<and> repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
    by (auto simp: rewrite_matches_def)
  have covered: "\<And>snapshot. snapshot \<in> snapshots old - removed
      \<Longrightarrow> (index, shard) \<in> snapshot_shards old snapshot
      \<Longrightarrow> snapshot \<in> index_snapshots old index - removed
        \<and> (\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                     = Some (Shard_snapshot_content files)
                   \<and> files \<subseteq> listed_files retained)
        \<and> \<not> entries_empty retained"
  proof -
    fix snapshot
    assume member: "snapshot \<in> snapshots old - removed"
      and covers: "(index, shard) \<in> snapshot_shards old snapshot"
    then have survivor: "snapshot \<in> index_snapshots old index - removed"
      by (auto simp: index_snapshots_def)
    from survivor_keeps_entry[OF sound survivor covers old_entries] retained
    show "snapshot \<in> index_snapshots old index - removed
          \<and> (\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot)
                       = Some (Shard_snapshot_content files)
                     \<and> files \<subseteq> listed_files retained)
          \<and> \<not> entries_empty retained"
      using survivor by blast
  qed
  from reachable_blobs_cases[OF reach] show False
  proof
    assume "blob_name \<in> referenced_blobs (remove_snapshots removed updates old)"
    then show False
    proof (cases rule: referenced_blobs_remove_snapshots_cases)
      case (snapshot other)
      from snapshot(2) shard_of obtain other_shard where
        name: "blob_name = Shard_snapshot_blob index other_shard other"
        and covers: "(index, other_shard) \<in> snapshot_shards old other"
        by (cases blob_name) (auto simp: snapshot_references_def)
      with shard_of have "other_shard = shard" by simp
      with covers have "(index, shard) \<in> snapshot_shards old other" by simp
      from covered[OF snapshot(1) this] have survivor: "other \<in> index_snapshots old index - removed"
        and nonempty: "\<not> entries_empty retained" by blast+
      from removal nonempty name survivor show False
        by (auto simp: shard_removal_blobs_def)
    next
      case (generation index' shard' uuid)
      with shard_of have "index' = index" "shard' = shard" by simp_all
      with generation have new_gen:
        "shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)"
        by simp
      from update new_gen show False
      proof (cases update)
        case (Updated_shard_generation new_uuid)
        with new_gen update have "uuid = new_uuid" by (simp add: remove_snapshots_def split: if_splits)
        with fresh Updated_shard_generation in_names generation(1) \<open>index' = index\<close> \<open>shard' = shard\<close>
        show False
          by blast
      next
        case Deleted_shard_generation
        with update new_gen show False by (simp add: remove_snapshots_def split: if_splits)
      qed
    qed
  next
    assume "\<exists>root \<in> referenced_blobs (remove_snapshots removed updates old).
              blob_name \<in> blob_children repository_store root"
    then obtain root where root: "root \<in> referenced_blobs (remove_snapshots removed updates old)"
      and child: "blob_name \<in> blob_children repository_store root" by blast
    from blob_children_data_blob[OF child] obtain index' shard' uuid where
      name: "blob_name = Data_blob index' shard' uuid" by blast
    with shard_of have "index' = index" "shard' = shard" by simp_all
    with name have name: "blob_name = Data_blob index shard uuid" by simp
    from data_blob_child_of_shard_blob[OF child[unfolded name]]
    show False
    proof
      assume "\<exists>generation_uuid entries'. root = Shard_generation_blob index shard generation_uuid
                                         \<and> repository_store root = Some (Shard_generation_content entries')
                                         \<and> Stored_file uuid \<in> listed_files entries'"
      then obtain generation_uuid entries' where root_name: "root = Shard_generation_blob
                                                                        index
                                                                        shard
                                                                        generation_uuid"
        and content: "repository_store root = Some (Shard_generation_content entries')"
        and listed_file: "Stored_file uuid \<in> listed_files entries'" by blast
      from root root_name show False
      proof (cases rule: referenced_blobs_remove_snapshots_cases)
        case (snapshot other)
        with root_name show ?thesis by (auto simp: snapshot_references_def)
      next
        case (generation index' shard' uuid')
        with root_name have "uuid' = generation_uuid" "index' = index" "shard' = shard" by simp_all
        with generation update show ?thesis
        proof (cases update)
          case (Updated_shard_generation new_uuid)
          with generation update \<open>uuid' = generation_uuid\<close> \<open>index' = index\<close> \<open>shard' = shard\<close>
          have "generation_uuid = new_uuid" by (simp add: remove_snapshots_def split: if_splits)
          with result Updated_shard_generation content root_name
          have
            "entries' = retained" "\<not> entries_empty retained" by auto
          with listed_file removal name show ?thesis
            by (auto simp: shard_removal_blobs_def)
        next
          case Deleted_shard_generation
          with generation update \<open>index' = index\<close> \<open>shard' = shard\<close>
          show ?thesis
            by (simp add: remove_snapshots_def split: if_splits)
        qed
      qed
    next
      assume "\<exists>snapshot files. root = Shard_snapshot_blob index shard snapshot
                               \<and> repository_store root = Some (Shard_snapshot_content files)
                               \<and> Stored_file uuid \<in> files"
      then obtain snapshot files where root_name: "root = Shard_snapshot_blob index shard snapshot"
        and content: "repository_store root = Some (Shard_snapshot_content files)"
        and listed_file: "Stored_file uuid \<in> files" by blast
      from root root_name show False
      proof (cases rule: referenced_blobs_remove_snapshots_cases)
        case (snapshot other)
        with root_name have other: "other = snapshot" "(index, shard) \<in> snapshot_shards old other"
          by (auto simp: snapshot_references_def)
        from covered[OF snapshot(1) other(2)] obtain files' where
          blob: "repository_store (Shard_snapshot_blob index shard other) = Some (Shard_snapshot_content files')"
          and subset: "files' \<subseteq> listed_files retained" and nonempty: "\<not> entries_empty retained"
          by blast
        from blob content root_name other(1) have "files = files'" by simp
        with listed_file subset have "Stored_file uuid \<in> listed_files retained" by blast
        with removal nonempty name show ?thesis by (auto simp: shard_removal_blobs_def)
      next
        case (generation index' shard' uuid')
        with root_name show ?thesis by simp
      qed
    qed
  qed
qed

end
