theory System_Shard_Chain
  imports "System_Flight_Removals"
begin

section \<open>The history of the shard generations along the master's chain of listing (SH-G6 at the system layer)\<close>

text \<open>
  A reported shard snapshot of an entry: the shard_gen blob it reported has an entry for the
  snapshot that includes the files of the shard-level @{text "snap-"} blob. The shard names a
  generation by a UUID (the shard snapshotter reports no other).
\<close>

definition success_files ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> snapshot_entry \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "success_files store key entry shard_gen =
    ((\<exists>uuid. shard_gen = Shard_generation uuid)
     \<and> (\<forall>files listing.
          store (Shard_snapshot_blob (fst key) (snd key) (snapshot entry)) = Some (Shard_snapshot_content files)
          \<longrightarrow> generation_entries store key shard_gen = Some listing
          \<longrightarrow> entry_includes listing (snapshot_name_of (snapshot entry)) files))"

text \<open>
  The chain of one shard along the listing, in order, from the shard_gen that the master's copy
  of the repository data holds: each reported shard snapshot extends the previous shard_gen, and
  covers its own files. The running shard_gen is the last success so far.
\<close>

primrec shard_chain_ok ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_generation \<Rightarrow> snapshot_entry list \<Rightarrow> bool"
  where "shard_chain_ok store key current [] = True"
  | "shard_chain_ok store key current (entry # rest) =
      (case shards entry key of
         Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow>
           success_files store key entry shard_gen
         \<and> generation_extends store key current shard_gen
         \<and> shard_chain_ok store key shard_gen rest
       | _ \<Rightarrow> shard_chain_ok store key current rest)"

primrec shard_chain_end :: "index_id \<times> shard_id \<Rightarrow> shard_generation \<Rightarrow> snapshot_entry list \<Rightarrow> shard_generation"
  where "shard_chain_end key current [] = current"
  | "shard_chain_end key current (entry # rest) =
      shard_chain_end
          key
          (case shards entry key of
             Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
           | _ \<Rightarrow> current)
          rest"

lemma shard_chain_end_latest:
  "shard_chain_end key current entry_list = latest_generation current (chain key entry_list)"
  by (induction entry_list arbitrary: current) (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shard_chain_ok_append:
  "shard_chain_ok store key current (before @ after)
   = (shard_chain_ok store key current before
      \<and> shard_chain_ok store key (shard_chain_end key current before) after)"
  by (induction before arbitrary: current) (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shard_chain_ok_missing:
  assumes queued: "shards entry key0 = Some Shard_Snapshot_Status.Shard_queued"
  shows "shard_chain_ok
             store
             key
             current
             (before @ entry\<lparr>shards := (shards entry)(key0 \<mapsto> Shard_missing)\<rparr> # after)
         =
          shard_chain_ok store key current (before @ entry # after)"
  by (cases "key = key0") (simp_all add: shard_chain_ok_append queued success_files_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma success_files_abort [simp]:
  "success_files store key (abort_entry entry) shard_gen = success_files store key entry shard_gen"
  by (simp add: success_files_def)

lemma shard_chain_ok_abort_entry:
  "shard_chain_ok store key current (abort_entry entry # rest)
   = shard_chain_ok store key current (entry # rest)"
proof (cases "shards entry key")
  case None
  then have "shards (abort_entry entry) key = None" by (simp add: abort_entry_def)
  with None show ?thesis by simp
next
  case (Some status)
  then have "shards (abort_entry entry) key = Some (abort_status status)
             \<or> shards (abort_entry entry) key = Some status" by (auto simp: abort_entry_def)
  then show ?thesis
  proof (elim disjE)
    assume eq: "shards (abort_entry entry) key = Some (abort_status status)"
    show ?thesis using Some by (cases status) (simp_all add: abort_status_def eq)
  next
    assume eq: "shards (abort_entry entry) key = Some status"
    show ?thesis using Some by (cases status) (simp_all add: eq)
  qed
qed

lemma shard_chain_ok_abort:
  "shard_chain_ok store key current (abort_entries targets entry_list)
   = shard_chain_ok store key current entry_list"
proof (induction entry_list arbitrary: current)
  case Nil
  then show ?case by (simp add: abort_entries_def)
next
  case (Cons head rest)
  have unfold: "abort_entries targets (head # rest) =
        (if snapshot head \<in> targets then (if abort_removes head then [] else [abort_entry head]) else [head])
        @ abort_entries targets rest"
    by (simp add: abort_entries_def)
  have keep: "shard_chain_ok store key current (head # abort_entries targets rest)
              = shard_chain_ok store key current (head # rest)"
  proof (cases "shards head key")
    case None
    then show ?thesis by (simp add: Cons.IH)
  next
    case (Some status)
    then show ?thesis by (cases status) (simp_all add: Cons.IH)
  qed
  show ?case
  proof (cases "snapshot head \<in> targets")
    case False
    with unfold keep show ?thesis by simp
  next
    case True
    show ?thesis
    proof (cases "abort_removes head")
      case True
      then have "shards head key = None \<or> shards head key = Some Shard_queued"
        by (cases key) (cases "shards head key", auto simp: abort_removes_def)
      then show ?thesis using True \<open>snapshot head \<in> targets\<close> unfold Cons.IH
        by (auto simp: Cons.IH)
    next
      case False
      with \<open>snapshot head \<in> targets\<close> unfold
      have "abort_entries targets (head # rest) = abort_entry head # abort_entries targets rest" by simp
      then show ?thesis using shard_chain_ok_abort_entry keep by simp
    qed
  qed
qed

lemma shard_chain_ok_no_success:
  assumes "\<forall>entry \<in> set entry_list. \<forall>shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "shard_chain_ok store key current entry_list"
  using assms by (induction entry_list arbitrary: current) (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shard_chain_ok_hand_over:
  "shard_chain_ok store key current (hand_over_shard key0 shard_gen entry_list)
   = shard_chain_ok store key current entry_list"
proof (induction entry_list arbitrary: current)
  case Nil
  then show ?case by simp
next
  case (Cons entry rest)
  show ?case
  proof (cases "shards entry key0 = Some Shard_queued")
    case True
    then show ?thesis
      by (cases "key = key0") (auto simp: success_files_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  next
    case False
    then show ?thesis using Cons by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  qed
qed


definition link_shard_chain :: "system \<Rightarrow> bool"
  where "link_shard_chain sys =
    (\<forall>key. shard_chain_ok
               (system_store (system_common sys))
               key
               (repository_shard_generations (system_sip sys) key)
               (entries (system_sip sys)))"

lemma generation_extends_report:
  assumes "history_follows store (index, shard) history shard_before"
    and "record_entries_agree store (Report_result snapshot_id index shard new history)"
  shows "generation_extends store (index, shard) shard_before (Shard_generation new)"
proof -
  from assms(2) obtain listing files where
    content: "store (Shard_generation_blob index shard new) = Some (Shard_generation_content listing)"
    and built: "listing = with_added_snapshot history (snapshot_name_of snapshot_id) files"
    and fresh: "history (snapshot_name_of snapshot_id) = None" by auto
  have grows: "history \<subseteq>\<^sub>m listing"
    using built fresh by (auto simp: map_le_def with_added_snapshot_def)
  show ?thesis unfolding generation_extends_def
  proof (intro allI impI)
    fix listing_earlier listing_later
    assume earlier: "generation_entries store (index, shard) shard_before = Some listing_earlier"
      and later: "generation_entries store (index, shard) (Shard_generation new) = Some listing_later"
    from later content have "listing_later = listing" by (simp add: generation_entries_def)
    moreover from assms(1) earlier have "listing_earlier = history"
      unfolding history_follows_def by (auto simp: generation_entries_def)
    ultimately show "listing_earlier \<subseteq>\<^sub>m listing_later" using grows by simp
  qed
qed

lemma shard_chain_ok_report:
  assumes guarantee: "system_guarantee sys"
    and init: "link_records_init sys"
    and chain: "link_shard_chain sys"
    and reported: "system_shard sys (index, shard) = Some (Report_result
                                                               snapshot_id
                                                               index
                                                               shard
                                                               new
                                                               history)"
    and step: "sip_step
                   (system_sip sys)
                   (Some (Receive_shard_result
                            (Shard_snapshot_result
                                 snapshot_id
                                 index
                                 shard
                                 (Shard_snapshot_success (Shard_generation new)))))
                   sip'"
  shows "\<forall>key. shard_chain_ok
                   (system_store (system_common sys))
                   key
                   (repository_shard_generations sip' key)
                   (entries sip')"
  using step
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status before entry after previous)
  have entries_eq: "entries (system_sip sys) = before @ entry # after"
    and entry_snapshot: "snapshot entry = snapshot_id"
    and entry_init: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
    using update_shard_snapshot_status by simp_all
  have copy: "repository_shard_generations sip' = repository_shard_generations (system_sip sys)"
    using update_shard_snapshot_status by simp
  have new_entries: "entries sip' = before @ entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>
                       # hand_over_shard (index, shard) (Shard_generation new) after"
    using update_shard_snapshot_status by simp
  from guarantee have sip_g: "sip_guarantee (system_sip sys) ()" and shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from sip_g have queueing: "queueing (system_sip sys)" and distinct: "distinct_snapshots (system_sip sys)"
    by (simp_all add: sip_guarantee_def)
  from shard_guarantee_sound[OF shard_g reported] have sound: "shard_record_sound
                                                                   (index, shard)
                                                                   (Report_result
                                                                        snapshot_id
                                                                        index
                                                                        shard
                                                                        new
                                                                        history)
                                                                   (shard_view (system_common sys))" .
  then have agree: "record_entries_agree (system_store (system_common sys)) (Report_result
                                                                                 snapshot_id
                                                                                 index
                                                                                 shard
                                                                                 new
                                                                                 history)"
    by (simp add: shard_record_sound_def shard_view_def)
  from init[unfolded link_records_init_def, rule_format, OF reported]
  obtain shard_before entry' where
    member: "entry' \<in> set (entries (system_sip sys))"
    and named: "snapshot entry' = snapshot_id"
    and init': "shards entry' (index, shard) = Some (Shard_Snapshot_Status.Shard_init shard_before)"
    and previous_ok: "history_follows
                          (system_store (system_common sys))
                          (index, shard)
                          history
                          shard_before"
    by (auto simp: record_previous_ok.simps)
  have inj: "inj_on snapshot (set (entries (system_sip sys)))"
    using distinct unfolding distinct_snapshots_def by (simp add: distinct_map)
  have entry_member: "entry \<in> set (entries (system_sip sys))" using entries_eq by simp
  from inj_onD[OF inj _ member entry_member] named entry_snapshot
  have same_entry: "entry' = entry" by simp
  with init' entry_init have previous_eq: "shard_before = previous" by simp
  have chain_before: "chain (index, shard) (entries (system_sip sys))
                      = chain (index, shard) before @ Shard_Snapshot_Status.Shard_init previous # chain (index, shard) after"
    using entries_eq entry_init by (simp add: chain_append)
  from queueing_hand_over[OF queueing chain_before]
  have previous_latest: "previous = latest_generation (repository_shard_generations (system_sip sys) (index, shard)) (chain (index, shard) before)" .
  from queueing_sorted[OF queueing, of "(index, shard)"] chain_before
  have sorted: "sorted_wrt chain_before (chain (index, shard) before @ Shard_Snapshot_Status.Shard_init previous # chain (index, shard) after)"
    by simp
  then have queued_after: "\<forall>status \<in> set (chain (index, shard) after). status = Shard_queued"
    by (simp add: sorted_wrt_append chain_before_def)
  have after_ok: "\<forall>entry2 \<in> set after. \<forall>shard_gen. shards entry2 (index, shard) \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  proof (intro ballI allI notI)
    fix entry2 shard_gen
    assume "entry2 \<in> set after" and "shards entry2 (index, shard) = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    then have "Shard_Snapshot_Status.Shard_success shard_gen \<in> set (chain (index, shard) after)"
      by (auto simp: chain_members)
    with queued_after show False by auto
  qed
  have cur_eq: "shard_chain_end
                    (index, shard)
                    (repository_shard_generations (system_sip sys) (index, shard))
                    before
                =
                 previous"
    using previous_latest by (simp add: shard_chain_end_latest)
  from agree previous_ok previous_eq have extends:
    "generation_extends
         (system_store (system_common sys))
         (index, shard)
         previous
         (Shard_generation new)"
    using generation_extends_report[OF _ agree] by simp
  from agree have files_ok: "success_files
                                 (system_store (system_common sys))
                                 (index, shard)
                                 (entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>)
                                 (Shard_generation new)"
    unfolding success_files_def using entry_snapshot
    by (auto simp: generation_entries_def entry_includes_def with_added_snapshot_def)
  show ?thesis
  proof
    fix key
    show "shard_chain_ok
              (system_store (system_common sys))
              key
              (repository_shard_generations sip' key)
              (entries sip')"
    proof (cases "key = (index, shard)")
      case True
      with chain[unfolded link_shard_chain_def] have old: "shard_chain_ok
                                                               (system_store (system_common sys))
                                                               (index, shard)
                                                               (repository_shard_generations (system_sip sys) (index, shard))
                                                               (entries (system_sip sys))" by blast
      from True show ?thesis
        using copy new_entries cur_eq extends files_ok after_ok
        by (simp add: shard_chain_ok_append shard_chain_ok_hand_over shard_chain_ok_no_success) (use old entries_eq shard_chain_ok_append in simp)
    next
      case False
      with chain[unfolded link_shard_chain_def] have old: "shard_chain_ok
                                                               (system_store (system_common sys))
                                                               key
                                                               (repository_shard_generations (system_sip sys) key)
                                                               (entries (system_sip sys))" by blast
      from False show ?thesis
        using old copy new_entries entries_eq
        by (simp add: shard_chain_ok_append shard_chain_ok_hand_over success_files_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    qed
  qed
qed

subsection \<open>The chain survives a change of the store\<close>

definition snapshot_blob_stays ::
  "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "snapshot_blob_stays store store' key entry =
    (\<forall>files. store' (Shard_snapshot_blob (fst key) (snd key) (snapshot entry)) = Some (Shard_snapshot_content files)
       \<longrightarrow> store (Shard_snapshot_blob (fst key) (snd key) (snapshot entry)) = Some (Shard_snapshot_content files))"

lemma shard_chain_ok_mono:
  assumes "shard_chain_ok store key current entry_list"
    and "generation_stays store store' key current"
    and "\<And>entry shard_gen. entry \<in> set entry_list
           \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
           \<Longrightarrow> generation_stays store store' key shard_gen
             \<and> snapshot_blob_stays store store' key entry"
  shows "shard_chain_ok store' key current entry_list"
  using assms
proof (induction entry_list arbitrary: current)
  case Nil
  then show ?case by simp
next
  case (Cons entry rest)
  show ?case
  proof (cases "shards entry key")
    case None
    with Cons show ?thesis by (auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)
  next
    case (Some status)
    show ?thesis
    proof (cases status)
      case (Shard_success shard_gen)
      with Some have success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by simp
      from Cons.prems(1) success have files_ok: "success_files store key entry shard_gen"
        and extends: "generation_extends store key current shard_gen"
        and rest_ok: "shard_chain_ok store key shard_gen rest" by simp_all
      from Cons.prems(3)[of entry shard_gen] success
      have stays_gen: "generation_stays store store' key shard_gen"
        and stays_blob: "snapshot_blob_stays store store' key entry" by simp_all
      have files_ok': "success_files store' key entry shard_gen"
        unfolding success_files_def
      proof (rule conjI)
        show "\<exists>uuid. shard_gen = Shard_generation uuid" using files_ok unfolding success_files_def by blast
      next
        show "\<forall>files listing.
                store' (Shard_snapshot_blob (fst key) (snd key) (snapshot entry)) = Some (Shard_snapshot_content files)
                \<longrightarrow> generation_entries store' key shard_gen = Some listing
                \<longrightarrow> entry_includes listing (snapshot_name_of (snapshot entry)) files"
        proof (intro allI impI)
          fix files listing
          assume blob: "store' (Shard_snapshot_blob (fst key) (snd key) (snapshot entry)) = Some (Shard_snapshot_content files)"
            and listing: "generation_entries store' key shard_gen = Some listing"
          from stays_blob blob have "store (Shard_snapshot_blob (fst key) (snd key) (snapshot entry)) = Some (Shard_snapshot_content files)"
            unfolding snapshot_blob_stays_def by blast
          moreover from stays_gen listing have "generation_entries store key shard_gen = Some listing"
            unfolding generation_stays_def by blast
          ultimately show "entry_includes listing (snapshot_name_of (snapshot entry)) files"
            using files_ok unfolding success_files_def by blast
        qed
      qed
      have extends': "generation_extends store' key current shard_gen"
        unfolding generation_extends_def
      proof (intro allI impI)
        fix listing_earlier listing_later
        assume "generation_entries store' key current = Some listing_earlier"
          and "generation_entries store' key shard_gen = Some listing_later"
        with Cons.prems(2) stays_gen have "generation_entries store key current = Some listing_earlier"
          and "generation_entries store key shard_gen = Some listing_later"
          unfolding generation_stays_def by blast+
        with extends show "listing_earlier \<subseteq>\<^sub>m listing_later" unfolding generation_extends_def by blast
      qed
      have "shard_chain_ok store' key shard_gen rest"
        by (rule Cons.IH[OF rest_ok stays_gen]) (use Cons.prems(3) in auto)
      with Some Shard_success files_ok' extends' show ?thesis by simp
    next
      case Shard_init
      with Some Cons show ?thesis by (auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)
    next
      case Shard_queued
      with Some Cons show ?thesis by (auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)
    next
      case Shard_failed
      with Some Cons show ?thesis by (auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)
    next
      case Shard_missing
      with Some Cons show ?thesis by (auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)
    qed
  qed
qed

lemma system_step_snapshot_blob_stays:
  assumes guarantee: "system_guarantee sys" and init: "link_records_init sys"
    and step: "system_step participants sys sys'"
    and member: "entry \<in> set (entries (system_sip sys))"
    and success: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "snapshot_blob_stays
             (system_store (system_common sys))
             (system_store (system_common sys'))
             (index, shard)
             entry"
  unfolding snapshot_blob_stays_def
proof (intro allI impI)
  fix files
  assume present': "system_store (system_common sys')
        (Shard_snapshot_blob (fst (index, shard)) (snd (index, shard)) (snapshot entry)) = Some (Shard_snapshot_content files)"
  let ?name = "Shard_snapshot_blob index shard (snapshot entry)"
  show "system_store (system_common sys)
        (Shard_snapshot_blob (fst (index, shard)) (snd (index, shard)) (snapshot entry)) = Some (Shard_snapshot_content files)"
  proof (cases "system_store (system_common sys) ?name")
    case None
    from present' have present_new: "system_store (system_common sys') ?name \<noteq> None" by simp
    have derived: "blob_derived_snapshot ?name = Some (snapshot entry)" by (simp add: blob_derived_snapshot_def)
    from store_new_blob[OF guarantee step None present_new derived]
    have "(\<exists>index' shard' operation. system_shard sys (index', shard') = Some operation
                                     \<and> shard_position_target operation = (snapshot entry, index', shard')
                                     \<and> ?name = Shard_snapshot_blob index' shard' (snapshot entry))
          \<or> (\<exists>position. system_finalize sys = Some position
                        \<and> finalize_position_snapshot position = snapshot entry
                        \<and> (?name = Snapshot_info_blob (snapshot entry)
                           \<or> ?name = Global_metadata_blob (snapshot entry)))" .
    then show ?thesis
    proof
      assume "\<exists>index' shard' operation. system_shard sys (index', shard') = Some operation
                                        \<and> shard_position_target operation = (snapshot entry, index', shard')
                                        \<and> ?name = Shard_snapshot_blob index' shard' (snapshot entry)"
      then obtain operation where located: "system_shard sys (index, shard) = Some operation"
        and target: "shard_position_target operation = (snapshot entry, index, shard)" by auto
      from init[unfolded link_records_init_def, rule_format, OF located]
      obtain generation_before entry' where
        member': "entry' \<in> set (entries (system_sip sys))"
        and named: "snapshot entry' = fst (shard_position_target operation)"
        and init': "shards entry' (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation_before)"
        by (auto simp: record_previous_ok.simps)
      from guarantee have "distinct_snapshots (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
      then have inj: "inj_on snapshot (set (entries (system_sip sys)))"
        unfolding distinct_snapshots_def by (simp add: distinct_map)
      from inj_onD[OF inj _ member' member] named target
      have "entry' = entry" by simp
      with init' success show ?thesis by simp
    next
      assume "\<exists>position. system_finalize sys = Some position
                         \<and> finalize_position_snapshot position = snapshot entry
                         \<and> (?name = Snapshot_info_blob (snapshot entry)
                            \<or> ?name = Global_metadata_blob (snapshot entry))"
      then show ?thesis by auto
    qed
  next
    case (Some content)
    from system_step_store(1)[OF guarantee step] Some
    have "system_store (system_common sys') ?name = Some content
          \<or> system_store (system_common sys') ?name = None"
      by auto
    with present' Some show ?thesis by auto
  qed
qed

subsection \<open>The chain across a finalization\<close>

lemma generation_extends_refl: "generation_extends store key shard_gen shard_gen"
  by (simp add: generation_extends_def map_le_refl)

lemma generation_extends_trans:
  assumes "generation_extends store key first second" and "generation_extends store key second third"
    and "generation_entries store key second \<noteq> None"
  shows "generation_extends store key first third"
proof -
  from assms(3) obtain listing_second where second: "generation_entries store key second = Some listing_second" by blast
  show ?thesis unfolding generation_extends_def
  proof (intro allI impI)
    fix listing_first listing_third
    assume "generation_entries store key first = Some listing_first"
      and "generation_entries store key third = Some listing_third"
    with assms(1,2) second have "listing_first \<subseteq>\<^sub>m listing_second" "listing_second \<subseteq>\<^sub>m listing_third"
      unfolding generation_extends_def by blast+
    then show "listing_first \<subseteq>\<^sub>m listing_third" by (rule map_le_trans)
  qed
qed

lemma shard_chain_ok_rebase:
  "shard_chain_ok store key current (rebase_entries old_generation new_generation entry_list)
   = shard_chain_ok store key current entry_list"
  by (induction entry_list arbitrary: current)
     (auto simp: rebase_entries_def success_files_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

definition gens_present ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_generation \<Rightarrow> snapshot_entry list \<Rightarrow> bool"
  where "gens_present store key current entry_list =
    (generation_entries store key current \<noteq> None
     \<and> (\<forall>entry \<in> set entry_list. \<forall>shard_gen.
          shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
          \<longrightarrow> generation_entries store key shard_gen \<noteq> None))"

lemma shard_chain_end_present:
  assumes "gens_present store key current entry_list"
  shows "generation_entries store key (shard_chain_end key current entry_list) \<noteq> None"
  using assms unfolding gens_present_def
  by (induction entry_list arbitrary: current) (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shard_chain_ok_extends_end:
  assumes "shard_chain_ok store key current entry_list" and "gens_present
                                                                 store
                                                                 key
                                                                 current
                                                                 entry_list"
  shows "generation_extends store key current (shard_chain_end key current entry_list)"
  using assms
proof (induction entry_list arbitrary: current)
  case Nil
  then show ?case by (simp add: generation_extends_refl)
next
  case (Cons entry rest)
  show ?case
  proof (cases "shards entry key")
    case None
    with Cons show ?thesis by (auto simp: gens_present_def)
  next
    case (Some status)
    show ?thesis
    proof (cases status)
      case (Shard_success shard_gen)
      with Some have success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by simp
      from Cons.prems(1) success have extends: "generation_extends store key current shard_gen"
        and rest_ok: "shard_chain_ok store key shard_gen rest" by simp_all
      from Cons.prems(2) success have present_gen: "generation_entries store key shard_gen \<noteq> None"
        and rest_present: "gens_present store key shard_gen rest" by (auto simp: gens_present_def)
      from Cons.IH[OF rest_ok rest_present] have "generation_extends
                                                      store
                                                      key
                                                      shard_gen
                                                      (shard_chain_end key shard_gen rest)" .
      from generation_extends_trans[OF extends this present_gen] success
      show ?thesis by simp
    next
      case Shard_init
      with Some Cons show ?thesis by (auto simp: gens_present_def)
    next
      case Shard_queued
      with Some Cons show ?thesis by (auto simp: gens_present_def)
    next
      case Shard_failed
      with Some Cons show ?thesis by (auto simp: gens_present_def)
    next
      case Shard_missing
      with Some Cons show ?thesis by (auto simp: gens_present_def)
    qed
  qed
qed

lemma shard_chain_end_rewrite:
  assumes "shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "shard_chain_end key shard_gen (map (rewrite_generations finished) entry_list) = shard_gen"
  using assms
  by (induction entry_list)
     (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shard_chain_ok_rewrite:
  assumes "shard_chain_ok store key current before" and "gens_present store key current before"
    and "generation_extends store key (shard_chain_end key current before) shard_gen"
    and "generation_entries store key shard_gen \<noteq> None"
    and finished: "shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    and named: "\<exists>uuid. shard_gen = Shard_generation uuid"
  shows "shard_chain_ok store key shard_gen (map (rewrite_generations finished) before)"
  using assms(1-4)
proof (induction before arbitrary: current)
  case Nil
  then show ?case by simp
next
  case (Cons entry rest)
  have rewritten: "\<And>entry. shards (rewrite_generations finished entry) key
                     = map_option (rewrite_status finished key) (shards entry key)"
    by (rule shards_rewrite_generations)
  show ?case
  proof (cases "shards entry key")
    case None
    with Cons rewritten show ?thesis by (auto simp: gens_present_def)
  next
    case (Some status)
    show ?thesis
    proof (cases status)
      case (Shard_success old_gen)
      with Some have success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success old_gen)" by simp
      from Cons.prems(1) success have files_ok: "success_files store key entry old_gen"
        and rest_ok: "shard_chain_ok store key old_gen rest" by simp_all
      from Cons.prems(2) success have present_old: "generation_entries store key old_gen \<noteq> None"
        and rest_present: "gens_present store key old_gen rest" by (auto simp: gens_present_def)
      from Cons.prems(3) success have ext_rest: "generation_extends
                                                     store
                                                     key
                                                     (shard_chain_end key old_gen rest)
                                                     shard_gen"
        by simp
      from shard_chain_ok_extends_end[OF rest_ok rest_present]
      have "generation_extends store key old_gen (shard_chain_end key old_gen rest)" .
      from generation_extends_trans[OF this ext_rest shard_chain_end_present[OF rest_present]]
      have old_extends: "generation_extends store key old_gen shard_gen" .
      have new_head: "shards (rewrite_generations finished entry) key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        using rewritten success finished by (simp add: rewrite_status_def)
      have "success_files store key (rewrite_generations finished entry) shard_gen"
        unfolding success_files_def
      proof (rule conjI)
        show "\<exists>uuid. shard_gen = Shard_generation uuid" by (rule named)
      next
        show "\<forall>files listing.
                store (Shard_snapshot_blob
                           (fst key)
                           (snd key)
                           (snapshot (rewrite_generations finished entry)))
                =
                 Some (Shard_snapshot_content files)
                \<longrightarrow> generation_entries store key shard_gen = Some listing
                \<longrightarrow> entry_includes
                      listing
                      (snapshot_name_of (snapshot (rewrite_generations finished entry)))
                      files"
        proof (intro allI impI)
        fix files listing
        assume blob: "store (Shard_snapshot_blob
                                 (fst key)
                                 (snd key)
                                 (snapshot (rewrite_generations finished entry)))
                      =
                       Some (Shard_snapshot_content files)"
          and listing: "generation_entries store key shard_gen = Some listing"
        from present_old obtain listing_old where old: "generation_entries store key old_gen = Some listing_old" by blast
        from blob have blob': "store (Shard_snapshot_blob (fst key) (snd key) (snapshot entry)) = Some (Shard_snapshot_content files)"
          by (simp add: rewrite_generations_def)
        from files_ok blob' old obtain listed where "listing_old (snapshot_name_of (snapshot entry)) = Some listed" "files \<subseteq> listed"
          unfolding success_files_def entry_includes_def by blast
        moreover from old_extends old listing have "listing_old \<subseteq>\<^sub>m listing"
          unfolding generation_extends_def by blast
        ultimately have "listing (snapshot_name_of (snapshot entry)) = Some listed"
          by (auto simp: map_le_def dom_def)
        with \<open>files \<subseteq> listed\<close> show "entry_includes
                                        listing
                                        (snapshot_name_of (snapshot (rewrite_generations finished entry)))
                                        files"
          unfolding entry_includes_def by (auto simp: rewrite_generations_def)
        qed
      qed
      moreover have "shard_chain_ok store key shard_gen (map (rewrite_generations finished) rest)"
        by (rule Cons.IH[OF rest_ok rest_present]) (use ext_rest Cons.prems(4) in simp_all)
      ultimately show ?thesis
        unfolding list.map shard_chain_ok.simps new_head by (simp add: generation_extends_refl)
    next
      case Shard_init
      with Some have unchanged: "shards (rewrite_generations finished entry) key = Some status"
        using rewritten by (simp add: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      have "shard_chain_ok store key shard_gen (map (rewrite_generations finished) rest)"
        by (rule Cons.IH[of current]) (use Cons.prems Some Shard_init in \<open>auto simp: gens_present_def\<close>)
      with unchanged Shard_init show ?thesis by simp
    next
      case Shard_queued
      with Some have unchanged: "shards (rewrite_generations finished entry) key = Some status"
        using rewritten by (simp add: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      have "shard_chain_ok store key shard_gen (map (rewrite_generations finished) rest)"
        by (rule Cons.IH[of current]) (use Cons.prems Some Shard_queued in \<open>auto simp: gens_present_def\<close>)
      with unchanged Shard_queued show ?thesis by simp
    next
      case Shard_failed
      with Some have unchanged: "shards (rewrite_generations finished entry) key = Some status"
        using rewritten by (simp add: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      have "shard_chain_ok store key shard_gen (map (rewrite_generations finished) rest)"
        by (rule Cons.IH[of current]) (use Cons.prems Some Shard_failed in \<open>auto simp: gens_present_def\<close>)
      with unchanged Shard_failed show ?thesis by simp
    next
      case Shard_missing
      with Some have unchanged: "shards (rewrite_generations finished entry) key = Some status"
        using rewritten by (simp add: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      have "shard_chain_ok store key shard_gen (map (rewrite_generations finished) rest)"
        by (rule Cons.IH[of current]) (use Cons.prems Some Shard_missing in \<open>auto simp: gens_present_def\<close>)
      with unchanged Shard_missing show ?thesis by simp
    qed
  qed
qed

lemma shard_chain_ok_rewrite_none:
  assumes "\<forall>shard_gen. shards finished key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "shard_chain_ok store key current (map (rewrite_generations finished) entry_list)
         = shard_chain_ok store key current entry_list"
  using assms
  by (induction entry_list arbitrary: current)
     (auto simp: rewrite_generations_def success_files_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shard_chain_end_rewrite_none:
  assumes "\<forall>shard_gen. shards finished key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "shard_chain_end key current (map (rewrite_generations finished) entry_list)
         = shard_chain_end key current entry_list"
  using assms
  by (induction entry_list arbitrary: current)
     (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma gens_present_append:
  "gens_present store key current (first @ second)
   \<Longrightarrow> gens_present store key current first \<and> gens_present store key current second"
  unfolding gens_present_def by auto

lemma shard_chain_ok_finalize:
  assumes ok: "shard_chain_ok store key current (before @ finished # after)"
    and present: "gens_present store key current (before @ finished # after)"
    and completed: "completed finished"
  shows "shard_chain_ok
             store
             key
             (case shards finished key of
                Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
              | _ \<Rightarrow> current)
             (map (rewrite_generations finished) before @ after)"
proof (cases "\<exists>shard_gen. shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)")
  case False
  then have nonsuccess: "\<forall>shard_gen. shards finished key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)" by blast
  from ok have "shard_chain_ok store key current before"
    and "shard_chain_ok store key (shard_chain_end key current before) (finished # after)"
    by (simp_all add: shard_chain_ok_append)
  with nonsuccess have "shard_chain_ok store key current before"
    and "shard_chain_ok store key (shard_chain_end key current before) after"
    by (cases "shards finished key"; auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)+
  moreover have "(case shards finished key of
                    Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
                  | _ \<Rightarrow> current) = current"
    using nonsuccess by (cases "shards finished key"; auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)
  ultimately show ?thesis
    by (simp add: shard_chain_ok_append shard_chain_ok_rewrite_none[OF nonsuccess] shard_chain_end_rewrite_none[OF nonsuccess])
next
  case True
  then obtain shard_gen where finished: "shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by blast
  from ok have ok_before: "shard_chain_ok store key current before"
    and ok_rest: "shard_chain_ok store key (shard_chain_end key current before) (finished # after)"
    by (simp_all add: shard_chain_ok_append)
  from ok_rest finished have ok_after: "shard_chain_ok store key shard_gen after"
    and extends: "generation_extends store key (shard_chain_end key current before) shard_gen" by simp_all
  from present finished have present_before: "gens_present store key current before"
    and present_gen: "generation_entries store key shard_gen \<noteq> None"
    unfolding gens_present_def by auto
  from ok_rest finished have "success_files store key finished shard_gen" by simp
  then have named: "\<exists>uuid. shard_gen = Shard_generation uuid" unfolding success_files_def by blast
  have "shard_chain_ok store key shard_gen (map (rewrite_generations finished) before)"
    by (rule shard_chain_ok_rewrite[OF ok_before present_before extends present_gen finished named])
  then show ?thesis using ok_after finished
    by (simp add: shard_chain_ok_append shard_chain_end_rewrite)
qed

end
