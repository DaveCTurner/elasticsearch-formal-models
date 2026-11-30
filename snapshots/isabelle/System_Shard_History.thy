theory System_Shard_History
  imports System_Flight_Removals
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
    qed
  qed
qed

lemma shard_chain_ok_rewrite_none:
  assumes "shards finished key = None"
  shows "shard_chain_ok store key current (map (rewrite_generations finished) entry_list)
         = shard_chain_ok store key current entry_list"
  using assms
  by (induction entry_list arbitrary: current)
     (auto simp: rewrite_generations_def success_files_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shard_chain_end_rewrite_none:
  assumes "shards finished key = None"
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
proof (cases "shards finished key")
  case None
  from ok have "shard_chain_ok store key current before"
    and "shard_chain_ok store key (shard_chain_end key current before) (finished # after)"
    by (simp_all add: shard_chain_ok_append)
  with None have "shard_chain_ok store key current before"
    and "shard_chain_ok store key (shard_chain_end key current before) after" by simp_all
  then show ?thesis using None
    by (simp add: shard_chain_ok_append shard_chain_ok_rewrite_none[OF None] shard_chain_end_rewrite_none[OF None])
next
  case (Some status)
  with completed obtain shard_gen where success: "status = Shard_Snapshot_Status.Shard_success shard_gen"
    unfolding completed_def by blast
  with Some have finished: "shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by simp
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
  then show ?thesis using Some success ok_after finished
    by (simp add: shard_chain_ok_append shard_chain_end_rewrite)
qed

subsection \<open>The chain across a step of the master\<close>

text \<open>
  What a step of the master other than a shard result does to the chain: either no entry has a
  success afterwards (a delete is executing), or the chain holds in the same store for the new
  entries and the new copy, and every success of the new entries comes from a success of an old
  entry of the same snapshot, with a generation the master held before.
\<close>

definition chain_facts ::
  "repository_blob_store \<Rightarrow> sip_state \<Rightarrow> sip_state \<Rightarrow> bool"
  where "chain_facts store state state' =
    ((\<forall>entry \<in> set (entries state'). \<forall>key shard_gen.
         shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen))
     \<or> ((\<forall>key. shard_chain_ok store key (repository_shard_generations state' key) (entries state'))
        \<and> (\<forall>entry key shard_gen. entry \<in> set (entries state')
             \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen)
        \<and> (\<forall>key. shard_held state key (repository_shard_generations state' key))))"

lemma start_queued_shards_no_success:
  assumes "\<forall>entry \<in> set entry_list. \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "\<forall>entry \<in> set (start_queued_shards start_generation started entry_list).
           \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  using assms by (induction entry_list arbitrary: started) (auto split: if_splits)

lemma initial_shard_status_not_success:
  "initial_shard_status state key \<noteq> Shard_Snapshot_Status.Shard_success shard_gen"
  by (auto simp: initial_shard_status_def split: if_splits)

lemma sip_step_chain:
  assumes step: "sip_step state event state'"
    and not_result: "\<forall>result. event \<noteq> Some (Receive_shard_result result)"
    and chain: "\<forall>key. shard_chain_ok
                          store
                          key
                          (repository_shard_generations state key)
                          (entries state)"
    and present: "\<forall>key shard_gen. shard_held state key shard_gen \<longrightarrow> generation_entries
                                                                       store
                                                                       key
                                                                       shard_gen \<noteq> None"
    and queued: "executing_queued state"
  shows "chain_facts store state state'"
proof -
  have unchanged: "entries state' = entries state \<Longrightarrow> repository_shard_generations state' = repository_shard_generations state
                   \<Longrightarrow> chain_facts store state state'"
    unfolding chain_facts_def using chain by (auto simp: shard_held_def intro: exI[of _ "_"])
  from step show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id keys)
    let ?new = "\<lparr>
      snapshot            = snapshot_id,
      shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
      repository_state_id = safe_generation state
    \<rparr>"
    have no_success: "\<And>key shard_gen. shards ?new key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (auto simp: initial_shard_status_def split: if_splits)
    have entries': "entries state' = entries state @ [?new]" using create_snapshot by simp
    have copy: "repository_shard_generations state' = repository_shard_generations state" using create_snapshot by simp
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      have "shard_chain_ok
                store
                key
                (shard_chain_end key (repository_shard_generations state key) (entries state))
                [?new]"
        by (rule shard_chain_ok_no_success) (auto simp: initial_shard_status_not_success split: if_splits)
      then have "shard_chain_ok
                     store
                     key
                     (repository_shard_generations state key)
                     (entries state @ [?new])"
        using chain[rule_format, of key] by (subst shard_chain_ok_append) blast
      then show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using entries' copy by simp
    qed
    have h_origin: "\<forall>entry key shard_gen. entry \<in> set (entries state')
             \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix entry key shard_gen
      assume member: "entry \<in> set (entries state')" and succ: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      with entries' have old_entry: "entry \<in> set (entries state)"
        by (auto split: if_splits) (metis initial_shard_status_not_success)
      show "(\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                         \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
            \<and> shard_held state key shard_gen"
        using old_entry succ unfolding shard_held_def by blast
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
      using copy by (simp add: shard_held_def)
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    with not_result show ?thesis by simp
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (delete_snapshots_new_entry targets)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (delete_snapshots_covered targets)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis by (intro unchanged) simp_all
  next
    case end_repository_data_write_task
    then show ?thesis by (intro unchanged) simp_all
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    have entries_eq: "entries state = before @ entry # after" and completed: "completed entry"
      using finalize_snapshot_done by simp_all
    have entries': "entries state' = rebase_entries
                                         (safe_generation state)
                                         generation
                                         (map (rewrite_generations entry) before @ after)"
      using finalize_snapshot_done by (simp add: finalize_snapshot_state_def Let_def)
    have copy: "\<And>key. repository_shard_generations state' key
                  = (case shards entry key of
                       Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
                     | _ \<Rightarrow> repository_shard_generations state key)"
      using finalize_snapshot_done by (simp add: finalize_snapshot_state_def Let_def)
    have origin: "\<And>shard_entry key shard_gen. shard_entry \<in> set (map (rewrite_generations entry) before @ after)
                    \<Longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                    \<Longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                                   \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                      \<and> shard_held state key shard_gen"
    proof -
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (map (rewrite_generations entry) before @ after)"
        and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member consider (rewritten) old where "old \<in> set before" "shard_entry = rewrite_generations entry old"
        | (later) "shard_entry \<in> set after" by auto
      then show "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                              \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                 \<and> shard_held state key shard_gen"
      proof cases
        case rewritten
        with success obtain old_status where old_status: "shards old key = Some old_status"
          and "rewrite_status entry key old_status = Shard_Snapshot_Status.Shard_success shard_gen"
          by (auto simp: shards_rewrite_generations)
        then have old_success: "\<exists>old_gen. old_status = Shard_Snapshot_Status.Shard_success old_gen"
          by (cases old_status) (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        then obtain old_gen where "old_status = Shard_Snapshot_Status.Shard_success old_gen" by blast
        have new_gen: "shard_gen = old_gen
                       \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          using \<open>rewrite_status entry key old_status = _\<close> \<open>old_status = _\<close>
          by (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        from rewritten entries_eq have "old \<in> set (entries state)" "entry \<in> set (entries state)" by auto
        with new_gen old_status \<open>old_status = _\<close> rewritten
        show ?thesis
          by (auto simp: shard_held_def rewrite_generations_def)
      next
        case later
        with entries_eq success show ?thesis by (auto simp: shard_held_def)
      qed
    qed
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      have ok: "shard_chain_ok
                    store
                    key
                    (repository_shard_generations state key)
                    (before @ entry # after)"
        using chain[rule_format, of key] entries_eq by simp
      have gens: "gens_present
                      store
                      key
                      (repository_shard_generations state key)
                      (before @ entry # after)"
        unfolding gens_present_def
      proof (intro conjI ballI allI impI)
        have "shard_held state key (repository_shard_generations state key)" by (simp add: shard_held_def)
        from present[rule_format, OF this] show "generation_entries
                                                     store
                                                     key
                                                     (repository_shard_generations state key) \<noteq> None" .
      next
        fix shard_entry shard_gen
        assume member: "shard_entry \<in> set (before @ entry # after)"
          and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        from member entries_eq have in_state: "shard_entry \<in> set (entries state)" by simp
        have "shard_held state key shard_gen"
          unfolding shard_held_def using in_state success by (intro disjI2 bexI[of _ shard_entry]) simp_all
        from present[rule_format, OF this] show "generation_entries store key shard_gen \<noteq> None" .
      qed
      from shard_chain_ok_finalize[OF ok gens completed]
      show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using entries' copy by (simp add: shard_chain_ok_rebase)
    qed
    have h_origin: "\<forall>shard_entry key shard_gen. shard_entry \<in> set (entries state')
             \<longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (entries state')"
        and succ: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member entries' obtain source where source: "source \<in> set (map (rewrite_generations entry) before @ after)"
        and "shard_entry = source \<or> shard_entry = source\<lparr>repository_state_id := generation\<rparr>"
        by (auto simp: rebase_entries_def split: if_splits)
      then have "snapshot shard_entry = snapshot source" "shards shard_entry key = shards source key"
        by auto
      with source succ origin[of source key shard_gen]
      show
        "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                      \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
         \<and> shard_held state key shard_gen" by simp
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
    proof
      fix key
      show "shard_held state key (repository_shard_generations state' key)"
        using copy entries_eq by (auto simp: shard_held_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    qed
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    have entries_eq: "entries state = before @ entry # after" and completed: "completed entry"
      using finalize_snapshot_failed by simp_all
    have entries': "entries state' = rebase_entries
                                         (safe_generation state)
                                         (safe_generation state)
                                         (map (rewrite_generations entry) before @ after)"
      using finalize_snapshot_failed by (simp add: finalize_snapshot_state_def Let_def)
    have copy: "\<And>key. repository_shard_generations state' key
                  = (case shards entry key of
                       Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
                     | _ \<Rightarrow> repository_shard_generations state key)"
      using finalize_snapshot_failed by (simp add: finalize_snapshot_state_def Let_def)
    have origin: "\<And>shard_entry key shard_gen. shard_entry \<in> set (map (rewrite_generations entry) before @ after)
                    \<Longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                    \<Longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                                   \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                      \<and> shard_held state key shard_gen"
    proof -
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (map (rewrite_generations entry) before @ after)"
        and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member consider (rewritten) old where "old \<in> set before" "shard_entry = rewrite_generations entry old"
        | (later) "shard_entry \<in> set after" by auto
      then show "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                              \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                 \<and> shard_held state key shard_gen"
      proof cases
        case rewritten
        with success obtain old_status where old_status: "shards old key = Some old_status"
          and "rewrite_status entry key old_status = Shard_Snapshot_Status.Shard_success shard_gen"
          by (auto simp: shards_rewrite_generations)
        then have old_success: "\<exists>old_gen. old_status = Shard_Snapshot_Status.Shard_success old_gen"
          by (cases old_status) (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        then obtain old_gen where "old_status = Shard_Snapshot_Status.Shard_success old_gen" by blast
        have new_gen: "shard_gen = old_gen
                       \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          using \<open>rewrite_status entry key old_status = _\<close> \<open>old_status = _\<close>
          by (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        from rewritten entries_eq have "old \<in> set (entries state)" "entry \<in> set (entries state)" by auto
        with new_gen old_status \<open>old_status = _\<close> rewritten
        show ?thesis
          by (auto simp: shard_held_def rewrite_generations_def)
      next
        case later
        with entries_eq success show ?thesis by (auto simp: shard_held_def)
      qed
    qed
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      have ok: "shard_chain_ok
                    store
                    key
                    (repository_shard_generations state key)
                    (before @ entry # after)"
        using chain[rule_format, of key] entries_eq by simp
      have gens: "gens_present
                      store
                      key
                      (repository_shard_generations state key)
                      (before @ entry # after)"
        unfolding gens_present_def
      proof (intro conjI ballI allI impI)
        have "shard_held state key (repository_shard_generations state key)" by (simp add: shard_held_def)
        from present[rule_format, OF this] show "generation_entries
                                                     store
                                                     key
                                                     (repository_shard_generations state key) \<noteq> None" .
      next
        fix shard_entry shard_gen
        assume member: "shard_entry \<in> set (before @ entry # after)"
          and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        from member entries_eq have in_state: "shard_entry \<in> set (entries state)" by simp
        have "shard_held state key shard_gen"
          unfolding shard_held_def using in_state success by (intro disjI2 bexI[of _ shard_entry]) simp_all
        from present[rule_format, OF this] show "generation_entries store key shard_gen \<noteq> None" .
      qed
      from shard_chain_ok_finalize[OF ok gens completed]
      show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using entries' copy by (simp add: shard_chain_ok_rebase)
    qed
    have h_origin: "\<forall>shard_entry key shard_gen. shard_entry \<in> set (entries state')
             \<longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (entries state')"
        and succ: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member entries' obtain source where source: "source \<in> set (map (rewrite_generations entry) before @ after)"
        and "shard_entry = source
             \<or> shard_entry = source\<lparr>repository_state_id := (safe_generation state)\<rparr>"
        by (auto simp: rebase_entries_def split: if_splits)
      then have "snapshot shard_entry = snapshot source" "shards shard_entry key = shards source key"
        by auto
      with source succ origin[of source key shard_gen]
      show
        "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                      \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
         \<and> shard_held state key shard_gen" by simp
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
    proof
      fix key
      show "shard_held state key (repository_shard_generations state' key)"
        using copy entries_eq by (auto simp: shard_held_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    qed
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
  next
    case (publish_delete_snapshots generation new_shard_generations)
    from publish_delete_snapshots queued have "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
      by (simp add: executing_queued_def)
    with publish_delete_snapshots show ?thesis
      unfolding chain_facts_def
      by (intro disjI1) (fastforce simp: publish_delete_state_def Let_def rebase_entries_def)
  next
    case (finish_delete_snapshots generation before deletion after)
    from finish_delete_snapshots have "executing_deletion (deletions state)" unfolding executing_deletion_def by auto
    with queued have all_queued: "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
      by (simp add: executing_queued_def)
    have "\<forall>entry \<in> set (start_queued_shards
                            (inflight_generation (repository_shard_generations state) (entries state))
                            {}
                            (entries state)).
            \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (rule start_queued_shards_no_success) (use all_queued in fastforce)
    with finish_delete_snapshots show ?thesis
      unfolding chain_facts_def by (intro disjI1) (simp add: finish_delete_state_def fail_delete_state_def Let_def)
    next
    case (finish_delete_failed expected before deletion after)
    from finish_delete_failed have "executing_deletion (deletions state)" unfolding executing_deletion_def by auto
    with queued have all_queued: "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
      by (simp add: executing_queued_def)
    have "\<forall>entry \<in> set (start_queued_shards
                            (inflight_generation (repository_shard_generations state) (entries state))
                            {}
                            (entries state)).
            \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (rule start_queued_shards_no_success) (use all_queued in fastforce)
    with finish_delete_failed show ?thesis
      unfolding chain_facts_def by (intro disjI1) (simp add: fail_delete_state_def Let_def)
  next
    case (resolve_safe_generation generation)
    have repo: "repository_shard_generations state' = repository_shard_generations state"
      and ents: "entries state' = rebase_entries (safe_generation state) generation (entries state)"
      using resolve_safe_generation by simp_all
    show ?thesis unfolding chain_facts_def
    proof (rule disjI2, intro conjI)
      show "\<forall>key. shard_chain_ok
                      store
                      key
                      (repository_shard_generations state' key)
                      (entries state')"
        using chain repo ents by (simp add: shard_chain_ok_rebase)
    next
      show "\<forall>entry key shard_gen. entry \<in> set (entries state')
              \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
              \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                             \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                \<and> shard_held state key shard_gen"
      proof (intro allI impI)
        fix entry key shard_gen
        assume mem: "entry \<in> set (entries state')"
          and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        from mem ents have "entry \<in> set (rebase_entries
                                             (safe_generation state)
                                             generation
                                             (entries state))" by simp
        from rebase_entries_origin[OF this] obtain old where
          old: "old \<in> set (entries state)" "snapshot old = snapshot entry" "shards old = shards entry" by blast
        from old(3) success have old_success: "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          by simp
        with old show "(\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                                    \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                       \<and> shard_held state key shard_gen"
          unfolding shard_held_def by blast
      qed
    next
      show "\<forall>key. shard_held state key (repository_shard_generations state' key)"
        by (simp add: repo shard_held_def)
    qed
  next
    case start_repository_cleanup
    then show ?thesis by (intro unchanged) simp_all
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (start_restore snapshot_id)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (finish_restore snapshot_id)
    then show ?thesis by (intro unchanged) simp_all
  qed
qed

subsection \<open>The chain across a step of the system\<close>

lemma generation_stays_present:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and present: "generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None"
  shows "generation_stays
             (system_store (system_common sys))
             (system_store (system_common sys'))
             key
             shard_gen"
proof (cases shard_gen)
  case New_shard_generation
  then show ?thesis by (simp add: generation_stays_def generation_entries_def)
next
  case (Shard_generation uuid)
  let ?name = "Shard_generation_blob (fst key) (snd key) uuid"
  from present Shard_generation obtain listing_old where
    old: "system_store (system_common sys) ?name = Some (Shard_generation_content listing_old)"
    by (auto simp: generation_entries_def split: option.splits blob_content.splits)
  from system_step_store(1)[OF guarantee step] old
  have "system_store (system_common sys') ?name = Some (Shard_generation_content listing_old)
        \<or> system_store (system_common sys') ?name = None" by auto
  then show ?thesis using old Shard_generation by (auto simp: generation_stays_def generation_entries_def)
qed

lemma chain_transfer:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and ok: "shard_chain_ok (system_store (system_common sys)) key current entry_list"
    and current_present: "generation_entries (system_store (system_common sys)) key current \<noteq> None"
    and gens: "\<And>entry shard_gen. entry \<in> set entry_list
                 \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                 \<Longrightarrow> generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None
                   \<and> snapshot_blob_stays
                         (system_store (system_common sys))
                         (system_store (system_common sys'))
                         key
                         entry"
  shows "shard_chain_ok (system_store (system_common sys')) key current entry_list"
  by (rule shard_chain_ok_mono[OF ok generation_stays_present[OF guarantee step current_present]])
     (use gens generation_stays_present[OF guarantee step] in blast)

lemma shard_held_present:
  assumes "link_held_ok sys" and "shard_held (system_sip sys) key shard_gen"
  shows "generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None"
proof (cases shard_gen)
  case New_shard_generation
  then show ?thesis by (simp add: generation_entries_def)
next
  case (Shard_generation uuid)
  obtain index shard where key: "key = (index, shard)" by (cases key)
  from assms Shard_generation key have "shard_generation_blob_ok
                                            (system_store (system_common sys))
                                            index
                                            shard
                                            uuid"
    by (auto simp: link_held_ok_def held_generation_def)
  then show ?thesis using Shard_generation key
    by (auto simp: shard_generation_blob_ok_def generation_entries_def)
qed

lemma shard_result_report:
  assumes "shard_snapshotter_step records shared (Some result) records' shared'"
  shows "\<exists>snapshot_id index shard new history.
           result = Shard_snapshot_result
                        snapshot_id
                        index
                        shard
                        (Shard_snapshot_success (Shard_generation new))
           \<and> records (index, shard) = Some (Report_result snapshot_id index shard new history)
           \<and> shard_store shared' = shard_store shared"
  using assms
  unfolding shard_snapshotter_step_def report_shard_result_def
  by (auto simp: start_shard_snapshot_def read_shard_generation_blob_def write_generation_blob_def
        upload_data_blob_def write_shard_level_snapshot_blob_def)

lemma hand_over_shard_origin:
  assumes "entry \<in> set (hand_over_shard key_handed shard_gen entry_list)"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_success success_gen)"
  shows "\<exists>old \<in> set entry_list. snapshot old = snapshot entry
                                \<and> shards old key = Some (Shard_Snapshot_Status.Shard_success success_gen)"
  using assms
proof (induction entry_list)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  show ?case
  proof (cases "shards head key_handed = Some Shard_queued")
    case True
    with Cons show ?thesis by (auto split: if_splits)
  next
    case False
    with Cons show ?thesis by auto
  qed
qed

lemma link_shard_chain_step:
  assumes guarantee: "system_guarantee sys" and init: "link_records_init sys" and held_ok: "link_held_ok sys"
    and chain: "link_shard_chain sys"
    and step: "system_step participants sys sys'"
  shows "link_shard_chain sys'"
proof -
  let ?store = "system_store (system_common sys)"
  from guarantee have sip_g: "sip_guarantee (system_sip sys) ()" by (simp add: system_guarantee_def)
  then have queued: "executing_queued (system_sip sys)" by (simp add: sip_guarantee_def)
  from chain have chain_key: "\<And>key. shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key) (entries (system_sip sys))"
    using chain unfolding link_shard_chain_def by metis
  have held_present: "\<And>key shard_gen. shard_held (system_sip sys) key shard_gen
                        \<Longrightarrow> generation_entries ?store key shard_gen \<noteq> None"
    by (rule shard_held_present[OF held_ok])
  have blob_stays: "\<And>old key shard_gen (entry :: snapshot_entry). old \<in> set (entries (system_sip sys))
      \<Longrightarrow> shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
      \<Longrightarrow> snapshot entry = snapshot old
      \<Longrightarrow> snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
  proof -
    fix old key shard_gen and entry :: snapshot_entry
    assume "old \<in> set (entries (system_sip sys))" and "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      and same: "snapshot entry = snapshot old"
    obtain index shard where key: "key = (index, shard)" by (cases key)
    from system_step_snapshot_blob_stays[OF guarantee init step \<open>old \<in> _\<close>] \<open>shards old key = _\<close> key
    have "snapshot_blob_stays ?store (system_store (system_common sys')) key old" by simp
    with same show "snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
      by (simp add: snapshot_blob_stays_def)
  qed
  have held_of: "\<And>old key shard_gen. old \<in> set (entries (system_sip sys))
      \<Longrightarrow> shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
      \<Longrightarrow> shard_held (system_sip sys) key shard_gen"
    unfolding shard_held_def by (intro disjI2 bexI) simp_all
  have held_cur: "\<And>key. shard_held
                            (system_sip sys)
                            key
                            (repository_shard_generations (system_sip sys) key)"
    by (simp add: shard_held_def)
  have unchanged_sip: "system_sip sys' = system_sip sys \<Longrightarrow> link_shard_chain sys'"
    unfolding link_shard_chain_def
  proof (intro allI)
    fix key
    assume same: "system_sip sys' = system_sip sys"
    show "shard_chain_ok
              (system_store (system_common sys'))
              key
              (repository_shard_generations (system_sip sys') key)
              (entries (system_sip sys'))"
      unfolding same
    proof (rule chain_transfer[OF guarantee step chain_key])
      show "generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None"
        by (rule held_present[OF held_cur])
    next
      fix entry shard_gen
      assume member: "entry \<in> set (entries (system_sip sys))"
        and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      show "generation_entries ?store key shard_gen \<noteq> None
            \<and> snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
        using held_present[OF held_of[OF member success]] blob_stays[OF member success refl] by simp
    qed
  qed
  have by_facts: "\<And>state'. chain_facts ?store (system_sip sys) state'
      \<Longrightarrow> system_sip sys' = state'
      \<Longrightarrow> link_shard_chain sys'"
  proof -
    fix state'
    assume facts: "chain_facts ?store (system_sip sys) state'" and same: "system_sip sys' = state'"
    from facts show "link_shard_chain sys'"
      unfolding chain_facts_def link_shard_chain_def same
    proof
      assume "\<forall>entry \<in> set (entries state'). \<forall>key shard_gen.
                 shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      then show "\<forall>key. shard_chain_ok
                           (system_store (system_common sys'))
                           key
                           (repository_shard_generations state' key)
                           (entries state')"
        by (auto intro: shard_chain_ok_no_success)
    next
      assume "(\<forall>key. shard_chain_ok ?store key (repository_shard_generations state' key) (entries state'))
              \<and> (\<forall>entry key shard_gen. entry \<in> set (entries state')
                   \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                   \<longrightarrow> (\<exists>old \<in> set (entries (system_sip sys)). snapshot old = snapshot entry
                                                             \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                     \<and> shard_held (system_sip sys) key shard_gen)
              \<and> (\<forall>key. shard_held (system_sip sys) key (repository_shard_generations state' key))"
      then obtain ok origin held where ok: "\<forall>key. shard_chain_ok ?store key (repository_shard_generations state' key) (entries state')"
        and origin: "\<forall>entry key shard_gen. entry \<in> set (entries state')
                   \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                   \<longrightarrow> (\<exists>old \<in> set (entries (system_sip sys)). snapshot old = snapshot entry
                                                             \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                     \<and> shard_held (system_sip sys) key shard_gen"
        and held: "\<forall>key. shard_held (system_sip sys) key (repository_shard_generations state' key)" by blast
      show "\<forall>key. shard_chain_ok
                      (system_store (system_common sys'))
                      key
                      (repository_shard_generations state' key)
                      (entries state')"
      proof
        fix key
        show "shard_chain_ok
                  (system_store (system_common sys'))
                  key
                  (repository_shard_generations state' key)
                  (entries state')"
        proof (rule chain_transfer[OF guarantee step ok[rule_format] held_present[OF held[rule_format]]])
          fix entry shard_gen
          assume member: "entry \<in> set (entries state')"
            and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          from origin[rule_format, OF member success]
          obtain old old_gen where
            old: "old \<in> set (entries (system_sip sys))" "snapshot old = snapshot entry"
            "shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)"
            and held_gen: "shard_held (system_sip sys) key shard_gen" by blast
          show "generation_entries ?store key shard_gen \<noteq> None
                \<and> snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
            using held_present[OF held_gen] blob_stays[OF old(1) old(3) old(2)[symmetric]] by simp
        qed
      qed
    qed
  qed
  from system_step_shard_sip[OF step] show ?thesis
  proof (elim disjE)
    assume "system_shard sys' = system_shard sys
            \<and> (system_sip sys' = system_sip sys
               \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                          \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))))"
    then show ?thesis
    proof (elim conjE disjE)
      assume "system_sip sys' = system_sip sys"
      then show ?thesis by (rule unchanged_sip)
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))"
      then obtain event where "sip_step (system_sip sys) event (system_sip sys')"
        and "\<forall>result. event \<noteq> Some (Receive_shard_result result)" by blast
      from sip_step_chain[OF this allI[OF chain_key] allI[OF allI[OF impI[OF held_present]]] queued]
      have facts: "chain_facts ?store (system_sip sys) (system_sip sys')" .
      show ?thesis by (rule by_facts[OF facts refl])
    qed
  next
    assume "\<exists>event shard_after shared_after.
              shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after
              \<and> system_shard sys' = shard_after
              \<and> ((event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys')))"
    then obtain event shard_after shared_after where
      sstep: "shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after"
      and rest: "(event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys'))"
      by blast
    from rest show ?thesis
    proof
      assume "event = None \<and> system_sip sys' = system_sip sys"
      then show ?thesis by (auto intro: unchanged_sip)
    next
      assume "\<exists>result. event = Some result
                       \<and> sip_step
                             (system_sip sys)
                             (Some (Receive_shard_result result))
                             (system_sip sys')"
      then obtain result where event: "event = Some result"
        and sstep_sip: "sip_step
                            (system_sip sys)
                            (Some (Receive_shard_result result))
                            (system_sip sys')" by blast
      from sstep event have "shard_snapshotter_step
                                 (system_shard sys)
                                 (shard_view (system_common sys))
                                 (Some result)
                                 shard_after
                                 shared_after"
        by simp
      from shard_result_report[OF this] obtain snapshot_id index shard new history where
        result: "result = Shard_snapshot_result
                              snapshot_id
                              index
                              shard
                              (Shard_snapshot_success (Shard_generation new))"
        and reported: "system_shard sys (index, shard) = Some (Report_result
                                                                   snapshot_id
                                                                   index
                                                                   shard
                                                                   new
                                                                   history)" by auto
      from sstep_sip result have sstep_sip': "sip_step
                                                  (system_sip sys)
                                                  (Some (Receive_shard_result (Shard_snapshot_result
                                                                                   snapshot_id
                                                                                   index
                                                                                   shard
                                                                                   (Shard_snapshot_success (Shard_generation new)))))
                                                  (system_sip sys')" by simp
      from shard_chain_ok_report[OF guarantee init chain reported sstep_sip']
      have ok: "\<forall>key. shard_chain_ok ?store key (repository_shard_generations (system_sip sys') key) (entries (system_sip sys'))" .
      from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from shard_guarantee_sound[OF shard_g reported]
      have "record_entries_agree ?store (Report_result snapshot_id index shard new history)"
        by (simp add: shard_record_sound_def shard_view_def)
      then obtain listing files where
        generation: "?store (Shard_generation_blob index shard new) = Some (Shard_generation_content listing)"
        and snap_blob: "?store (Shard_snapshot_blob index shard snapshot_id) = Some (Shard_snapshot_content files)" by auto
      from sstep_sip' show ?thesis
      proof (cases rule: sip_step.cases)
        case (update_shard_snapshot_status before entry after previous)
        have new_entries: "entries (system_sip sys') = before @ entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>
                       # hand_over_shard (index, shard) (Shard_generation new) after"
          using update_shard_snapshot_status by simp
        have copy: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
          using update_shard_snapshot_status by simp
        have entries_eq: "entries (system_sip sys) = before @ entry # after"
          and entry_snapshot: "snapshot entry = snapshot_id" using update_shard_snapshot_status by simp_all
        show ?thesis unfolding link_shard_chain_def
        proof
          fix key
          show "shard_chain_ok
                    (system_store (system_common sys'))
                    key
                    (repository_shard_generations (system_sip sys') key)
                    (entries (system_sip sys'))"
          proof (rule chain_transfer[OF guarantee step ok[rule_format]])
            show "generation_entries ?store key (repository_shard_generations (system_sip sys') key) \<noteq> None"
              by (rule held_present) (simp add: copy shard_held_def)
          next
            fix entry' shard_gen
            assume member: "entry' \<in> set (entries (system_sip sys'))"
              and success: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
            from member new_entries consider (before_entry) "entry' \<in> set before"
              | (the_entry) "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>"
              | (after_entry) "entry' \<in> set (hand_over_shard
                                                 (index, shard)
                                                 (Shard_generation new)
                                                 after)" by auto
            then show "generation_entries ?store key shard_gen \<noteq> None
                       \<and> snapshot_blob_stays ?store (system_store (system_common sys')) key entry'"
            proof cases
              case before_entry
              with entries_eq have old: "entry' \<in> set (entries (system_sip sys))" by simp
              have "shard_held (system_sip sys) key shard_gen" using old success unfolding shard_held_def by blast
              with held_present blob_stays[OF old success]
              show ?thesis by simp
            next
              case after_entry
              from hand_over_shard_origin[OF after_entry success]
              obtain old where
                "old \<in> set after" "snapshot old = snapshot entry'" "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by blast
              with entries_eq have old_member: "old \<in> set (entries (system_sip sys))" by simp
              have "shard_held (system_sip sys) key shard_gen"
                using old_member \<open>shards old key = _\<close> unfolding shard_held_def by blast
              with held_present blob_stays[OF old_member \<open>shards old key = _\<close> \<open>snapshot old = _\<close>[symmetric]]
              show ?thesis by simp
            next
              case the_entry
              show ?thesis
              proof (cases "key = (index, shard)")
                case True
                with the_entry success have gen: "shard_gen = Shard_generation new" by simp
                from the_entry entry_snapshot have named: "snapshot entry' = snapshot_id" by simp
                have present: "generation_entries ?store key shard_gen \<noteq> None"
                  using gen True generation by (simp add: generation_entries_def)
                have "snapshot_blob_stays ?store (system_store (system_common sys')) key entry'"
                  unfolding snapshot_blob_stays_def
                proof (intro allI impI)
                  fix files'
                  assume "system_store (system_common sys') (Shard_snapshot_blob
                                                                 (fst key)
                                                                 (snd key)
                                                                 (snapshot entry'))
                          =
                           Some (Shard_snapshot_content files')"
                  with True named have new_present: "system_store (system_common sys') (Shard_snapshot_blob
                                                                                            index
                                                                                            shard
                                                                                            snapshot_id)
                                                     =
                                                      Some (Shard_snapshot_content files')" by simp
                  from system_step_store(1)[OF guarantee step] snap_blob
                  have "system_store (system_common sys') (Shard_snapshot_blob
                                                               index
                                                               shard
                                                               snapshot_id)
                        =
                         Some (Shard_snapshot_content files)
                        \<or> system_store (system_common sys') (Shard_snapshot_blob
                                                                 index
                                                                 shard
                                                                 snapshot_id)
                          =
                           None" by auto
                  with new_present snap_blob True named
                  show "?store (Shard_snapshot_blob (fst key) (snd key) (snapshot entry'))
                            = Some (Shard_snapshot_content files')" by auto
                qed
                with present show ?thesis by simp
              next
                case False
                with the_entry success have old_success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by simp
                from entries_eq have old: "entry \<in> set (entries (system_sip sys))" by simp
                have "shard_held (system_sip sys) key shard_gen" using old old_success unfolding shard_held_def by blast
                with held_present blob_stays[OF old old_success] the_entry
                show ?thesis by simp
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed

lemma link_shard_chain_initial:
  assumes "system_initial sys"
  shows "link_shard_chain sys"
  using assms by (simp add: link_shard_chain_def system_initial_def sip_initial_def initial_sip_state_def)

subsection \<open>What the chain gives a finalize: the shard-level blob lists only files of the generation it names\<close>

lemma shard_chain_ok_member:
  assumes "shard_chain_ok store key current entry_list" and "entry \<in> set entry_list"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "success_files store key entry shard_gen"
  using assms
  by (induction entry_list arbitrary: current)
     (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

text \<open>
  The results of a completed entry are covered: the data blobs of the shard-level
  @{text "snap-"} blob of each are among those of the shard generation blob it names. So the start of a
  finalize needs no guard for it: it follows from
  the chain (the files of the snapshot are included in its entry of the generation blob) and from
  K1 (the generation blob is present).
\<close>

lemma chain_covered:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and member: "entry \<in> set (entries (system_sip sys))"
  shows "finalize_results_covered
             (system_store (system_common sys))
             (snapshot entry)
             (entry_shard_results entry)"
  unfolding finalize_results_covered_def
proof (intro allI impI)
  fix index shard generation
  assume result: "entry_shard_results entry (index, shard) = Some generation"
  then have success: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_success generation)"
    by (auto simp: entry_shard_results_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  have ok: "shard_chain_ok
                (system_store (system_common sys))
                (index, shard)
                (repository_shard_generations (system_sip sys) (index, shard))
                (entries (system_sip sys))"
    using chain unfolding link_shard_chain_def by metis
  from shard_chain_ok_member[OF ok member success]
  have files_ok: "success_files (system_store (system_common sys)) (index, shard) entry generation" .
  then obtain uuid where named: "generation = Shard_generation uuid" unfolding success_files_def by blast
  have held: "shard_held (system_sip sys) (index, shard) generation"
    unfolding shard_held_def using member success by (intro disjI2 bexI[of _ entry]) simp_all
  from held_ok held named have "shard_generation_blob_ok
                                    (system_store (system_common sys))
                                    index
                                    shard
                                    uuid"
    by (auto simp: link_held_ok_def held_generation_def)
  then obtain listing where blob: "system_store (system_common sys) (Shard_generation_blob
                                                                         index
                                                                         shard
                                                                         uuid)
                                   =
                                    Some (Shard_generation_content listing)"
    by (auto simp: shard_generation_blob_ok_def)
  show "\<exists>uuid. generation = Shard_generation uuid
               \<and> blob_children (system_store (system_common sys)) (Shard_snapshot_blob
                                                                       index
                                                                       shard
                                                                       (snapshot entry))
                   \<subseteq> blob_children (system_store (system_common sys)) (Shard_generation_blob
                                                                           index
                                                                           shard
                                                                           uuid)"
  proof (intro exI conjI)
    show "generation = Shard_generation uuid" by (rule named)
    show "blob_children (system_store (system_common sys)) (Shard_snapshot_blob
                                                                index
                                                                shard
                                                                (snapshot entry))
          \<subseteq> blob_children (system_store (system_common sys)) (Shard_generation_blob index shard uuid)"
    proof (cases "system_store (system_common sys) (Shard_snapshot_blob index shard (snapshot entry))")
      case None
      then show ?thesis by (simp add: blob_children_def)
    next
      case (Some content)
      show ?thesis
      proof (cases content)
        case (Shard_snapshot_content files)
        with Some files_ok blob named have "entry_includes
                                                listing
                                                (snapshot_name_of (snapshot entry))
                                                files"
          unfolding success_files_def by (simp add: generation_entries_def)
        then have "files \<subseteq> listed_files listing" by (rule entry_includes_listed)
        with Some Shard_snapshot_content blob show ?thesis
          by (auto simp: blob_children_def stored_data_blobs_def)
      qed (use Some blob in \<open>simp_all add: blob_children_def\<close>)
    qed
  qed
qed

end
