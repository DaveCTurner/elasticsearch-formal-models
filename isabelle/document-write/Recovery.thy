theory Recovery
  imports Identifiers
begin

section \<open>Peer recovery (M96)\<close>

text \<open>
  One peer recovery per initializing copy, run for that target by the acting
  primary's \<^verbatim>\<open>RecoverySourceHandler\<close> (pin
  \<^verbatim>\<open>RecoverySourceHandler.recoverToTarget\<close>, \<^verbatim>\<open>RecoverySourceHandler.java:159-358\<close>).
  The phase records how far the source has got through its steps under primary
  permits: the target's tracking was initiated (\<^verbatim>\<open>:312-313\<close>), its
  mark-in-sync was requested and may be pending (\<^verbatim>\<open>:1189-1201\<close>), the
  recovery was finalized with the target in-sync (\<^verbatim>\<open>:1182-1245\<close>), and the
  target has run \<^verbatim>\<open>postRecovery\<close> and reports \<^verbatim>\<open>shardStarted\<close>
  (\<^verbatim>\<open>RecoveryTarget.markAsDone\<close>, \<^verbatim>\<open>RecoveryTarget.java:293-300\<close>). A
  failure keeps the phase the recovery had reached. The target's engine, the
  tracker, the permits and the routing are the system's own (\<open>System\<close>).
\<close>

datatype recovery_phase =
    Recovery_started
  | Recovery_tracked
  | Recovery_marking
  | Recovery_finalized
  | Recovery_done

record peer_recovery =
  prc_phase :: recovery_phase
  prc_failed :: bool
  prc_source :: allocation_id
  prc_primary_relocation :: bool

definition peer_recovery_initial :: "allocation_id \<Rightarrow> bool \<Rightarrow> peer_recovery" where
  "peer_recovery_initial source relocation =
     \<lparr>prc_phase = Recovery_started, prc_failed = False, prc_source = source,
      prc_primary_relocation = relocation\<rparr>"

lemma peer_recovery_initial_fields [simp]:
  "prc_phase (peer_recovery_initial source relocation) = Recovery_started"
  "\<not> prc_failed (peer_recovery_initial source relocation)"
  "prc_source (peer_recovery_initial source relocation) = source"
  "prc_primary_relocation (peer_recovery_initial source relocation) = relocation"
  by (simp_all add: peer_recovery_initial_def)

text \<open>
  A recovery is running until the target is done or the recovery failed
  (\<^verbatim>\<open>RecoveriesCollection\<close> drops it in either case).
\<close>

definition recovery_running :: "peer_recovery \<Rightarrow> bool" where
  "recovery_running r \<longleftrightarrow> \<not> prc_failed r \<and> prc_phase r \<noteq> Recovery_done"

text \<open>
  The source has asked for the target to be marked in-sync
  (\<^verbatim>\<open>RecoverySourceHandler.java:1189-1201\<close>), whether or not the recovery
  failed afterwards.
\<close>

definition recovery_marked :: "peer_recovery \<Rightarrow> bool" where
  "recovery_marked r \<longleftrightarrow>
     prc_phase r \<noteq> Recovery_started \<and> prc_phase r \<noteq> Recovery_tracked"

lemma recovery_marked_phase_update [simp]:
  "recovery_marked (r\<lparr>prc_phase := p\<rparr>) \<longleftrightarrow>
     p \<noteq> Recovery_started \<and> p \<noteq> Recovery_tracked"
  by (simp add: recovery_marked_def)

lemma recovery_marked_failed_update [simp]:
  "recovery_marked (r\<lparr>prc_failed := b\<rparr>) \<longleftrightarrow> recovery_marked r"
  by (simp add: recovery_marked_def)

end
