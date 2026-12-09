theory Replica_Permit_Effects
  imports Operation_Permits Max_Seq_No_Of_Updates Primary_Terms
begin

section \<open>Replica permit side effects (M69)\<close>

text \<open>
  Abstract ordering from \<^verbatim>\<open>IndexShard.innerAcquireReplicaOperationPermit\<close>:
  after a permit is acquired (and before engine apply), reject stale
  \<open>opPrimaryTerm < operationPrimaryTerm\<close>, then
  \<^verbatim>\<open>updateGlobalCheckpointOnReplica\<close> and
  \<^verbatim>\<open>advanceMaxSeqNoOfUpdatesOrDeletes\<close>. These shared-state updates precede
  Lucene/replica apply.
\<close>

record replica_permit_state =
  rps_terms :: primary_terms_state
  rps_permits :: operation_permits
  rps_global_checkpoint :: seq_no
  rps_msu :: max_seq_no_of_updates

definition replica_permit_initial ::
  "primary_term \<Rightarrow> seq_no \<Rightarrow> replica_permit_state"
  where
  "replica_permit_initial term gcp =
     \<lparr>
       rps_terms            = primary_terms_initial term,
       rps_permits          = operation_permits_initial,
       rps_global_checkpoint = gcp,
       rps_msu              = msu_initial
     \<rparr>"

definition update_global_checkpoint_on_replica ::
  "seq_no \<Rightarrow> replica_permit_state \<Rightarrow> replica_permit_state"
  where
  "update_global_checkpoint_on_replica gcp st =
     st\<lparr>rps_global_checkpoint :=
          max (rps_global_checkpoint st) gcp\<rparr>"

definition advance_msu_from_primary ::
  "seq_no \<Rightarrow> replica_permit_state \<Rightarrow> replica_permit_state"
  where
  "advance_msu_from_primary msu_marker st =
     st\<lparr>rps_msu := advance_max_seq_no_of_updates msu_marker (rps_msu st)\<rparr>"

datatype replica_permit_outcome =
    Replica_permit_acquired
  | Replica_permit_delayed
  | Replica_permit_stale_term
  | Replica_permit_closed

definition acquire_replica_permit_with_effects ::
  "primary_term \<Rightarrow> seq_no \<Rightarrow> seq_no \<Rightarrow> replica_permit_state \<Rightarrow>
     replica_permit_outcome \<times> replica_permit_state"
  where
  "acquire_replica_permit_with_effects op_term gcp msu_marker st =
     (case try_acquire_permit (rps_permits st) of
        None \<Rightarrow> (Replica_permit_closed, st)
      | Some (permits', False) \<Rightarrow>
          (Replica_permit_delayed, st\<lparr>rps_permits := permits'\<rparr>)
      | Some (permits', True) \<Rightarrow>
          (if op_term < pts_operation (rps_terms st) then
             (Replica_permit_stale_term,
              st\<lparr>rps_permits :=
                   (case release_permit permits' of
                      None \<Rightarrow> permits'
                    | Some p \<Rightarrow> p)\<rparr>)
           else
             (Replica_permit_acquired,
              advance_msu_from_primary msu_marker
                (update_global_checkpoint_on_replica gcp
                   (st\<lparr>rps_permits := permits'\<rparr>)))))"

lemma stale_term_rejects_before_effects:
  assumes "\<not> op_closed (rps_permits st)"
    and "op_queued_blocks (rps_permits st) = 0"
    and "op_term < pts_operation (rps_terms st)"
  shows "fst (acquire_replica_permit_with_effects op_term gcp msu_marker st) =
           Replica_permit_stale_term"
    and "rps_global_checkpoint
           (snd (acquire_replica_permit_with_effects op_term gcp msu_marker st)) =
         rps_global_checkpoint st"
    and "rps_msu
           (snd (acquire_replica_permit_with_effects op_term gcp msu_marker st)) =
         rps_msu st"
  using assms
  by (simp_all add: acquire_replica_permit_with_effects_def try_acquire_permit_def
                    release_permit_def)

lemma acquired_advances_gcp_and_msu:
  assumes "\<not> op_closed (rps_permits st)"
    and "op_queued_blocks (rps_permits st) = 0"
    and "op_term \<ge> pts_operation (rps_terms st)"
    and "is_assigned_seq_no msu_marker"
  shows "fst (acquire_replica_permit_with_effects op_term gcp msu_marker st) =
           Replica_permit_acquired"
    and "rps_global_checkpoint
           (snd (acquire_replica_permit_with_effects op_term gcp msu_marker st)) =
         max (rps_global_checkpoint st) gcp"
    and "rps_msu
           (snd (acquire_replica_permit_with_effects op_term gcp msu_marker st)) =
         max (rps_msu st) msu_marker"
  using assms
  by (simp_all add: acquire_replica_permit_with_effects_def try_acquire_permit_def
                    update_global_checkpoint_on_replica_def advance_msu_from_primary_def
                    advance_max_seq_no_of_updates_def)

lemma delayed_when_block_queued:
  assumes "\<not> op_closed (rps_permits st)"
    and "op_queued_blocks (rps_permits st) > 0"
  shows "fst (acquire_replica_permit_with_effects op_term gcp msu_marker st) =
           Replica_permit_delayed"
    and "rps_global_checkpoint
           (snd (acquire_replica_permit_with_effects op_term gcp msu_marker st)) =
         rps_global_checkpoint st"
  using assms
  by (simp_all add: acquire_replica_permit_with_effects_def try_acquire_permit_def)

lemma effects_before_engine_apply_ordering:
  assumes "fst (acquire_replica_permit_with_effects op_term gcp msu_marker st) =
             Replica_permit_acquired"
  shows "op_term \<ge> pts_operation (rps_terms st)"
  using assms
  by (auto simp: acquire_replica_permit_with_effects_def try_acquire_permit_def
                  release_permit_def split: option.splits prod.splits if_splits)

end
