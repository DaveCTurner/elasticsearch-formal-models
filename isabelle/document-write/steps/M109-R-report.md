# M109-R report — A9 part 2 against Java; A9 stays open

## Key statements

```isabelle
(* Primary_Write: Java's toAppend rule *)
definition version_is_live :: "live_version_value option ⇒ bool" where
  "version_is_live vo ⟷ (case vo of None ⇒ False | Some v ⇒ ¬ is_delete_version v)"

definition primary_advances_msu ::
  "primary_write_request ⇒ lucene_index_mode option ⇒ primary_engine_state ⇒ bool" where
  "primary_advances_msu req mode pes ⟷
     pwr_kind req = Primary_delete
     ∨ (mode ≠ Some Lucene_add_document ∧ version_is_live (primary_current_version pes (pwr_id req)))"

(* System: the request samples the primary's MSU; the copy advances to it first *)
  sys_mark_primary_applied: ... (sampled_replication_operation (pes_msu (sys_primary st)))
  sys_replica_write: ... snd (replica_apply_step (replica_op_of_receipt w)
                                (replica_advance_msu (rop_msu rop) (sys_replicas st aid)))

(* Failover *)
definition earlier_writes A w = {w' ∈ A. wr_id w' = wr_id w ∧ wr_seq_no w' < wr_seq_no w}

definition live_before R A w ⟷
  (if earlier_writes A w = {} then version_is_live (R (wr_id w))
   else ∃w'. latest_earlier_write A w w' ∧ wr_kind w' = Primary_index)

definition advances_msu R A w ⟷ wr_kind w = Primary_delete ∨ live_before R A w

definition system_msu_ok :: "system_state ⇒ bool" where
  "system_msu_ok st ⟷
     (∀w ∈ sys_accepted_writes st.
        (∀w' ∈ earlier_writes (sys_accepted_writes st) w. wr_seq_no w' ≤ pes_msu (sys_primary st))
        ∧ (advances_msu (sys_restored_versions st) (sys_accepted_writes st) w ⟶
             wr_seq_no w ≤ pes_msu (sys_primary st)))
     ∧ (∀w m. system_rop_msus st w = Some m ⟶
          m ≤ pes_msu (sys_primary st)
          ∧ (∀w' ∈ earlier_writes (sys_accepted_writes st) w. wr_seq_no w' ≤ m)
          ∧ (advances_msu (sys_restored_versions st) (sys_accepted_writes st) w ⟶ wr_seq_no w ≤ m))
     ∧ (∀aid w m. sys_replica_after_writes st aid w ≠ None ⟶
          system_rop_msus st w = Some m ⟶ 0 ≤ m ⟶ m ≤ res_msu (sys_replicas st aid))"

lemma system_reachable_msu_ok: "system_reachable st ⟹ system_msu_ok st"

theorem replicated_write_msu_covers_earlier_writes:            (* I1 *)
  assumes "system_reachable st" and "sys_replications st w = Some rop"
    and "w' ∈ sys_accepted_writes st" "wr_id w' = wr_id w" "wr_seq_no w' < wr_seq_no w"
  shows "wr_seq_no w' ≤ rop_msu rop"

theorem replicated_write_msu_below_seq_no:                     (* I2 *)
  assumes "system_reachable st" and "sys_replications st w = Some rop"
    and "rop_msu rop < wr_seq_no w"
  shows "wr_kind w = Primary_index"
    and "⋀w'. latest_earlier_write (sys_accepted_writes st) w w' ⟹ wr_kind w' = Primary_delete"
    and "earlier_writes (sys_accepted_writes st) w = {} ⟹
           ¬ version_is_live (sys_restored_versions st (wr_id w))"

lemma replica_takes_append_only_iff:
  "replica_takes_append_only e op ⟷
     ro_kind op = Replica_index
     ∧ ¬ lcp_has_processed (res_lcp e) (ro_seq_no op)
     ∧ res_msu e ≤ lcp_processed_checkpoint (res_lcp e)"

theorem replica_append_only_has_no_gap:
  assumes "system_reachable st" and "sys_replications st w = Some rop"
    and "replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st aid))
           (replica_op_of_receipt w)"
  shows "⋀w'. w' ∈ earlier_writes (sys_accepted_writes st) w ⟹ copy_has_processed st aid w'"
    and "¬ live_before (sys_restored_versions st) (sys_accepted_writes st) w"

theorem replica_no_append_only_after_later_write:
  assumes "system_reachable st" and "sys_replications st w = Some rop"
    and "w' ∈ sys_accepted_writes st" "wr_id w' = wr_id w" "wr_seq_no w < wr_seq_no w'"
    and "sys_replica_after_writes st aid w' ≠ None"
  shows "¬ replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st aid))
           (replica_op_of_receipt w)"

lemma replay_outcome_non_primary_plan:
  "replay_outcome e op =
     plan_as_non_primary (res_msu e) (res_lcp e) (res_version_map e) (res_lucene e) op"

(* Safety *)
lemma a9_msu_witness:
  assumes "p ≠ r" and "0 < t"
  shows "∃st w rop. system_reachable st ∧ sys_replications st w = Some rop
           ∧ rop_msu rop < wr_seq_no w
           ∧ replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st r))
               (replica_op_of_receipt w)"
    and "∃st w rop w'. system_reachable st ∧ sys_replications st w = Some rop
           ∧ w' ∈ sys_accepted_writes st ∧ wr_id w' = wr_id w
           ∧ wr_seq_no w' < wr_seq_no w ∧ rop_msu rop = wr_seq_no w"
    and "∃st w rop w'. system_reachable st ∧ sys_replications st w = Some rop
           ∧ w' ∈ sys_accepted_writes st ∧ wr_id w' = wr_id w
           ∧ wr_seq_no w < wr_seq_no w' ∧ sys_replica_after_writes st r w' ≠ None"
```

## D13 bar

1. No premise assumes a conclusion. I1 and I2 are about the MSU carried
   by a replicated write and take only reachability, the replication and
   the ordering of two writes, or the MSU's value. The two copy theorems'
   premises are about the copy's engine (its MSU and checkpoints) or its
   after-write record; their conclusions are about the line's writes. The
   append-only premise is stated through `plan_indexing_as_non_primary`,
   the function the replica write runs, and `replica_takes_append_only_iff`
   unfolds it.
2. Reachability does the work. `system_msu_ok` is proved by induction over
   every step. The primary write case uses `current_version_live_before`,
   which rests on `system_occ_history_ok`, `system_write_receipts_ok` and
   the finiteness of the accepted writes; the mark case on
   `system_replica_after_writes_ok`; the replica write case on the copy
   advancing its MSU first; the recovery case on the copy taking the
   primary's engine; the permit case on the permit only raising the MSU.
   The primary write case is proved for Java's rule, which advances the MSU
   less often than M75's did, so the invariant is the one Java relies on,
   not a consequence of advancing too often.
3. Wording. FIDELITY_GAPS B3: "Replication requests don't carry the
   primary's MSU" — they do now. "The replica append-only optimisation is
   sound only if primary MSU ≥ seqno of every update/delete issued; the
   model neither assumes nor proves it" — the model proves the javadoc's
   form, I1 and I2, and the two copy-side conclusions. B3's free
   `sys_advance_msu` on the global `sys_msu` remains (nothing in the
   engines reads it), so B3 stays open for its own turn. A9 item (a),
   which acked writes the promoted engine covers, is M110's and M111's.

Witnesses. `a9_msu_witness`: with two copies, the primary indexes a new
document (its MSU stays -1, Java's NO_OPS_PERFORMED), marks the write
applied and the copy would append it, which meets the premises of I2 and of
`replica_append_only_has_no_gap`. It then updates the document, its MSU
becomes the update's seqno, and the request for the update carries it,
which meets I1's premises. The copy applies the update first, which meets
`replica_no_append_only_after_later_write`'s. All three are reachable
states; the proof runs the steps.

## Java checked (pin `63c8c5e8a0cc`)

- `InternalEngine.java:1388-1391`: the primary advances its MSU iff
  `toAppend` is false, `toAppend = plan.indexIntoLucene &&
  plan.useLuceneUpdateDocument == false`; `:2482` every delete advances it.
  `:2363-2365` `optimizedAppendOnly` appends; `:2377-2393`
  `processNormally` uses `updateDocument` iff the current version is found
  and not a delete (`:2122-2123`). So an index of a deleted or missing
  document leaves the MSU alone. `:1396` asserts the seqno is assigned.
- `ReplicationOperation.java:187-188`: the MSU is sampled after the
  primary operation and asserted assigned; `:197`, `:359` send it with
  each replica request.
- `IndexShard.java:4575-4576`: the replica advances its MSU from the
  request before the operation runs; `InternalEngine.java:4430-4436`
  accumulates the maximum.
- `InternalEngine.java:2172-2205`: `planIndexingAsNonPrimary` skips a
  processed op, appends when the MSU is at or below the processed
  checkpoint (`:2192-2195`, asserting MSU < seqno), else compares with
  `compareOpToLuceneDocBasedOnSeqNo` (`:1119-1154`): version map, else the
  Lucene document's seqno.
- `InternalEngine.java:347`: an engine opens with MSU at its maximum
  seqno; the model's `store_engine` sets it to the replayed maximum
  (M102), a promoted copy keeps its own, a recovering copy takes the
  primary's.
- `Engine.java:2670-2703`: I1, I2 and the argument the copy theorems
  follow. One step is wrong ("MSU(O') is at least seqno(O')" fails for an
  index of a deleted document); the conclusion holds through I1 (JAVA-1).

## Limits

- The invariants are over the current line: the accepted writes reset at a
  crash, takeover or restart, and a copy's operations from an earlier line
  are not constrained. A copy that needs a rollback (B9, B10) is M110's
  ghost.
- The request samples the MSU when the write is marked applied, which can
  be after later primary writes; that only raises it.
- `sys_replica_permit_acquire` still takes a free MSU marker, and the global
  `sys_msu` with `sys_advance_msu` remains (B3). Both only raise an MSU or
  are read by no engine.
- Tombstones are never pruned (B5). The MSU argument uses only whether a
  document is live, and a pruned delete reads as not found, which is not
  live either, so pruning would not change it.
- The replica's append-only path records the version even when the map is
  unsafe (Java records it only in safe mode); the resolved version is the
  same.

## Decision

M109 is accepted as A9 part 2: replication requests carry the primary's
MSU, the primary follows Java's rule, and the Engine javadoc's invariants
and copy-side argument are proved with reachable witnesses. A9 stays OPEN.
Next: M110.
