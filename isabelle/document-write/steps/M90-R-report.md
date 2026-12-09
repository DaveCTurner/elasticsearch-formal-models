# M90-R report

Key statement (`Safety.thy`):

```isabelle
theorem acked_realtime_get_visible_on_reachable:
  assumes "system_reachable st"
    and "w ∈ sys_acked_writes st"
  shows "∃w' ∈ sys_accepted_writes st.
           wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ system_realtime_get st (wr_id w) = write_get_result w'"
```

A1 bar, T2 half:

1. No premise assumes the conclusion: the premises are reachability and the
   ack event (`w ∈ sys_acked_writes st`). Nothing about the version map,
   realtime state or visibility is assumed.
2. Reachability does the work: the proof uses `system_reachable_write_receipts_ok`
   (induction over every step, including crash, refresh, recovery and the new
   ack step).
3. Criterion: every ack ⟹ realtime-visible unless superseded by a later
   accepted write, on reachable states alone. `acked_write_reachable` shows a
   reachable state with an acked index write whose get returns its content.

Limits (recorded in FIDELITY_GAPS):

- Crash clears acks, so writes acked before a crash are not covered (A6).
- Add-document freshness is a rely (Java assertion), not derived.
- The get reads `pes_lucene` as the refreshed INTERNAL view; refresh side
  effects of a get are not modelled.
- One replication op slot; mark-primary may bind any accepted receipt, not
  only the latest (over-approximation; T2 holds for whichever is bound).
- A3 unchanged: `replication_may_ack` holds right after mark-primary with no
  replica contacted.
- T1 still assumes `system_acked_refreshed_indexed`, so A1 stays OPEN (M91).
