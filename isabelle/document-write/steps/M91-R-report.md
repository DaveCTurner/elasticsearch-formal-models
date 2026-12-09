# M91-R report

Key statements (`Safety.thy`):

```isabelle
theorem acked_refreshed_search_visible_on_reachable:
  assumes "system_reachable st"
    and "w ∈ sys_acked_writes st"
    and "w ∈ sys_refreshed_writes st"
  shows "system_search_get st (wr_id w) = write_search_result w
         ∨ receipt_superseded (sys_accepted_writes st) w"

corollary acked_refreshed_index_search_visible_on_reachable:
  assumes "system_reachable st"
    and "w ∈ sys_acked_writes st"
    and "w ∈ sys_refreshed_writes st"
    and "wr_kind w = Primary_index"
  shows "system_search_visible st (wr_id w) (wr_content w)
         ∨ receipt_superseded (sys_accepted_writes st) w"
```

`system_search_get` is the EXTERNAL view of the primary's listener searcher;
`receipt_superseded A w` means a write to the same id with a higher seqno is in
`A`. T1 does not use the ack premise: visibility after a refresh does not depend
on the ack, in Java or in the model (`refreshed_search_visible_on_reachable`).

A1 bar, both halves (T2 statement in `M90-R-report.md`):

1. No premise assumes the conclusion: the premises are reachability, the ack
   event and (T1) the refresh event.
2. Reachability does the work: `system_reachable_write_receipts_ok`,
   `system_reachable_search_receipts_ok` and `system_reachable_refreshed_allowed`
   are inductions over every step.
3. Criterion: every ack ⟹ visible unless superseded holds in every later state
   up to the next crash. The witnesses show the premises are reachable.

Not met: A1's fill asks for visibility "in every later state". Crash clears
acks, and the model has no translog replay, so the theorems say nothing across
a crash. Java keeps a write acked under REQUEST durability across a crash
(translog replay) and may lose one acked under ASYNC; that is A6's "acked
survives crash". A1 stays OPEN.

Other limits:

- Primary searcher only; replicas have no searcher (B18).
- Superseded writes: the searcher keeps only the latest doc, so Java's
  point-in-time EXTERNAL reader (old version until the next refresh) is not
  represented and nothing is claimed.
- Crash keeps the listener searcher, which can still show docs the restored
  engine lost (A6/B18). T1 is unaffected because it speaks only of writes since
  the crash.
- A peer target's post-recovery enables the primary's listeners (A9).
- Ack ⟹ refreshed under IMMEDIATE or WAIT_UNTIL is not derived (A8).
