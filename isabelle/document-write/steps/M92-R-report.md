# M92-R report

Key statements (`Safety.thy`):

```isabelle
theorem seqno_occ_correct_on_reachable:
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_any"
    and "last_accepted_write (sys_accepted_writes st) w"
    and "wr_id w = pwr_id req"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         ⟷ wr_kind w = Primary_index ∧ wr_seq_no w = if_seq_no
             ∧ wr_term w = if_primary_term"

corollary seqno_occ_system_write_on_reachable:
  (same premises)
  shows "sys_accepted_writes (system_apply_primary_write req pt st) ≠ sys_accepted_writes st
         ⟷ wr_kind w = Primary_index ∧ wr_seq_no w = if_seq_no
             ∧ wr_term w = if_primary_term"

theorem seqno_occ_unwritten_on_reachable:
  (reachability and the same CAS shape)
    and "∀w ∈ sys_accepted_writes st. wr_id w ≠ pwr_id req"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         ⟷ (∃v. sys_restored_versions st (pwr_id req) = Some v
                ∧ ¬ is_delete_version v ∧ lvv_seq_no v = if_seq_no
                ∧ lvv_primary_term v = if_primary_term)"

theorem accepted_write_uses_operation_term_on_reachable:
  assumes "system_reachable st"
    and "system_step st st'"
    and "w ∈ sys_accepted_writes st'" and "w ∉ sys_accepted_writes st"
  shows "wr_term w = pts_operation (sys_terms st)"
    and "∀w' ∈ sys_accepted_writes st.
           wr_seq_no w' < wr_seq_no w ∧ wr_term w' ≤ wr_term w"
```

with `last_accepted_write ws w ⟷ w ∈ ws ∧ (∀w' ∈ ws. wr_id w' = wr_id w ⟶
wr_seq_no w' ≤ wr_seq_no w)`. Also `accepted_seq_no_unique_on_reachable`,
`accepted_terms_monotone_on_reachable`,
`accepted_term_le_operation_term_on_reachable`, and in `System.thy`
`system_step_operation_term_monotone`. All follow from
`system_reachable_occ_history_ok`.

A2 bar:

1. No premise assumes the conclusion: the premises are reachability, the CAS
   shape of the request (the only shape Java accepts with `ifSeqNo`,
   `DocWriteRequest.java:315-347`) and the last accepted write to the id, which
   is a fact about the write history, not about the version map or OCC.
2. Reachability does the work: `system_occ_history_ok` is an induction over
   every step; the primary-write case uses `system_write_receipts_ok` (M90) for
   the fresh seqno.
3. Criterion: each id's current version is tied to its last accepted write;
   seqnos are unique; terms are monotone in seqno and bounded by the operation
   term, which never decreases; a newly accepted write carries the operation
   term. The witnesses show a reachable state where a CAS with the last write's
   term is accepted and one with another term is rejected, and one where the
   CAS is decided on Lucene doc values with no version-map entry.

Java checked: `planIndexingAsPrimary` (`InternalEngine.java:2067-2087`) calls
`enforceSafeAccess` and `resolveDocVersion` unless append-only;
`planIndexingAsPrimaryWithVersion` (2099-2160) rejects `ifSeqNo` on not-found
or deleted, then on seqno/term mismatch, then on version type; the index path
stores the version with `maybePutIndexUnderLock` (1441-1445,
`LiveVersionMap.java:390-402`), which keeps no entry without safe access, so
`loadDocIdAndVersion` on the Lucene doc values decides the next CAS.

Not met (crash): the history runs since the last crash. A crash keeps
`sys_terms` and the operation permits and restarts seqnos from the captured
baseline, so a seqno accepted but not captured before the crash is issued
again after it under the same term, and a CAS carrying the lost write's
(seqno, term) matches the new write. Java avoids this because the restarted
copy takes writes only as a newly assigned primary with a higher term. This
needs the crash semantics of A6 (and re-assignment, A4). A2 stays OPEN until
that is settled.

Other limits:

- No `gcDeletes` tombstone expiry (B5); for a CAS an expired and a kept
  tombstone both reject.
- After a non-append write Java's map is in safe-access mode and later
  append-only writes also enter it; the model never sets safe access, so they
  stay out. The resolved version is the same either way (the doc values hold
  it); the realtime-get path differs (B2/B4).
- Append-only requests still run OCC (B2); with `primary_append_only_fresh`
  the id is absent, so the outcome matches Java's.
- The request term is not checked against the pending term separately; the
  write and the term bump are each atomic (A10, B15).
