# M7.1 report: an ambiguous blob write and the resolution of the root generation (COMPLETE, nineteenth run)

Status: every failure rule and the adoption are in `system_step` on the main branch (full build green, no sorry). Every headline theorem is re-proved for every rule with no change of statement. M7-R and M7-C follow, then M7.2.

## Built
- `Blob_Container`: `write_response` gains `Write_failed`; `write_blob` has outcomes success, failed without effect, took effect but reported failure (`write_blob_store_cases`, `write_blob_frame`, `write_blob_failed`, BC-G1, BC-G3 for every outcome).
- `Root_Protocol_Contract`/`Root_Protocol_Faults`: positions `Fail_publish`, `Resolve_list`, `Resolve_read`, `Resolve_adopt`, `Resolve_copy`; event `Root_resolved`; `root_fault_step`, `root_fault_guarantee` (with `unresolved_intact`, `written_roots_present`, `root_resolution_ok`), RP-G4, RP-G7 (`rp_g7_resolution`). The claim requires `pending = generation`.
- `Finalizer_Faults`, `Delete_Snapshots_Faults`: the failure rules (FN-G3, DC-G3), event `Finalize_failure_reported`.
- SIP: `finalize_snapshot_failed`, `finish_delete_failed`, `resolve_safe_generation` (D82, D94). `write_slot_exclusion` is `generation <= safe_generation`; `sip_g5_one_root_writer`, `at_most_one_root_writer`, `finalizes_serialised`, `sip_guarantee_write_task` restated.
- System rules: `finalize_write_failed`, `delete_write_failed`, `root_fault_alone`, `root_fail_answer_finalize`, `root_fail_answer_delete`, `root_resolve_adopt`. Ghosts: `system_orphans`, `system_handed`, `failed_delete_orphans`, `system_unresolved` (D83 to D97).
- The adoption's invariants: `link_unresolved` = `link_unresolved_roots` (root blobs above the safe generation hold the safe data, a member, or the awaiting data; set nonempty means a quiet root; failing write has `old_data_awaiting`), `_rows`, `_cleanup`, `_copy`, `_shape`, `link_delete_retained`, `link_delete_unheld`; step lemmas in `System_Unresolved_Steps` (`link_unresolved_step`, `frozen_step`, `new_member_cases`, `link_unresolved_copy_step`, `link_delete_unheld_step`). History: `link_unresolved_sound` with `link_history_sound` by induction (`history_sound_invariants`, `System_Sound_History`).
- Weakened (D100): the not-held conjunct of `link_handed_copy` and `link_unresolved_copy` is `unheld_generation` (`New_shard_generation` has no blob). Restated: `system_step_copy_cases` (an adoption disjunct), `system_step_sip_generations` (a published delete leaves `Await_publication`), `unheld_step_general`, `history_sound_finalize_at`, `names_step_data`.

## Decisions
D79 to D101 in `doc/decisions.md` (layering, orphans leaked, the adoption, ghost `system_unresolved`, A13, A14, D100, D101).

## Fault pass
Each headline theorem is stated over `system_step`, which now contains every failure rule and the adoption, so each holds for faulty executions as stated; none needed restating. The two statements the faults touched are premises: `delete_started` also holds when a member of `system_unresolved` lacks the snapshot (Q3, accepted leak: an ambiguous delete later adopted removes the snapshot without a reported done), and the create guard refuses the names of members (A14). `delete_is_all_or_nothing` and `no_lost_updates` are re-proved for an adopted ambiguous delete through `delete_leaves_others` (every member keeps the other snapshots) and `finalized_stays`. The interleavings that broke an invariant while building: a delete that empties a shard sets the generation `New` (no blob, so `link_handed_copy` is stated up to `New`, D100); the delete's fresh uuid and the shard-chosen uuids are lumped in `used_generations` (D101: `link_delete_unheld`); a second create of an adopted snapshot's name finalizes into two snapshots with one name (D98, A14).

## Java findings
Candidates recorded as assumptions, none confirmed (questions Q1 to Q5, JAVA_ISSUES.md JAVA-13, JAVA-14): every write after an indeterminate failure fails once (Q1); an ambiguous delete's adopted data (Q3); a restore starting before an ambiguous delete is resolved (JAVA-13, A13); a create of a name whose finalize failed ambiguously (JAVA-14, A14). The failed-finalize hand-over (`removeFailedSnapshotFromClusterState`) is modelled and proved safe: the data's old generation stays unheld and extended, so a removal list never names a live generation. No new Java issue was found in the nineteenth run.

## Docs
README section 5 (A9 partly released, JAVA-6 an obligation exercised, A13, A14), CONVENTIONS section 2, contract texts FN, DC, SIP, RP, RS, `doc/contracts/status.md`, `doc/invariants.md` section 11, the digest, `fault-plan.md`.

## What moves on
M7.2 to M7.5: zombie masters and takeover; the JAVA-6 session and the cluster-state tasks as components (CS-G2, CS-G3); the shard snapshotter's failure (SH-G3, M9). Orphans stay leaked (D81).

Build command: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`; last line `Finished Snapshots`.
