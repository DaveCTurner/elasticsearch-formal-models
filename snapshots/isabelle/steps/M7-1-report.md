# M7.1 report: an ambiguous blob write and the root-generation resolution (PARTIAL)

Status: items 1 and 3 of the brief are done at the component level; items 2 (except RP), 4 and 5 are not done. A fresh agent continues with the same id from "What remains".

## Plan (written first)
Rules to add: finalizer and delete write failure (FN-G3, DC-G3), RP failed write and resolution, SIP rules for a failed finalize, a failed delete and a resolved safe generation, shard failure (SH-G3, needs M9's failed status). Participants at the system layer: (Root, Finalize|Delete, SIP) for the failure answer, (Root, SIP) for each resolution task. Invariants expected to restate: see `doc/invariants.md` section 11.
Staging that I chose: adding a rule to `system_step` or to a component's step ripples into about 45 link theories, so each component's fault rules are proved at the component under a layered guarantee, then joined in one piece (D79).

## Built (all committed, full build green, 112 theories, no sorry)
- `Blob_Container`: `write_response` gains `Write_failed`; `write_blob` has three further outcomes (failed without effect, took effect but reported failure). Lemmas: `write_blob_store_cases`, `write_blob_frame` (all outcomes), `write_blob_create_if_absent_exists` (response `Already_exists` or `Write_failed`, store unchanged: BC-G3), `write_blob_create_if_absent_absent`, `write_blob_failed`; `write_blob_overwrite` and `_missing` now take `Write_succeeded`. SH, FN, DC rules name `Write_succeeded` (the unused `response` binder removed); statements of `store_typed_write` is for every outcome.
- `Root_Protocol_Contract`: positions `Fail_publish`, `Resolve_list`, `Resolve_read`, `Resolve_adopt`, `Resolve_copy`; event `Root_resolved`; the claim requires `pending = generation`; `Cluster_State.resolve_generation_task`.
- `Root_Protocol_Faults` (in ROOT, imported by nothing): rules `root_write_index_blob_failed`, `root_answer_publish_failed`, `root_start_resolution`, `root_resolve_list` (uses `list_blobs_by_prefix`, A8), `root_resolve_read`, `root_resolve_adopt`, `root_resolve_copy`; `root_fault_step`; `root_fault_guarantee` = `root_guarantee` plus `unresolved_intact`, `written_roots_present`, `root_resolution_ok`; `root_fault_step_guarantee` (every happy-path rule and every new rule keeps it), `root_fault_guarantee_initial`; theorems `rp_g4_failed_write_leaves_orphan`, `rp_g7_latest_is_greatest`, `rp_g7_resolution`.
- System layer unchanged: it compiled against the new store outcomes and the new constructors with no edit, so every system theorem is still the happy-path one. Headline theorems: unchanged, not yet re-proved for faulty executions.

## Decisions (doc/decisions.md D79 to D81)
D79 layering; D80 resolution as built: after a failed write the waiting write always fails once (its data is stale) and the roots in `(generation, pending]` are a footprint; D81 orphans are leaked (Java: finalize cleans nothing on failure; a failed shard snapshot deletes its data blobs but leaves the new shard `index-<uuid>`; `cleanupOldMetadata` removes root generations from `safe-1` to `new-1`, i.e. a root orphan, only after a later successful write, and not under the JAVA-6 fix, which adopts it).

## Java findings (none added to JAVA_ISSUES.md)
- JAVA-6's fix has a consequence to confirm with the maintainer: every write after an indeterminate failure fails once (the caller's data is built on a generation that the resolution just moved).
- Candidate, not proved: `removeFailedSnapshotFromClusterState` (SnapshotsService about 2683) passes the failed snapshot's shard generations to `stateWithoutSnapshot`, so later snapshots build on shard generation blobs whose history names a snapshot that is in no root data. Check `link_history_sound`, `link_shard_chain` and `delete_data_sound` when the SIP rule is built.

## What remains (for M7.1 continued, in order)
1. FN-G3 and DC-G3 at the component: failure rule at each write site (finalizer metadata blobs, delete shard generation blobs), with the position leaving and the event `Root_published Publish_failed` / `Delete_published Publish_failed`; layered guarantee as for RP.
2. SIP rules: failed finalize (remove the entry, hand over generations like `finalize_snapshot_state` but keep `safe_generation` and `repository_shard_generations`, slot to `Write_choosing`; `Finalize_failed` rely), failed delete (remove the delete entry keeping its ids), resolved safe generation (rebase, shard generations of the resolved data). They need `sip_guarantee` preserved (SIP_* theories).
3. The root footprint with `unresolved_blobs` and the rely conjunct (`root_protects`), then the joint rules in `system_step`, then re-prove every `*_step` link (`doc/invariants.md` section 11 lists the expected ones), `system_step_store` (outcomes already allow it: `write_blob_store_cases`), and the headline theorems.
4. SH-G3 needs a failed shard status (M9); until then the shard's failure is not modelled.
5. Update `status.md` for FN-G3, DC-G3, SH-G3 (still not modelled) once done.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` finished green.
