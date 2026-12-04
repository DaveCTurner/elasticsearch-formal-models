# M10.2 report: the repository cleanup operation

STATUS: done. Full build green (134 theories), no sorry, no locale hypothesis, no new assumption, no Java issue. Decision D126. Java notes: `steps/M10-2-java-notes.md`.

## Prerequisite
`System_Flight_Removals.shard_step_flight_raw`: the `auto` over the unfolded step (about 2 minutes) is now one `subgoal` per rule of `shard_snapshotter_step` (5 seconds for the whole theory). The full build dropped from about 3 minutes to about 1 minute.

## What was built
SIP already had the cleanup entry and SIP-G4 (`cleanup`, `Cleanup_repository`, `Cleanup_done`, `start_repository_cleanup`, `finish_repository_cleanup`) but the cleanup did no work. Now:
- `System_Steps`: `repository_cleanup_removals store old expected held` (the list the Java computes from the root and container listings relative to the data it read: `stale_root_blobs` over the present root blobs, the listed containers the data does not name and the master does not hold), `repository_cleanup_ready` (entry open for the safe generation, finalize and delete at rest, no root write, `pending = generation`, data readable), `held_indices`, and the `system_step` rule `repository_cleanup_list` (participant Removal only; the tails receive the list as `Delete_list_received`; no store write, no SIP move). Per D123 there is no new component: the tails are the existing component.
- Re-proof: the rule needed a real case in `System_Live_Uuids`, `System_Live_Roots`, `System_Live_Set` (L1a, L1b, L4), `System_Held_Containers` (`removal_step_shape` fourth disjunct, `link_held_unlisted_step`, `link_held_containers_step`), `System_Dropping_Containers` (`cleanup_dropped`, `cleanup_dropped_ok`, `system_step_removal_left`, `dropping_containers_step` with two more premises `link_store_minted`, `link_restore_rows`); a trivial case in `System_Frame`, `System_Writers`, `System_Generation_Step` (2), `System_Root_Data_Link`, `System_Shard_Generation_Links`. Helpers in `System_Live_Clauses`: `cleanup_list_blobs`, `cleanup_list_containers`, `cleanup_ready_entries`, `cleanup_list_fresh`. `system_guarantee_holds_unconditional` and every headline statement are unchanged.
- Headline (`System_Headline`): `repository_cleanup_list_unreferenced` (DC-G1), `repository_cleanup_containers_unprotected` (DC-G2 for dropped containers), `repository_cleanup_keeps_restorable_blobs` (no step, so no tail of the cleanup, changes a blob reachable from the safe data; so no restorable snapshot is damaged).

## Abstractions (D126; each makes the model remove less than the Java)
The identity rewrite of the root is not a step (`pending = generation` stands for its success; with `pending > generation` the Java's write fails first and removes nothing, JAVA-6); containers of indices of which the master holds a shard generation are never dropped (a generation handed over by a failed finalize may name an index the data lacks); the entry may end before the tails finish; no temp blobs; the list is fixed in one step.

## Java findings
None that is an issue. Checked against the Java (notes): a zombie finalize against the cleanup's root write (the register CAS decides; the cleanup deletes only after its own write succeeded); a stale `index-N'` newer than the safe generation (kept: only `K < gen` is stale); a root listed but unreferenced (the late root landing of A17 and an unresolved root are covered by the resolution and the ordering write-then-delete). `JAVA_ISSUES.md` untouched.

## Not proved (stated, not hidden)
That the Java's list never names a protected stale root blob: the guard of `removal_create_record` refuses a list that does, so DC-G2 holds in the model, but the model has no clause that a running restore's snapshot is in the data at the safe generation (its master footprint protects `snap-S`/`meta-S`; `link_restore_rows` covers only restores with indices). It follows from SIP-G7 and `restore_starts_safe`; stating it is a small M11 or later link.

## Method
Staged (M9-2): rule added unguarded, temporary ROOT split `Snapshots_Base`, `wip/rest.sh`, `wip/errlist.sh`, `wip/dupcl.py` (duplicate a trivial case for the new rule), WIP branch `m10-2-wip`, ff-merged. `wip/rest/` is scratch.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` : Finished Snapshots (about 1 minute).
