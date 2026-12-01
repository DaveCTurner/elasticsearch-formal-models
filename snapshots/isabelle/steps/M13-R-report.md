# M13-R report: review and refactor of M13

Branch `2026/11/27/snapshots-model`. Brief: the orchestrator's prompt. Full build green after each theory change (`Finished Snapshots (0:01:09 ...)`), no `sorry`.

## Changes
- `dd1c611`: five lifts were missing and are added as plain instantiations of `repositories_reachable_local` (below).
- `f0b3ae4` (prose only): `System_Headline` overview (A7 is no longer listed as an assumption of the single-repository theory; it names `Repositories_Service` and `Repositories_Headline`), `DESIGN.md` section 13 gains an 'As built' paragraph (the plan said rewrite `system` as a map; the model built the generic product, nothing existing changed; items 3 and 4 status), README M13 milestone line.
- Theory index regenerated last (own commit).

## Coverage of the headline theorems (System_Headline | Repositories_Headline)
never_corrupted, written_before_referenced, complete_blobs_stay, created_snapshot_restorable, index_blobs_write_once, delete_is_all_or_nothing, no_lost_updates, generation_monotonic, scheduling_exclusion, repository_cleanup_list_unreferenced, repository_cleanup_containers_unprotected, repository_cleanup_list_keeps_restore_snapshot_blobs, repository_cleanup_keeps_restorable_blobs: all 13 lifted (`repositories_<name>`; `repository_` prefix dropped on never_corrupted). `system_guarantee_holds` lifted as `repositories_guarantee_holds`; `system_closure` is conditional on its hypotheses and internal, not lifted.
System_Zombies: never_corrupted, created_snapshot_restorable, delete_is_all_or_nothing, no_lost_updates, blobs_immutable were lifted; ADDED index_blobs_write_once, scheduling_exclusion, generation_monotonic, removal_removes_only_unprotected. Not lifted by design: `zombie_reachable_projects` and `deposed_step_cluster_state_frozen` (step lemmas; the lifting lemma subsumes the first).
System_Remote_Reader: observed_snapshot_restorable and restore_fails_only_after_delete_or_rewrite were lifted; ADDED `repositories_remote_highest_root_intact` (the statement is about `system`, taken from the world's `world_ok`).

## Checks
- Dead code: no unused definition or lemma in the two theories (`repositories_step_physical_other` and `repositories_isolation` are used in the overview text or are theorems; `repositories_reachable_rtranclp`, `joint_step_set` are used). Imports: `Repositories_Service` needs `System_Remote_Reader` for `remote_world` and `Sublist` for `prefix`; `Repositories_Headline` only the service.
- No `wf`, no milestone or decision number, no single-character variable in either theory (grep).
- Prose: README sections 3 to 5 (A5, A7 rows, the 'What the theorems assume' paragraph names the world theorems), `doc/invariants.md` section 10, `doc/system-digest.md`, TRACEABILITY and CONVENTIONS layout checked: accurate; the digest now says one theorem per headline, zombie and remote theorem, which is true after `dd1c611` (apart from the two step lemmas above).
- Meaning preserved: `git diff m12 -- System_Unconditional.thy` empty; `git diff m12 -- System_Headline.thy` is the overview text only (no theorem or definition line). No definition of `intact`, `restorable` or the step relation changed.

## Over-approximation claims
- Independent product contains the joint behaviour: PROVED for the definition the model gives (`joint_step_rtranclp`, `joint_reachable_independent`, one use in `repositories_joint_never_corrupted`). What is only ARGUED is that the cluster's real joint steps (master change, node departure) have the shape `repositories_joint_step` (each key stays or takes a local step, independently): the model has no shared-master state, and the local step relation already contains `master_takeover` for each key.
- One tenure (or reader) per repository contains a cluster-wide tenure: ARGUED only. The world step lets repository A's master be deposed while B's is not; a cluster-wide tenure is a subset of those runs, but no lemma relates a shared-tenure model to the product (there is none). Joint steps are lifted only for `system_step`, not for the zombie or remote products.

## Findings for the maintainer, nothing changed
- The headline theorems are easy by design (the lifting lemma); `physical_blob` and A7 (`container_paths_disjoint`) are used inside no proof except `physical_address_injective`: A7 does no work for the safety theorems, which hold per key regardless. The hypothesis matters only to say the model of a key's container is faithful to the object store.
- `repositories_step` allows a stutter-free single-key step only; a key's `system_initial` has an empty store (OPEN-13).
- No Java issue candidate.

## For M14 and later
Theory sizes unchanged except `Repositories_Headline` (264 to about 300 lines). A new local system (typed stores, M14) gets its world by one `repositories_reachable` instance and one lemma `..._reachable_local`.
