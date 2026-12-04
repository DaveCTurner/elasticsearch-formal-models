# M13-C report: contract review of M13

Documents only; no theory changed, no build (tree as M13-R left it, green). Brief: the orchestrator's prompt. Commits titled `M13-C:`.

## What changed
- `status.md`: the MR table gets a Note column with evidence and caveats; new section 'M13-C' (rows BC-G1, BC-R1, MT-G1 to MT-G6, A4, A5, A7, OPEN-13 refined, counts, text fixes, cut-point proposals, notes for M14 to M18).
- `multi-repository.md`: Status, MR-G3, MR-R1, Not covered (unregister waits for no late writes), Existing model, Open questions.
- `fault-plan.md`: 'State at the close of M13 and what M14 to M18 must watch'.

## Row counts
New contract MR: 3 proved (G1 to G3), 2 assumed (R1 hypothesis, R2 A4). BC, MT, FN, SH, RR, CS, SIP, RP, DC, RS unchanged from M12-C.

## Substantive findings
- MR-G1 holds by construction (function update at one key): it is the shape of the model, not a theorem about the object store, and routing of a write to the right container is not modelled.
- MR-R1 (A7) is used by no theorem: the safety theorems hold per key whatever the paths are. It only says the containers are faithful to one store.
- MR-G3 is proved for the model's joint step (each key stays or takes a local step) and for `system_step` only; that a cluster's master change has this shape is argued. One tenure or reader per key containing a cluster-wide tenure is argued, with no lemma.
- OPEN-13 has three parts: re-registration with existing blobs; late writes (A17, A19, A22) landing in a later registration of the same path, which `ensureRepositoryNotInUse` (1214-1237) does not wait for (it waits for entries, deletions, cleanups and, by repository name only, restores); a remote reader of the same container.

## Rely conditions still undischarged
As after M12-C, plus MR-R1 (hypothesis; M15) and MR-R2 (A4, never). OPEN-13: M16.

## Proposed changes to cut points or ids (for the user)
1. MR-G1 restates BC-G1 and MR-R2 restates A4: keep MR-G1 as BC-G1 'for many containers', no separate row for MR-R2.
2. The per-project partition of the cluster-state register (A2 per partition) is in no contract; add a CS row so that the per-key reading is stated. A cluster-wide transition (M16 restart) is not covered by the independent product unless it is a local step of every key.
3. M15's overlapping layout cannot be expressed in the product (every key has its own store): it needs one shared store state, the rewrite D144 declined.

## For the next milestone
See `fault-plan.md` 'State at the close of M13'. M14 is per key and needs one lift per new headline statement.

## Java issue candidates
None added; `JAVA_ISSUES.md` untouched. A possible candidate to read in M16: late writes of a former life landing in a re-registered container (not investigated).
