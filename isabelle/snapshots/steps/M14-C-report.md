# M14-C report: contract review of M14

Documents only; no theory changed, no build (tree as M14-R left it, green). Brief: the orchestrator's prompt. Commits titled `M14-C:`.

## What changed
- `status.md`: new section 'M14-C' (rows BC-G2 overwrite type, BC-G6/A15 root write type, RP-G7, the format rows, FN-R5, A15, A23, A24, OPEN-9 to OPEN-12, OPEN-14, counts, cut-point proposals); OPEN-9, OPEN-10 and OPEN-11 milestone cells updated; the M14 row of the milestone table.
- `blob-container.md` (open question and Existing model), `finalizer.md` FN-R5, `root-protocol.md` Existing model, `fault-plan.md` 'State at the close of M14'.

## Row counts
No contract row changed status. New: A24 (assumed), the format rows (stated, data level, no contract id). BC, RP, FN and the rest keep the M13-C counts.

## Findings
- The typed theorems are nearly case analyses of `write_blob_store_cases`. `atomic_replace_guard` is a statement about the typed store: the system rule keeps the A23 guard whatever the store, so A23 is not weakened for any system theorem. `Direct_root` is used by no rule.
- `min_compatible_version` matches the Java (`SnapshotsServiceUtils.java:910-933`, unknown version gives 7.5). `format_independent_of_nodes` says the written features do not depend on the node term, not that the version number does not.
- RP-G7: the resolution copies the root bytes forward, so the format never enters it.
- JAVA-18 (Q10, A24): recorded in M14-R with the reachability caveat (rare; practically unreachable on a repository created at 7.12 or later).
- OPEN-9 becomes 'never'; OPEN-11 'none'; OPEN-10 needs a Java fix; OPEN-12, OPEN-14 unchanged. OPEN-14 includes the limitation that the finalize rule is not parameterized by the store type.

## Rely conditions still undischarged
As after M13-C. A23 and A24 belong to no contract row.

## Proposed changes to cut points or ids (for the user)
1. A finalizer guarantee 'the root is written at a format that loses nothing the data holds' with A24 as its assumption, so the format has a contract row.
2. Rows FN-R6 (A23, the store) and FN-R7 (A24, the delete's advance of the format) in place of free-standing assumptions.
3. A store parameter on the system rule is the only way to make A23 a system theorem for cloud stores (about 30 theories, D123); the maintainer decides if it is worth it. Recommendation: no.

## For the next milestone
Recommendation: skip M15 (A7 is a hypothesis no theorem uses; A4 is a misconfiguration; overlap needs the shared-store rewrite D144 declined). M16, M17, M18 watch-lists are in `fault-plan.md`.
