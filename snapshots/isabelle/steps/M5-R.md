# M5-R: review and refactor M5 (the reorganisation part runs early, between M5.6 agents)

Read [COMMON.md](COMMON.md) and then [REVIEW.md](REVIEW.md). Together they are your briefing; this brief adds what is specific to M5. Current rules apply: commit after every successful
reformat-and-build, titles start `M5-R:` with no `Co-Authored-By` line, **no smoke tests, no scratch demonstrations, no liveness**, work only in `snapshots/isabelle` (D45). You did not write this code.

## Why this runs now (D46, D48)

Agents on M5.6 keep running out of context because they read very large theories to find a few definitions. `System_Snapshot_Links.thy` is about 2,500 lines, `System_Live_Set.thy` about 1,400,
`System_Writers.thy` about 870, the delete theories 700 to 810 each. This step makes the shared tree cheaper to work in, **before** M5.6 resumes. M5.6 (the live-set and obligation proofs) is not
finished: its theories are in progress and **must keep their statements**. The rest of M5-R (the milestone review proper) runs again, briefly, after M5.6 finishes.

## What to do, in this order (preserving meaning: REVIEW.md's one hard rule)

1. **Record the baseline.** Before changing anything, record in `steps/M5-R-report.md` the statements (text) of every theorem and definition in `System_*.thy` and of the closure theorems, and which
   locale hypotheses remain open (`obligation_*`, `obligation_live_set_preserved_l3`). After each step, show they are unchanged (identical text, or a renaming shown equivalent). Use a script to
   compare lemma and definition statements before and after, as in `steps/M3-R-report.md` and `steps/M4-R-report.md`.
2. **Split the large theories by topic**, preserving all statements and the dependency order. Candidates: `System_Snapshot_Links` into focused theories (the links from entries, from markers and
   shards, from the finalize and the delete, the growth lemmas of each index set, and the combined `snapshot_links` definition and step lemma at the end); `System_Live_Set` (the clauses
   L1a, L1b, L4, `live_publications`, `live_delete_listed`, and the definition and induction); `System_Writers`. Target: no theory over about 800 lines, each with a one-paragraph overview that
   says what it holds. Name theories for what they hold (CONVENTIONS.md section 2), update `ROOT` in dependency order, and narrow imports to what each uses. Do not rename lemmas that agents
   cite in `steps/M5-9-report.md` unless you update that report. The work in progress theory `System_Container_Links.thy` is part of the same family: split it the same way.
3. **Write the digest `doc/system-digest.md`** (about 150 lines): for each `System_*` theory its purpose, key definitions with line numbers (state, positions, the step rules, the live-set clauses,
   the links, the obligations), and the proof pattern used for per-rule preservation (what to open first). The aim is that an agent proving a new lemma can read the digest and a few line ranges
   instead of whole files. Also list, per component (SH, RP, FN, delete, removal, restore, SIP), the names of its position type, step relation, guarantee and footprint. Link it from CLAUDE.md
   and `steps/COMMON.md` (one line each).
4. **Extract duplication** in the per-rule preservation proofs only where a lemma or method clearly shortens several proofs (REVIEW.md item 2), and only if it does not change any statement. Do not
   spend long on this.
5. **Speed.** Report the slowest theories and commands before and after, and rewrite any proof near the 5-second per-command limit in a more structured way (CLAUDE.md), especially any `auto` over a
   many-conjunct statement.

6. **Run the theory index for the first time** (`python3 -I scripts/make_theory_index.py --build`, D47) once the splits are done, check that `doc/index/` looks right (entities and line ranges against the
   sources), fix the script if the output is noisy or wrong, and report the time and the size of `doc/index/`. Commit it.

7. **Merge the growth session.** The last M5.6 agent added a second session `Snapshots_Growth` (directory `growth/`, parent `Snapshots`, theory `System_Index_Growth`, 677 lines, decision D48) because it
   needed a fast rebuild loop. Merge that theory into `Snapshots` proper as a normal theory (split by topic with the others, named for what it holds), delete the `growth/` session from `ROOT`, and
   make sure `doc/theory-index` covers it (the index script indexes the `Snapshots` session only). The M5.6 successor must build only one session.

## Not in scope

No new theorems, rules, guards or clauses. Do not change the live set's clauses, the obligations or the locale hypotheses: M5.6 will prove them. Do not touch the component theories except to
split or narrow imports.

## Acceptance

The full build passes with no `sorry` after each step; every statement unchanged (the comparison is in the report); no theory over about 800 lines unless justified; `doc/system-digest.md` exists and is
linked; CONVENTIONS.md section 2 lists the new layout; `ROOT` is in dependency order. `steps/M5-R-report.md` (up to 70 lines): baseline, what moved where, sizes and speeds before and after, and
what M5.6's successor should know (new theory names for the lemmas in `steps/M5-9-report.md`; update that report's lemma locations). Commit after each split. Update M5-R in `steps/README.md`.
