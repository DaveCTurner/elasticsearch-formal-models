# M5-R: review and refactor M5 (the reorganisation part runs early, between M5.6 agents)

Read [COMMON.md](COMMON.md) and then [REVIEW.md](REVIEW.md). Together they are your briefing; this brief adds what is specific to M5. Current rules apply: commit after every successful
reformat-and-build, titles start `M5-R:` with no `Co-Authored-By` line, **no smoke tests, no scratch demonstrations, no liveness**, work only in `isabelle/snapshots` (D45). You did not write this code.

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
   instead of whole files. Also list, per component (SH, RP, FN, delete, removal, restore, SIP), the names of its position type, step relation, guarantee and footprint. Link it from `isabelle/CLAUDE.md`
   and `steps/COMMON.md` (one line each).
4. **Extract duplication** in the per-rule preservation proofs only where a lemma or method clearly shortens several proofs (REVIEW.md item 2), and only if it does not change any statement. Do not
   spend long on this.
5. **Speed.** Report the slowest theories and commands before and after, and rewrite any proof near the 5-second per-command limit in a more structured way (`isabelle/CLAUDE.md`), especially any `auto` over a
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

## The invariants document (D55): part of the milestone review proper, after M5.6 finishes

Write `doc/invariants.md`: the system's safety argument as a sequence of invariants, in plain language, for a reader who was not there when they were found. Cover every `live_set` clause (L1a, L1b, `dropping_containers`/L3, L4,
`live_publications`, `live_delete_listed`, and the others) and every link (`link_*`, `snapshot_links`, `container_links` and their members). For each, give:

1. **Meaning**, in one or two sentences, with the Isabelle definition's name and theory.
2. **What it ties together** (which components' state, which shared objects).
3. **Why it is needed**: which proof or obligation uses it (name the lemma or locale hypothesis it discharges).
4. **What makes it true**: the assumption or modelling choice it depends on (for example: the root commit and the entry update are two steps with the write slot held; A3 and A11; JAVA-6, JAVA-8, JAVA-9, JAVA-10, JAVA-12; creates read the current safe data; restores start on the safe data).
5. **An interleaving that breaks it** if the key condition were removed (a short step-by-step trace using the model's step names), taken from the decision log where one was found (D34 false L3, D52 marker link, D53 stale shard generation).
6. **Where it is likely to change**: which later milestone (M7 ambiguous writes and zombie masters, M9 shard and node failure, M11 takeover, M17 the repository's local view) is likely to weaken or restate it, and why.

Start with a one-page overview of the argument ('why a listed blob is never in use', 'why a snapshot's blobs are never removed under it', 'why the register and the master's view stay in step'), then the list of invariants in dependency order. Use `doc/system-digest.md`, `doc/decisions.md` and `steps/M5-9-report.md` as sources, and the theory index to find definitions. Also add a table at the end mapping each assumption (A3, A9, A11 and the JAVA issues) to the invariants that depend on it. Keep it to what the theories prove: do not claim anything the theories do not state. Commit, and link it from README.md and DESIGN.md.

## Rename the markers to `shard_snapshot_status`, with a common base type (D64; part of the review proper)

The model's `Init_marker snapshot index shard generation`, the set `shard_markers` / `system_markers`, the step `publish_markers` and the links `link_markers`, `link_marker_unique`, `link_markers_init` and `link_shard_blobs` (which mentions markers) are the model's
version of the Java's **`SnapshotsInProgress.ShardSnapshotStatus`** in state `INIT` as seen by the data node (`SnapshotShardsService` reads the status and its `generation` from the cluster state). 'Marker' is not a Java term (CONVENTIONS.md section 1 says names follow the Java). Components must not import each other,
but they may import common base types: both SIP (the entry's per-shard status: `Shard_queued`, `Shard_init generation`, `Shard_success generation`) and the shard snapshotter (the status it has been handed) are the same Java concept, so it belongs in one common theory.

1. **Introduce the common base type.** A small data-level theory (named for what it holds, for example `Shard_Snapshot_Status.thy`, importing only `Identifiers` and the other data-level basics, listed in `ROOT` before both users) with the datatype `shard_snapshot_status`
   whose constructors are the Java's states as far as modelled (`Shard_queued`, `Shard_init generation`, `Shard_success generation`; the failure states come in the fault milestones). Make SIP's per-shard status and the shard snapshotter's handed-over status both use it, replacing SIP's own datatype.
2. **Rename the markers.** `Init_marker s i sh previous` becomes a shard snapshot status handed to the data node: the shared set holds `(snapshot, index, shard)` with a `shard_snapshot_status` (`Shard_init previous`), named in the Java's terms (`shard_snapshot_statuses`, `publish_shard_snapshot_statuses` or similar; choose
   names that read naturally and say in the theory overview that this is the data node's view of the entry's `ShardSnapshotStatus`). Rename the links accordingly (`link_markers` and `link_marker_unique` and `link_markers_init` become `link_shard_snapshot_statuses...`), the `Boundary_Events` constructor (`shard_marker`), the contract texts (`doc/contracts/shard-snapshotter.md`), `TRACEABILITY.md`, the digest and the invariants document.
3. **This must be meaning-preserving**: use a script for the renames, `scripts/compare_statements.py` to show that only the renamed names and the replaced datatype differ, and a full build and the theory index regeneration. If replacing SIP's datatype by the common one would change any statement beyond renaming, do the rename (step 2) and the common theory only
   as far as it is a pure renaming, and write the rest up as a proposal in the report.
4. Add the rule to CONVENTIONS.md section 2 (**components never import components; types shared by two components live in a common base theory**) and say that the monolith's `Init_marker` is not renamed (the monolith is deleted at M6.6).
