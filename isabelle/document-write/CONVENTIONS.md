# Document-write model: conventions

Naming, theory layout, fidelity, and the Java-issue workflow. Goals and
milestones: [README.md](README.md). How the model is built: [DESIGN.md](DESIGN.md).

## 1. Naming

- Keep names **close to Java even if long**: `Live_Version_Map`,
  `Local_Checkpoint_Tracker`, `Replication_Operation`,
  `plan_indexing_as_primary`, `has_been_processed_before`.
- Theories and types: `Camel_Case`. Terms: `snake_case`.
- Descriptive binders; avoid single-character variables and Isabelle keywords
  such as `term` in unquoted binders.
- No comments about milestones or build history in theories.

## 2. Theory layout (end-state names)

Create a theory only when its component first has content. Names are fixed now;
refine types in place; never wrap simple/full side by side.

**Shared / infrastructure**

| Theory | Milestone |
| --- | --- |
| `Identifiers` (+ further shared datatype theories as needed) | M1 |
| `Transition_System`, contract / rely-guarantee framework theories | M1 |
| `Cluster_State` | M2 |
| `Lucene` | M3 |

**Subject components** (typically `_*_Contract` / `_Rely` / `_Steps` / `_Guarantees`
when the contract framework lands)

| Theory family | Milestone |
| --- | --- |
| `Local_Checkpoint_Tracker` | M4 |
| `Live_Version_Map` | M5 |
| `Translog` | M6 |
| `Engine_Searcher` | M7 |
| `Primary_Write` | M8 |
| `Replica_Apply` | M9 |
| `Replication_Tracker` | M10 |
| `Replication_Operation` | M11 |
| `Realtime_Get` | M12 |
| `Refresh_Listeners` | M13 |
| `Primary_Promotion` | M14 |
| `Recovery` | M15 |
| `Relocation` | M16 |
| `System_*` | M17+ |

**Shared theories — no duplication.** Common datatypes (`seq_no`, `primary_term`,
ids, operation carriers) live once under foundations / shared modules.
`Cluster_State` and `Lucene` exist once and are imported everywhere.

**No monolith** theory family (temporary or permanent).

## 3. Fidelity

- Subject components: model the Java’s real sequence of effects and atomicity
  boundaries ([DESIGN.md](DESIGN.md) §3). Ghost/history variables are allowed
  where they aid proofs.
- Lucene: only flush, refresh, disk-to-disk copy ([DESIGN.md](DESIGN.md) §2.2).
- Cluster state: linearizable RMW register ([DESIGN.md](DESIGN.md) §2.1); do not
  re-prove consensus.
- Abstractions: comment at the definition and record in the step report /
  TRACEABILITY.
- Pin: read Java with
  `git -C /Users/davidturner/src/elasticsearch-main show <pin>:<path>`
  using the hash in [README.md](README.md) / [JAVA_ISSUES.md](JAVA_ISSUES.md).

## 4. When the Java blocks a proof

1. Establish a real issue (read at the pin; optional small repro later).  
2. Add a `JAVA_ISSUES.md` entry (template there).  
3. Model the **fixed** behaviour; mark `(* FIX JAVA-n *)` where needed.  
4. Report upstream when appropriate.  

Never weaken a headline theorem (T1–T3) to match buggy Java. Milestones are not
blocked by an open candidate entry.

## 5. Proof and process hygiene

- No `sorry`, no `quick_and_dirty`, no `skip_proofs`.  
- Safety only: no smoke tests, non-vacuity demos, or liveness.  
- One component (or one shared object) per milestone.  
- No T1–T3 proofs before system composition (M17).  
- Format with `python3 -I isabelle/scripts/format_isabelle.py` from the repo root;
  build/check per [CLAUDE.md](CLAUDE.md) / [../CLAUDE.md](../CLAUDE.md).  
- Commit after every green build; message starts with the step id (`M0: …`).
