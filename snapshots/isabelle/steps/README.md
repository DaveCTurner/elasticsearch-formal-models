# Step briefs

Each step of the milestones in [../README.md](../README.md) section 6 is done by one agent with a
fresh context, so that proofs and Java reading do not crowd each other out. An agent's briefing is
[COMMON.md](COMMON.md) plus its own brief. When it finishes it writes `<id>-report.md` and commits.
The next brief is written after reading the previous report, because later steps depend on the
names and invariants earlier ones chose.

| Step | Brief | What | Status |
| --- | --- | --- | --- |
| M0 | [M0.md](M0.md) | Setup: pinned commit, `ROOT`, first Java reading | done (cfd7ef4) |
| M1.1 | [M1-1.md](M1-1.md) | Identifiers, transition system, blob container, `intact` | todo |
| M1.2 | [M1-2.md](M1-2.md) | Root protocol alone, `repository_never_corrupted` for an empty repository | done (4a0acd6) |
| M1.3 | [M1-3.md](M1-3.md) | Shard snapshot and finalize as in-flight records | done (e0fb811) |
| M1.4 | [M1-4.md](M1-4.md) | Restore, `restorable`, the three M1 theorems | todo |

Status values: todo, running, done (with commit hash), blocked (see `<id>-notes.md`).
