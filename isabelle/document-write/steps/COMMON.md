# Instructions common to every step agent

You are one step of the plan in `isabelle/document-write/README.md`. Fresh
context: this file and your brief (`steps/<id>.md`) are the briefing, plus the
docs they name. Do only your step.

## Read first

1. Your brief `steps/<id>.md`.  
2. [CLAUDE.md](../CLAUDE.md) and [../CLAUDE.md](../../CLAUDE.md).  
3. [README.md](../README.md) §§1–6 and your milestone.  
4. [DESIGN.md](../DESIGN.md) §§1–3 plus sections your brief names.  
5. [CONVENTIONS.md](../CONVENTIONS.md) §§1–2.  
6. Earlier `steps/*-report.md` and [M0-java-notes.md](M0-java-notes.md).

## Ground rules

- **Scope.** Edit only under `isabelle/document-write/` unless the brief says
  otherwise. Elasticsearch at `/Users/davidturner/src/elasticsearch-main` is
  **read-only**; use the pin in README.  
- **No `sorry` / `quick_and_dirty` / `skip_proofs`.**  
- **One component per milestone**; no monolith; no T1–T3 before M17.  
- **Design rules** in DESIGN/CONVENTIONS apply (Java-close names, shared types,
  Lucene abstract, Cluster_State RMW, faithful subjects).  
- **Fidelity.** Real Java effect order and atomicity; abstract with a comment +
  TRACEABILITY/report note; JAVA_ISSUES candidates when safety is threatened.  
- **Safety only** — no smoke tests, non-vacuity demos, or liveness.  
- **WIP:** unfinished proofs in-tree but not in `ROOT`, or on a `*-wip` branch;
  never scratch sessions.  
- **Format, build, commit** after every green build; message starts with step id
  (`M3.1: …`, `M0: …`). Final commit includes `steps/<id>-report.md` (≤60 lines).

## Hand-back

≤200 words to the orchestrator: built / blockers / next brief needs.
