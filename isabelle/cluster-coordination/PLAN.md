# Remaining work on the `Java/` model

Read `isabelle/CLAUDE.md` and `AGENT_RULES.md` first. `README.md` describes the model and its invariants as they are now; the
history of how it got here is in git. This file lists only what is still to do, and why.

## Status

The refinement-proof effort is complete. The Java-level model (`Java/Model.thy` and the theories below it) follows Java: startup
does not write the loaded state atomically, a coordinating-only node does not write the loaded state until its first commit, the
only ghost data is `paths_recorded`, and the proofs are safety-only. All 27 `ROOT` theories check with no `sorry`.

## Cleanups not yet done

* **Split `Copies.thy`** (about 490 KB, 7,600 commands) into theories by invariant family. Every change to the model forces a
  recheck of the whole file, which takes minutes and has filled jEdit's heap, and every new agent pays to read it. The split is
  mechanical. The `copies_state` and `copies_state_bounds` locales are the natural seams.
* **Fold the first clause of `pending_shape_ok`** (a write is pending at a node that is not running iff it is a start) into
  `writer_target_at`, then delete `pending_shape_ok`. Its clause about the first commit of a coordinating-only node is derivable
  from `coord_call_cases`, but its target clause (a starting node has a pending target with the term and position of its memory)
  is still needed, so check what remains before deleting. It touches about 10 sites in `Refinement`, `Persisted_State` and `Copies`.
* **Remove the `linked` clause** that a running master's persisted state equals `persisted_state_of memory`. It has been trivially
  true since masters started reading their memory, but `linkedD(5)` still uses it in about ten theories (`Link`, `Copies`,
  `Refinement`, `Persisted_State`, `Safety`, `Service` and the simulation theories).
* **Renames.** The lemma `persisted_link_depends_on_disk` and the theory `Simulation/Disk` (suggested `Simulation/Persistence`)
  still say "disk", but the model's word for an indivisible state is "persisted state" (the Java concept for what one path holds
  is `OnDiskState`). The quantity `node_guarantee_state` ("what the recorded paths guarantee a restart") may deserve a better name.
* **Inspect the warnings** in `Data_Paths` (a Metis fallback in `guarantee_state_const`), `Publish_Request` (2),
  `Linearizability` (1) and `Service` (a fixed type variable at about line 1680). They were not compared against an earlier
  commit.

## Tooling

* **jEdit MCP plugin** (`isabelle/tools/jedit-mcp`): `reloadBuffer` and `save_theory` call `Buffer.load` and `Buffer.save`
  without checking `isPerformingIO`. If a save or reload overlaps another operation on the same buffer, jEdit opens a modal
  dialog (it does not support multiple I/O operations on one buffer), the GUI thread blocks, and every MCP call hangs without a
  timeout. Fix: wait for an idle buffer or return a `busy` status, never reach a path that can open a dialog, and put a timeout on
  `GUI_Thread.now`.
* **Plugin tests and measurements.** The smoke tests in `isabelle/tools/jedit-mcp/smoke_test.py` have never been run against a
  live jEdit, and the reply sizes of `open_theory`, `check` with warnings and a full bulk `check` on a large theory were never
  measured (the token-efficiency changes, TE1 to TE7, were made without that measurement).

## Facts about the process

* Statements in a brief were wrong about half the time (stale ties, equal term and position, covering states, all-copies bounds,
  pair-only guarantees, frame lemmas that stop holding when a field is derived). Each time the agent found the true form.
* jEdit's heap filled when the prover saturated the CPU with many theories required at once, and once the prover ran for hours
  on a step that was no longer needed: cancel it or restart rather than wait.
