# Making the jEdit MCP server more token-efficient

Ideas for changes to the tools in `isabelle/tools/jedit-mcp` (see `README.md` for the current tool list). They come from a
long session in which agents developed and verified proofs in `isabelle/cluster-coordination` through this server. Items 1 to 7 are now
implemented (see the Status line of each). The notes were written from the README and from the replies seen in that session. Only the
description of `check` and `checkReason` in item 3 was read from `src/Plugin.scala`; check the source before relying on any
other claim about current behaviour. A "(seen)" mark means it was
observed in a real reply.

## Why it matters

A full verification of the session (27 theories) took an agent about 58 tool calls (a `reload_theory` and a `check` for each
theory, with extra calls for long checks) and more than 50k tokens, because each round trip re-reads the conversation.
Some replies are also very large: the text of a big theory (`Copies.thy` is about 400 KB) is far bigger than anything an agent
needs, and agents edit by `old_text` or offsets so they rarely need the text at all.

## Proposed changes, in priority order

### 1. `open_theory` should not return the text by default (seen)

Status: implemented (commit TE1).

`open_theory` returns the whole text of the buffer, as well as the revision. For `Quorum.thy` (2 KB) this was harmless, but
for the large theories it is huge. Add an `include_text` parameter, default `false`, so the reply is `path`, `revision`,
`length`, `dirty` and `status`. Keep `include_text: true` for the old behaviour. Update the README, which says "The revision
in the reply is the one to edit".

### 2. A bulk mode for `check`

Status: implemented (commit TE2: `check` with `paths` or `root`; `Bulk.scala` holds the pure parts).

Replace the loop "reload theory, check theory" run once per theory by a single call. This is a mode of the existing `check`
tool, not a new tool: a single-path call must behave exactly as it does today.

- Input: `paths` (an ordered list of theory paths) in place of `path` and `revision`; or `root`, the path of a `ROOT` file (read
  its `theories` list and resolve the paths relative to the `ROOT` directory; optional convenience, since an agent can also read
  `ROOT` itself). Further parameters:
  - `reload` (default `true` in bulk mode, `false` for a single path): discard each buffer and reload it from disk, as
    `reload_theory` does, so the check is of the files as they are on disk. The server takes the revision from the reload (or,
    with `reload: false`, looks up each buffer's current revision), so callers do not pass revisions in bulk mode.
  - `on_failure` and `on_slow`, each `continue` or `stop` (defaults: `continue` on failure, `stop` on slow so the caller can
    inspect and `cancel`), plus `slow_ms`, a per-theory limit, and a total `timeout_ms`. With `continue`, skip theories that
    import a failed theory and report them as `skipped` with a reason (`dependency_failed`), since checking them would only
    produce cascade errors and use time and heap. Only theories independent of the failure are checked. (Not yet checked in
    the source: where a bulk call would get the import relation, perhaps from the document model's node dependencies, or from
    the `imports` of each theory.)
  - `clear_required_after` (optional, default `false`): the equivalent of `clear_required_theories` after the last theory.
- Behaviour: one theory at a time, in the given order, check the whole theory to completion, as `check` without an offset does.
  Do not mark every theory required at once. Heap pressure was seen with large sessions and many required theories, and a
  theory later in the list may depend on earlier ones, so sequential checking is also the natural order.
- Output: the compact `check` reply of item 3, one row per theory: `path`, `revision`, `status` (`checked`, `failed`, `running`,
  `unavailable`, `skipped` after a stop), `errors` (count), `first_error` (message, command offset and range), `warnings`
  (count only), `slow` (steps over the threshold, with offset and duration). No theory text.
- Blocking: the README says other requests wait while `check` waits. A bulk call can block for minutes, so it needs the total
  timeout, and a way to see progress or cancel (for example `on_slow: stop`, which returns with the running step so the
  caller can send `cancel`).

This reduces a full verification to one call.

### 3. A compact mode for `check`

Status: implemented (commit TE3, including the first-failing-proof reporting).

`check` replies carry the diagnostics for the whole theory. In this model nearly every theory carries the same duplicate
rule or intro warnings, and they are repeated on every check.

- `warnings` (default `false`): include warnings in `diagnostics`. This changes today's behaviour, which always includes
  them. The reply always carries a `warnings` count, so an agent can see that some exist and ask for them. Warnings never end
  a wait, as today.
- `diagnostics`: `all` (default: errors, plus warnings only when `warnings` is true), `errors_only` or `none`.
- `max_diagnostics`: a cap, with a `truncated` flag and the total count.
- Optionally `summary: true`: counts of errors, warnings and running steps and the first error only.

#### Which errors to report: the first failing proof, all of it

How `check` behaves today (read from `Plugin.scala`, `check` and `checkReason`): the first error only *ends the wait*. It
does not filter the reply. `diagnostics` holds every error and warning from every command in the snapshot at that moment
(all commands when no `offset` is given). Because commands run in parallel, the errors present when the wait ends depend on
timing: other steps of the same proof may still be running and are not yet reported. So the reply is nondeterministic.

Desired behaviour: stop at the first failing proof, but report every error in that proof.

- Stopping at the first failure is right, because errors cascade. A failed `lemma` makes later uses of it fail with
  "undefined fact", and those errors are noise. Keep this.
- Errors inside one structured proof are often independent (two `by` steps failing in different `have`s), so reporting them
  all saves round trips.
- Within a proof, later errors can still be cascades (a failed `obtain` or `fix` leaves later steps without a variable).
  Mark the first error in document order `primary` and the others in the same proof `secondary`, and tell agents to fix the
  primary one first.
- Make the set deterministic. Before returning `failed`, keep waiting (bounded, and ended early by the `slow` rule) while any
  step in the failing proof's range is still running.
- Group diagnostics by proof. A diagnostic belongs to one `Command`, which is a single proof step, so nothing records the
  enclosing lemma. Walk `steps()` in order, track the last top-level goal command (by keyword kind), and add a `proof` field
  (its command name and range) to each diagnostic. Report errors from later proofs separately, or only as a count, since they
  are more likely to be cascades.
- In `summary` mode, replace "the first error only" by the first error plus `proof_errors` (the rest of its proof), capped by
  `max_diagnostics`.

The failing proof must be chosen before any filtering or cap: it is the proof of the first error among all diagnostics (after
`since_revision` filtering, item 7), and only then are `errors_only`, `warnings` and `max_diagnostics` applied to what that proof
holds. Applying them first would pick the wrong proof, or none. So the filter and the cap are not one-line changes at the
diagnostics construction; the choice of the failing proof comes first (see `Proofs.plan`).

### 4. Bounded defaults for `read_theory`

Status: implemented (commit TE4).

`read_theory` already has `offset`, `limit`, `find` and `max_matches`. An agent that omits `limit` gets the whole buffer. Cap
the default read at a few thousand characters (configurable) and return `truncated: true` and the total `length`, with a hint to
use `find` or `offset`/`limit`. Keep `limit` as the way to ask for more.

### 5. `apply_edit` can check

Status: implemented (commit TE5).

Add an optional `check: true` (with `slow_ms`, `wait_ms`) to `apply_edit`. It applies the edits and then checks the new
revision (whole theory, or, if an `offset` is given, that command) in the same call and returns the new revision with the
compact diagnostics from item 3. This removes a round trip from every edit-then-check step. Refuse (as today) if the
revision conflicts.

### 6. A filter on `list_theories`

Status: implemented (commit TE6).

`list_theories` returns every open local buffer, including scratch files (about 35 entries in the session). Add an optional
`prefix` (path prefix) and `paths_only` flag.

### 7. Incremental diagnostics

Status: implemented (commit TE7).

Add `since_revision` to `check`. The reply then omits diagnostics that were already present, unchanged, at that earlier
revision, so a re-check after a small edit returns only what changed.

## Status of verification

The smoke tests for all items (`smoke_test.py`) were written but have never been run against a live jEdit, and the reply sizes
before and after (an acceptance criterion below) were not measured. Only the pure parts (`Proofs`, `Incremental`, `Bulk`) were run,
as assertion scripts compiled outside the repo, and `test_stdio.py` passes.

## Acceptance criteria

- Each change is covered by a test in `test_stdio.py` or `smoke_test.py` (look at how existing tools are tested), and the
  README tool table is updated.
- Existing calls keep working: defaults must preserve today's behaviour, except where this document says a default changes
  (item 1 `include_text`, item 3 `warnings` defaulting to `false`, and item 4 the read cap), and those three must be called
  out in the README.
- Bulk `check` has a test against a small session (two or three theories) with one failing theory, one that depends on it,
  and a test that a single-path `check` reply is unchanged.
- Report sizes before and after for these replies on a large theory: `open_theory`, `check` with warnings, and one full
  bulk `check`.

## Notes for the implementer

- The plugin makes jEdit reload files that change on disk within about 250 ms, discarding unsaved edits, and a reload changes
  the buffer's revision (see the README). bulk `check` with `reload: true` must handle revisions correctly.
- Keep the long-running `check` behaviour: other requests on the connection wait while `check` waits, so a slow step must still
  end the wait in time for a `cancel`. A bulk `check` that blocks for minutes needs the same care (a total timeout, and
  a way to see progress or cancel).
- A heavy session can exhaust jEdit's JVM heap (`-Xmx4g`, ZGC) when many theories are required at once with CPU also
  saturated; this is a reason to check one theory at a time in bulk mode.
