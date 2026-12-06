# Rules for agents working on the `Java/` model

Standing rules for every step. A brief for one step should say "follow `AGENT_RULES.md`" and give only the goal, the
boundaries and anything specific to the step. Read `isabelle/CLAUDE.md` (jEdit MCP workflow, formatter, naming) and `PLAN.md`
(current state, remaining steps) first. `PLAN_recorded_paths.md` is the history: read a step's entry there only if you need
its detail.

## Working in jEdit

* One agent at a time on the jEdit session (one shared instance, one set of theory files).
* Keep the number of document versions low: batch edits. Use `apply_edit` with many edits per call and avoid long sequences of
  small edits to the very large theories (`Copies.thy` is about 400 KB). Prefer edit, then one `check`. Because a model
  change forces many downstream rechecks, develop the whole change in the jEdit buffers (unsaved), or in a copy theory under
  `wip/` outside `ROOT` for heavy new lemmas, and save once the whole session is green.
* Check one theory at a time in dependency order, the edited theory and then its dependents. Mark the whole session
  required only for final verification, then call `clear_required_theories`.
* `read_theory` returns at most 4000 characters unless you pass `limit`, and `open_theory` returns no text unless `include_text` is true. Do not ask for the whole text of huge theories (`Copies`, `Disk`, `Link`): use
  `list_theories` for revisions, `read_theory` with `offset`/`limit`/`find`, or grep the file with Bash and read ranges with the
  Read tool.
* If `check` shows a step running more than 5 s, investigate. At 10 s, rework it: avoid heavy blanket `auto` and `blast`, use explicit
  facts and case splits. `fun` and `datatype` definitions are exempt.
* Do not run `isabelle build`. Do not use `git stash`.

## Hazards

* **A failed lemma does not make dependent theories fail.** jEdit recovers. Before every commit, `check` EVERY theory in `ROOT`
  individually against its current revision and read the diagnostics. Checking only the top-level theories proves nothing.
* A lemma with several goals proved by `by (cases ...) (simp_all ...)` only case-splits the first goal. There is no `all`
  method here. Use a `shows` conjunction or separate lemmas.
* No comments inside record literals (inner syntax).
* No `sorry`, no `quick_and_dirty`, no `oops`. Safety only: no liveness, no smoke tests, no non-vacuity or reachability scratch
  work.
* The tree must be green at every commit. Do not commit a partial model change.

## Statements

If a statement in the brief is false as written, find the right form and say precisely why, in the report and in the doc
comment. Do not silently weaken it. About half of the statements given so far needed changing; this is expected, not a failure.

## Commits

* After each green sub-step, more often at a natural checkpoint. Subject starts with the step id, for example
  `MDP E5c: ...`.
* **No `Co-Authored-By` trailer or any attribution line.** Never push.
* Format the changed theories first: `python3 -I isabelle/scripts/format_isabelle.py <file>` from the repo root, then
  `reload_theory`, then recheck.
* `git add` only the files you changed. Never `git add -A`: the untracked `REPORT_copies_ok.md` and `NOTES_S3_removal.md` (and
  `isabelle/tools/jedit-mcp/TOKEN_EFFICIENCY.md`) are not part of this work.
* Update the doc comments that describe what you changed (`Model`, `Node_State`, `Link`, `Data_Paths`, `Caller_Contract`,
  README) and add the step's final statements to `PLAN_recorded_paths.md` (history) and a line to `PLAN.md`.
* Fidelity to the Java code is a requirement: say in the report where the model diverges.

## Stop rule

Make a serious attempt at the whole step before stopping. Do not stop on a judgement of size alone. If a part still
cannot be finished: do NOT revert uncommitted work. Leave the files as they are, save the diff to the scratchpad directory
named in the brief (for example `.../scratchpad/<step>_wip.patch`), do not commit that part, and report precisely what is
done, what fails (theory, lemma, goal, error text) and what you think would unblock it. Earlier green commits stay. The user
may be able to unblock without repeating your work.

## Report

What changed; the exact definitions and final statements; commit hashes; anything unproved or surprising; divergences from
Java; and the check result per theory (or, if asked to be terse, only failures). The report goes to someone who has not seen
your work: state conclusions, not a log.

## Verification (by the person who launches the agent)

`git log` and `git status`, no trailer, no `sorry` (grep), `format_isabelle.py --check isabelle/cluster-coordination`, empty
stash, then every theory in `ROOT` reloaded from disk and checked individually (terse report: "ALL 27 CHECKED" or only the
failures).
