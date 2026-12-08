# Working on Isabelle sessions

Use Isabelle2025-2 and the [Isabelle/jEdit MCP server](tools/jedit-mcp/README.md)
for theory development and verification. The server uses jEdit's live buffers
and prover session. A proof edit is visible in jEdit immediately and can be
checked before it is written to disk.

Start with the model's documentation and its `ROOT` file. The `session`
declaration gives the session name and its parent logic. Keep model-specific
options and proof conventions with the model's documentation.

## Connect to the model in jEdit

Use the existing jEdit instance if it has the right session and dependencies.
Keep continuous checking enabled. To start jEdit for a model, set `model_dir`
to the directory containing its `ROOT` and `session` to the session declared
there. Use Isabelle's executable on your PATH or
`/Applications/Isabelle2025-2.app/bin/isabelle` on macOS.

```sh
isabelle jedit -d "$model_dir" -R "$session" \
  -o threads=8 -o parallel_proofs=1 -o quick_and_dirty=false -o skip_proofs=false
```

This loads the session's requirements and leaves its theories available for
editing. Add a `-d` option for each additional dependency directory. Load
models whose sessions have the same name in separate jEdit invocations.
If the MCP tools are unavailable, follow the [plugin setup](tools/jedit-mcp/README.md#build-and-connect)
and check that the running jEdit instance is configured for the model.

## Edit and check a theory

1. Use `list_theories` to see what's open. Use `open_theory` with the absolute
   `.thy` path to open a theory or select its existing buffer. The path must be
   an existing file inside a directory listed in the plugin's `save_roots` file.
2. Call `read_theory` to get the current text and revision, including unsaved
   edits. A read without `limit` returns at most 4000 characters (`truncated`
   and `length` say whether there is more), so for a long theory use `find`, or
   `offset` and `limit`. The revision is in every reply. Send changes with `apply_edit` against that revision. Edit the shared
   buffer through MCP to preserve any edits already in jEdit. If the revision
   conflicts, reread the buffer and recompute the edits. `apply_edit` with
   `check: true` also checks the new revision (step 3) and returns the `check`
   reply with `applied: true`, which saves a round trip.
3. Call `check` for the edited theory's new revision. It waits, and returns
   at the first failing proof or slow step. After a failure it waits for that
   proof to finish and lists every error in it: fix the `primary` error first,
   since the `secondary` ones may be cascades. Errors in later proofs are only
   counted (`later_errors`). Warnings are counted in `warnings` but listed only
   with `warnings: true`; `summary: true`, `diagnostics` and `max_diagnostics`
   shorten the reply. Call it again to continue. Pass an `offset` to
   inspect one proof step within jEdit's checking perspective. Omit it to mark
   the entire theory **Required**, including commands past the visible part of
   the buffer. This leaves the cursor where it is. Keep dependents unmarked
   while iterating. Start checking them only after the whole edited theory
   reports `checked`. An empty diagnostic list while checking is pending
   does not establish success.
4. Start investigating the earliest reported error in the current revision
   as soon as it appears in `check`'s diagnostics, even while later commands
   are still running. For a failed proof step, query `proof_state` with
   `at: "before"` to see its goal and assumptions. Apply the fix and check
   the new revision. Use the command range and `running_ms` in `check`'s
   `running` list to spot slow steps during both individual theory and
   full-session checks. When a step runs for more than 5 seconds, inspect it
   and consider reworking it. At 10 seconds or more, investigate immediately
   and decide whether to revise it. If you abandon an attempt, cancel its
   execution by ID and revise the proof. These thresholds do not apply to
   `datatype` definitions, which can take longer while proving their generated
   theorems.
5. Once the whole theory is checked, use `save_theory` for that revision.
   It writes the theory's existing file. A buffer that has never been saved,
   such as the default Scratch buffer, is refused.
   If it returns `saving`, poll `read_theory` until the same revision is ready
   and clean. Resolve any disk conflict before saving.

Keep proof attempts in the buffer while iterating. Use the
[tool reference](tools/jedit-mcp/README.md#tools) for offset and revision rules.

## Verify the whole session

Once the edited theory reports `checked`, verify the complete session in
jEdit. The quickest way is one bulk call: `check` with `root` set to the
absolute path of the session's `ROOT` (or `paths`, in dependency order). It
reloads each theory from disk, checks them one at a time, and returns one row
per theory with `status`, error and warning counts, the first error and any
slow steps, skipping theories that import a failed one
(`dependency_failed`). Save your edits first, because `reload` discards unsaved
buffer edits (pass `reload: false` to check the buffers instead). The call
blocks other requests, so give `timeout_ms` enough time. By default it returns
at a slow step (`on_slow: stop`) so you can `cancel` it. Fix the first failed
theory, then call it again. Check a failed theory in detail with a single-path
`check` at the row's `revision`.

Without the bulk call: open every theory listed in the target session's
`ROOT`, including theories under subdirectories. For each path, read its
current revision and call `check` without an `offset`. This marks all the
session theories required, including independent theories that the one you
were editing does not import. You can also mark them required in jEdit's
**Theories** panel.

Address errors as they are reported. If you edit an imported theory, check
its affected dependents again once that theory reports `checked`. Before
handing off or committing, confirm every theory reports `checked`, save the
checked revisions, and confirm they are clean.
After full-session checks, call `clear_required_theories` (or pass
`clear_required_after: true` to the bulk call) to return to
perspective-based checking. This clears every Required flag in the shared
jEdit session, including flags set manually.
Use command-line verification with `isabelle build` or
`isabelle process_theories` only when explicitly requested.

## Developing a new theory in wip

Follow the model's conventions for where unfinished theories live. When a
model uses `wip/`, keep unfinished theories there and out of `ROOT`. Open
the new theory through MCP, give it the imports it needs in the current jEdit
session, and use the same edit and check loop. Once it checks, save it, move
it into the model's theory tree, and add it to `ROOT`. Open it at its final
path and verify it and its dependents in jEdit.

## Formatting

Set `theory_file` to a changed theory file or a directory to search recursively.
Pass it to the shared formatter from the repository root. Use `--check` to
report proposed formatting changes without writing them.

```sh
python3 -I isabelle/scripts/format_isabelle.py "$theory_file"
python3 -I isabelle/scripts/format_isabelle.py --check "$theory_file"
```

Run the formatter on saved files. Review the whitespace diff, reload any files
it changed in jEdit with `reload_theory`, and check the resulting revisions
through MCP. If `save_theory` reports `disk_conflict`, decide whether the buffer
or the file is right, then use `reload_theory` or `save_theory` with
`on_conflict`.

## Naming and proof style

- Follow Java names where applicable. Use `snake_case` for terms and `Camel_Case`
  for theories and types. Give proof-only concepts descriptive names and
  document their definitions.
- Use descriptive variables based on their types or roles. Avoid single-character
  variables and Isabelle keywords such as `term` in unquoted binders.
- If `blast` or `auto` loops on a conjunction or a large unfolded definition,
  extract the needed conjunct or split the proof and use explicit facts.
- Append conjuncts when existing proofs refer to them by position. Prefer named
  lemmas where possible.
- Finish with the relevant theories checked in jEdit with proofs enabled.
  Never commit a `sorry`.
