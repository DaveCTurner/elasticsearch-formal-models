# Isabelle/jEdit MCP

This plugin shares the live Isabelle/jEdit buffer and prover session with a
local MCP client. Agent edits appear in jEdit immediately as one undo action per
request. Isabelle checks the unsaved buffer in the existing session. The client
can inspect the same running commands and proof states that jEdit displays.

## Build and connect

Requires Isabelle2025-2 on macOS or Linux, and Python 3 for the stdio adapter.
The build uses the Scala compiler and JDK bundled with Isabelle.

```sh
cd isabelle/tools/jedit-mcp
./build.sh --install
```

Set `ISABELLE` to the executable if it is not on your PATH. On macOS:

```sh
ISABELLE=/Applications/Isabelle2025-2.app/bin/isabelle ./build.sh --install
```

Restart Isabelle/jEdit after installing. Open it with the logic and session
directories you normally use. The plugin publishes its socket address in
`plugins/jedit_mcp.Plugin/endpoint` under the jEdit settings directory. Run
`isabelle getenv -b JEDIT_SETTINGS` to find that directory.

For an MCP client that starts a stdio subprocess, use `python3` as the command
and pass the absolute paths to `stdio.py` and the endpoint file as arguments.
For example, in an MCP configuration that uses TOML:

```toml
[mcp_servers.isabelle]
command = "python3"
args = [
  "/absolute/path/to/isabelle/tools/jedit-mcp/stdio.py",
  "/absolute/path/to/jedit/plugins/jedit_mcp.Plugin/endpoint",
]
```

The adapter forwards MCP messages unchanged over a Unix socket in a private
directory. The client must run as your local user. Give access only to agents you
trust with editing and evaluating Isabelle theory text in your editor session.

`open_theory`, and any other call that opens a theory from disk, accepts only an
existing file inside a directory listed in `save_roots`, next to the endpoint
file. One absolute directory per line. Blank lines and lines starting with `#`
are ignored. The plugin creates the file, with no directories, the first time
it starts. Edit it while jEdit is running; the next call reads it again. A
path whose directory is a symlink is judged by the directory it points to. A
buffer that is already open is still saved and reloaded at its own path.
`save_theory` writes that file. A buffer jEdit has never saved, such as the
default Scratch buffer, is refused instead of opening a save dialog.

## Tools

| Tool | Use |
| --- | --- |
| `list_theories(prefix?, paths_only?)` | List open local theory buffers. `prefix` keeps only the buffers whose path starts with it. With `paths_only: true` the reply is `{paths: [...]}` instead of `{theories: [...]}`, without revision, length, dirty and status. Without them the reply is unchanged. |
| `open_theory(path, include_text?)` | Open or select a theory in jEdit, and wait for its buffer to load. The path must be an existing file inside a directory listed in `save_roots`. The reply has `path`, `revision`, `length`, `dirty` and `status`, and the revision is the one to edit. **The reply no longer includes the text by default**; pass `include_text: true` for the old behaviour, or call `read_theory`. |
| `read_theory(path, offset?, limit?, find?, max_matches?)` | Read the current unsaved text, revision, dirty flag and `length`. `offset` and `limit` read part of the text. **Without `limit` the reply holds at most 4000 UTF-16 units from `offset`** (set the JVM property `jedit_mcp.read_limit` to change this); when there is more, it has `truncated: true` and a `hint`, and `length` is the total. Pass `limit` for more (an explicit `limit` is not capped). `find` returns the offsets and lines where a string occurs, without the text, and the cap does not apply to it. |
| `reload_theory(path)` | Discard the buffer, including unsaved edits, without asking, and reload the file from disk. Use it after the file changed outside jEdit, for example after the formatter. |
| `apply_edit(path, revision, edits? , whole_text?, check?, offset?, slow_ms?, wait_ms?, warnings?, diagnostics?, max_diagnostics?, since_revision?, summary?)` | Change the shared buffer. Each edit is `{start, end, text}`, or `{old_text, new_text}` for the one place where `old_text` occurs. `whole_text` replaces the whole buffer. **With `check: true`** it then checks the new revision in the same call (see "Edit and check in one call" below). Without `check` the reply and behaviour are unchanged, and the check options are ignored. |
| `check(paths \| root, reload?, on_failure?, on_slow?, slow_ms?, timeout_ms?, clear_required_after?)` | **Bulk mode**: check many theories in one call, one at a time in order, with one compact row each, skipping the dependents of a failed theory. Given `paths` or `root` instead of `path` and `revision`. See "Bulk check" below. |
| `check(path, revision, offset?, slow_ms?, wait_ms?, warnings?, diagnostics?, max_diagnostics?, since_revision?, summary?)` | Read diagnostics and running steps, and wait for the outcome (see below). An offset selects the command to check. Omitting it marks the theory **Required** in jEdit so the whole theory is processed. **The default for warnings changed: `diagnostics` no longer lists warnings unless `warnings: true`**; the reply always has the `warnings` count. **With `since_revision`** the reply lists only the diagnostics that are new since that earlier checked revision (see "Incremental diagnostics"); without it nothing changes. See "Diagnostics in `check`" below. |
| `clear_required_theories()` | Clear every loaded theory’s **Required** flag in the shared session. Returns the paths in `cleared`. |
| `proof_state(path, revision, offset, at)` | Read the rendered proof state before or after the selected command. `at` is `before` or `after`. |
| `find_theorems(path, revision, offset, query, limit?, allow_duplicates?)` | Search facts in the live Isabelle context at the given offset, using the same criteria as jEdit's **Find Theorems**. |
| `cancel(path, revision, execution)` | Request cancellation of a running execution reported by `check`. |
| `save_theory(path, revision, on_conflict?)` | Save the selected revision through jEdit to its file. The buffer must already have a file. A buffer that has never been saved is refused. `on_conflict` is `fail` (default), `overwrite` or `reload`. |

Paths are absolute paths to local `.thy` files. Offsets are zero-based UTF-16
code units in the buffer returned by `read_theory`. Replacement ends are
exclusive. All edits in a request use coordinates from its base revision.
Manual changes, undo and reload can invalidate a revision. Read the buffer
again after a `conflict` before constructing another edit.

Edit text may use ASCII symbols such as `\<open>`, which are decoded as the
buffer shows them. An edit by `old_text` is refused if the text is missing or
occurs more than once, so give enough context to make it unique. Edits use LF
line endings.

### Finding facts

Pass `query: "name: add_commute"` to search by fact name, or
`query: "\"_ + _\""` to find facts that contain a matching subexpression.
Criteria can be combined, for example `name: Nat "_ + _"` as the query text.
`limit` controls how many matches Isabelle displays and defaults to its
`find_theorems_limit` option. `allow_duplicates` defaults to `false`.

The query treats `offset` as a virtual caret in the specified open buffer and
uses the state **after** the command jEdit would select there. The real caret
and active buffer stay in place. To look up a newly proved lemma, use the
whitespace after its proof and before the next command. The context includes
unsaved edits in the specified revision.

`ready` includes Isabelle's rendered `output` and a `locations` array for
displayed facts with a source location. Each entry has a qualified `name`
and source `path`, plus one-based `line` and `column` when available. Several
theorems under a single fact name can share one location. The array is empty
when there are no locatable matches.

`pending` means the command or query is still pending;
retry, or use a whole-theory `check` if the command is outside jEdit's checking
perspective. `unavailable` means there is no usable command state. Invalid
Isabelle queries return `error` with the prover's `message`.

### Checking theories

`check` waits for the outcome. It returns as soon as the check is complete
(`checked`, `canceled`, `unavailable`), a step has failed or reported an error,
or a running step has been running for `slow_ms` (default 5000), or when
`wait_ms` (default 20000) has passed. The reply has a `reason`: `failed`,
`slow`, the final status, or `timeout`. After `slow` the step is still running:
inspect it, then wait again or `cancel` it. `wait_ms: 0` looks once and
returns. Other requests on the connection wait while `check` waits, so a slow
step ends the wait early enough to send `cancel`.

### Bulk check

`check` with `paths` (absolute `.thy` paths) or `root` (the absolute path of a
`ROOT` file) instead of `path` and `revision` checks several theories in one
call. Without `paths` or `root` nothing changes: a call with `path` behaves as
described above. `path`, `revision`, `offset` and `since_revision` cannot be
combined with bulk mode, nor can `paths` with `root`. (`wait_ms`, `warnings`,
`diagnostics`, `max_diagnostics` and `summary` are ignored: rows are always
compact.)

Inputs:

- `paths`: the theories, checked in the order given, each once. A theory should
  come after the theories it imports. `root`: the theories of every session in
  the `ROOT` file, read with Isabelle's own `ROOT` parser, in file order. A name
  is looked for relative to the session directory (its `path`) and then in each
  of its `directories`; one with no file gets the row `unavailable`, reason
  `not_found`. `ROOT` lists theories in dependency order, as Isabelle requires.
- `reload` (default `true`): reload each theory from disk before checking it
  (as `reload_theory` does, and opening it if it has no buffer), discarding
  unsaved edits, so that the files as they are on disk are checked. With `false`
  the current buffers are checked, unsaved edits included, and a theory with no
  buffer is opened. Callers pass no revisions. Each row has the `revision` that
  was checked.
- `on_failure`: `continue` (default) goes on with theories that do not depend on
  the failed one; `stop` returns at the first failed theory.
- `on_slow`: `stop` (default) returns as soon as a step has run for `slow_ms`
  (default 5000), with that theory `running`, so that the caller can `cancel`
  the step (the row's `slow` entry has its `execution`; the revision is in the
  row) and call again. `continue` keeps waiting.
- `timeout_ms`: the longest time for the whole call (default 600000).
- `clear_required_after` (default `false`): after the last theory, as
  `clear_required_theories` does (so it clears every Required flag in the shared
  session, including manual ones). The reply then has `cleared_required`, the
  number cleared. It is not done if a theory is still `running`.

Reply: `status` (`checked` if every theory is; `incomplete` if a theory is still
running or the rest was left out for lack of time; otherwise `failed`),
`reason` (`complete`, or what ended the call early: `failed`, `slow`,
`timeout`), `counts` (rows per status), `elapsed_ms` and `theories`, one row
per requested theory in order:

- `path`, `revision`, `status`, `elapsed_ms`.
- `status`: `checked`, `failed`, `running` (the call ended while it ran: a slow
  step or the time was up; `reason` says which), `unavailable` (`reason`:
  `not_found`, `loading`, `conflict` if the buffer changed during the check,
  `checking_unavailable`, or an error message), `canceled` (a step was canceled
  elsewhere), or `skipped`.
- `skipped` has a `reason`: `dependency_failed` (with `dependency`, the
  imported theory that was not `checked`), `stopped` (after `on_failure: stop`
  or `on_slow: stop`) or `timeout`. A skipped theory is reloaded (with
  `reload: true`) so that its header can be read, but it is not checked, has no
  `revision` in its row, and is never marked required.
- `errors` and `warnings` are counts only. Warnings are never listed.
  `first_error` has the `message`, the `command`, and its `start`, `end` and
  `line`: the first error of the failing proof, as `check`'s `first_error`.
  `slow` lists the steps that ran for at least `slow_ms`, with `command`,
  `start`, `end`, `line` and `duration_ms` (the longest seen), and an
  `execution` for those still running.
- No theory text and no diagnostics list. To see a failed theory in full, call
  `check` with its `path` and the row's `revision`.

How it runs:

- **One theory at a time.** A theory is reloaded, marked Required and waited on
  to the end, as `check` without an offset does, before the next is touched, so
  at most one theory is newly required at a time (a theory later in the list
  that imports earlier ones needs them anyway). After a failure with
  `on_failure: continue` the wait goes on until the steps of the theory have
  ended, so that the counts are complete and nothing of it is still running
  when the next starts. With `on_failure: stop` the call returns once the
  failing proof has finished, as `check` does, and the rest of that theory may
  still be running. Finished theories stay Required, as after single checks;
  `clear_required_theories` or `clear_required_after` removes the flags. The plugin does not un-require a
  theory itself: `clear_required_theories` clears every flag in the shared
  session, and clearing one flag gains nothing, since results of finished
  commands are kept and a dependent keeps its imports processed.
- **The import relation** comes from the header of each theory. After a theory
  is reloaded, its header is read from the buffer text with
  `PIDE.resources.check_thy`, the function that Isabelle/jEdit itself uses to
  read a theory header and resolve its `imports`. The resolved import names are
  file paths (`Document.Node.Name.node`), which are compared with the requested
  paths. This was chosen over the prover's version nodes because it needs no
  snapshot (which can be out of date just after a reload) and works for a
  theory that has not been checked yet, and over parsing `imports` text
  because relative and quoted imports then resolve exactly as in the prover.
  Limits: only imports of listed theories matter, and only direct ones, but a
  skipped theory also holds back its own dependents, so chains are covered. A
  listed theory that is reached only through an unlisted theory that imports a
  failed one is checked and will report cascade errors. A buffer with no document
  model yet, or a text with a bad header, is treated as having no imports.
  Any theory that is not `checked` (failed, canceled, unavailable) holds back
  its dependents.
- **Revisions.** A reload (and the load of a new buffer) changes the buffer
  revision, so the revision is read after the load has finished and is used for
  the check of that theory. If the plugin's disk watcher reloads the buffer
  again meanwhile (the file changed again within about 250 ms), the check
  sees `conflict`; with `reload: true` the revision is read again and the check
  continues, up to three times. A buffer changed by someone else during the check
  gives `unavailable`, reason `conflict`.
- **Blocking.** Other requests on the connection wait while a bulk call runs,
  exactly as for `check`, so give `timeout_ms` enough for the whole list. The
  call returns early, in time to `cancel`, on a slow step (`on_slow: stop`), at
  the first failure (`on_failure: stop`) or when `timeout_ms` is up. At the
  timeout the theory being checked is `running`, and those not yet reached
  are `skipped` with reason `timeout`. Rows already returned stay valid.

Heap: because only one theory is waited on at a time and nothing is required in
advance, a bulk call does not mark a whole session required at once.

### Edit and check in one call

`apply_edit` with `check: true` applies the edits and then runs `check` on the
new revision, with the same options (`offset`, `slow_ms`, `wait_ms`, `warnings`,
`diagnostics`, `max_diagnostics`, `since_revision`, `summary`). `offset`, if given, is in the
buffer after the edit. The reply is the `check` reply, with the new `revision`,
plus `applied: true`; it has no separate apply part. If the revision conflicts
(or the buffer is still loading) nothing is edited and the reply is the one
`apply_edit` gives today, without `applied`. Invalid check options are refused
before the buffer is changed. If the edit itself is refused (for example
`old_text` is missing) the error is the same as without `check`. The check
blocks other requests while it waits, as `check` does.

### Diagnostics in `check`

Errors cascade, so `check` reports the first failing top-level proof (the
`lemma`, `theorem` and so on with its steps) and counts the rest.

- The reply always has `errors` and `warnings` (counts over the checked steps),
  `later_errors` (errors outside the failing proof) and `proof_unfinished`
  (steps of the failing proof that are still to finish).
- `diagnostics` lists the errors of the failing proof, in document order. The
  first has `role: "primary"`: fix it first. The others are `secondary` and may
  be cascades of it. Each entry has `proof`, the command and range of the
  enclosing top-level goal command (absent for a command outside a proof).
  Errors from later proofs are not listed. An error outside any proof is its own
  group.
- Determinism: after the first error the wait goes on while any step of the
  failing proof is still running or queued (`proof_unfinished` above 0), so the
  list does not depend on timing. This is bounded by `wait_ms` and ended early
  by a slow step, as before; the reason is then `slow`, or `failed` when
  `wait_ms` is over, and `proof_unfinished` says that the list may be partial.
  Warnings never end a wait.
- `warnings` (default `false`, **changed**: warnings were always listed
  before): also list the warnings, from the failing proof, or from the whole
  selection when there is no error. They are listed in document order with the
  errors, without a `role`.
- `diagnostics`: `all` (default: errors, plus warnings if `warnings`),
  `errors_only` (never warnings) or `none` (no list; counts and `status`
  remain).
- `max_diagnostics`: list at most this many. The reply then has `truncated` and
  `total_diagnostics` (how many would be listed without the cap).
- `summary: true`: no `diagnostics` list and no warnings. The reply has the
  counts, `first_error` and `proof_errors` (the other errors of its proof,
  capped by `max_diagnostics`), and `running` holds only the slow steps (the
  ones to inspect or `cancel`) with `running_steps` giving the number of
  running steps.

### Incremental diagnostics (`since_revision`)

`since_revision` is an earlier revision of the same buffer, typically the one
before an edit. The reply then leaves out the diagnostics that were already
present, unchanged, at that revision, so a re-check after a small edit shows
only what changed. Without it the reply is exactly as before.

- What the server remembers: for each tracked buffer, the diagnostics (all
  errors and warnings, whatever `warnings`, `diagnostics` or `summary` asked
  for) seen by the latest whole-theory look at each of the last 5 revisions. A
  look with `offset` is not remembered, because it sees one command only. A
  revision that was never checked, is older than the last 5 checked ones, or
  belongs to a buffer that was closed has no baseline. A reload changes the
  revision but earlier revisions stay remembered, though what a reload loaded
  from disk usually differs from them.
- What "unchanged" means: the same severity, the same message text, and the
  same enclosing proof, where the proof is identified by the source text of its
  top-level goal command (`lemma ...`), or by the command's own text for a
  diagnostic outside a proof. Offsets are not used, because an edit shifts them.
  Editing a lemma's statement makes all its diagnostics new; editing inside its
  proof does not, so an error whose message is the same as before in the same
  proof counts as unchanged even if the step moved or was rewritten. Messages
  usually quote the failing goal or method, which limits this. If a message
  occurs twice now and once at the baseline, one is reported as new.
- The reply has `since_revision` and `baseline`: `available`; `unknown` (no
  baseline remembered, so everything is listed, as without `since_revision`);
  or `current` (the revision is the one being checked, which is no baseline, so
  everything is listed). With a baseline it has `omitted_unchanged`, the
  `errors` and `warnings` left out. Warnings are counted there even if
  `warnings` is false and they would not have been listed anyway.
- Counts (`errors`, `warnings`, `later_errors`) still describe the whole
  current state. The failing proof, `primary` and `secondary`, `max_diagnostics`
  and `summary` apply to what is left after filtering, so the failing proof is
  the one with the first error that is not unchanged. `later_errors` counts
  every error outside that proof, including unchanged ones. An error that was
  not at the baseline is always listed (unless `diagnostics` is `none` or a cap
  applies).
- Waiting is not affected: `status`, `reason` and the wait for the failing proof
  to finish use the full counts. A theory whose only errors are unchanged still
  has `status: "failed"` and `reason: "failed"`, with an empty `diagnostics`
  and `omitted_unchanged.errors` above 0; check `errors`, not the list, to see
  that it did not pass. (With no new error, `proof_unfinished` refers to the
  proof of the first unchanged error.)
- `apply_edit` with `check: true` takes `since_revision` too, but there is no
  default. Pass the revision you gave to `apply_edit` (the one before the edit)
  to get only what the edit changed; that revision must have been checked as a
  whole theory before, or the baseline is `unknown`.

With `offset`, only the selected command is looked at, so the failing proof is
the part of it that the command covers.

The plugin makes jEdit reload theory files that change on disk without asking.
It turns on jEdit's automatic reload, turns off its reload dialog, and every
250 ms reloads any open theory buffer whose file has a new modification time
that has stopped changing, including a buffer with unsaved edits, which are
discarded. jEdit itself would ask in that case, and always asks about a deleted
file. A reload changes the buffer's revision, so an edit or save based on the
earlier revision gets `conflict`.

Saving is asynchronous. Isabelle/jEdit continuous checking must be on.
An offset query follows jEdit's current checking perspective. Use a whole-theory
check to process a command outside that perspective. After a batch of
whole-theory checks, use `clear_required_theories` to restore normal
perspective-based checking. This clears manual Required flags too, including
for theories without open buffers. Theories needed by the current perspective
or by other active jEdit features can still be checked. The `running` list
includes source ranges, elapsed time since the plugin observed execution and a
`slow` flag. The default threshold is 5000 ms. A long runtime can indicate a
stuck tactic. Cancellation is explicit and affects the shared run.

A proof-state request can return `pending` if the command or the state query
is still being processed. It returns `unavailable` when there is no proof state
at that boundary. Before a failing tactic, ask for `at: "before"` to see
the goal it received.

The `saving` status means jEdit started the write. Poll `read_theory` until
the same revision is ready and clean to confirm it. A buffer jEdit has never
saved is refused, so `save_theory` does not open a save dialog. The plugin checks jEdit's
view of external file changes before starting a save and reports
`disk_conflict` when it detects one, unless `on_conflict` says what to do. With
`overwrite` the buffer is written over the file. With `reload` the buffer,
including unsaved edits, is discarded and the file is read, and the status is
`reloading` until `read_theory` shows the new text. The usual jEdit save
settings apply.

The stdio server supports MCP initialization, ping, tool discovery and tool
calls through protocol revision 2025-11-25, with negotiation for older clients.

## Smoke test

With the plugin running in an Isabelle/jEdit HOL session, run the following
command against its endpoint. It uses a temporary theory and tests discovery,
diagnostics, the preceding proof state, position-dependent fact search, unsaved
edits, stale revision handling, slow-step reporting, cancellation, saving and bulk check (a small session of
three theories in a temporary directory, one failing, one importing it, one
independent, and a slow one).

```sh
python3 smoke_test.py /absolute/path/to/jedit/plugins/jedit_mcp.Plugin/endpoint
```

In a dedicated test session, add `--test-clear-required` to exercise clearing
the Required flags. This option clears existing Required flags for the whole
session.
