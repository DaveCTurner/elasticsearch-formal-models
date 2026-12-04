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

## Tools

| Tool | Use |
| --- | --- |
| `list_theories` | List open local theory buffers. |
| `open_theory(path)` | Open or select a theory in jEdit. If its buffer is busy, retry with `read_theory`. |
| `read_theory(path)` | Read the current unsaved text, revision and dirty flag. |
| `apply_edit(path, revision, edits)` | Replace ranges in the shared buffer. Each edit has `start`, `end` and `text`. |
| `check(path, revision, offset?, slow_ms?)` | Read diagnostics and running steps. An offset selects the command to check. Omitting it marks the theory **Required** in jEdit so the whole theory is processed. |
| `clear_required_theories()` | Clear every loaded theory’s **Required** flag in the shared session. Returns the paths in `cleared`. |
| `proof_state(path, revision, offset, at)` | Read the rendered proof state before or after the selected command. `at` is `before` or `after`. |
| `cancel(path, revision, execution)` | Request cancellation of a running execution reported by `check`. |
| `save_theory(path, revision)` | Save the selected revision through jEdit to its original path. |

Paths are absolute paths to local `.thy` files. Offsets are zero-based UTF-16
code units in the buffer returned by `read_theory`. Replacement ends are
exclusive. All edits in a request use coordinates from its base revision.
Manual changes, undo and reload can invalidate a revision. Read the buffer
again after a `conflict` before constructing another edit.

Checking and saving are asynchronous. Poll `check` until it reports a terminal
status for the requested scope. Isabelle/jEdit continuous checking must be on.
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
the same revision is ready and clean to confirm it. The plugin checks jEdit's
view of external file changes before starting a save and reports
`disk_conflict` when it detects one. The usual jEdit save settings apply.

The stdio server supports MCP initialization, ping, tool discovery and tool
calls through protocol revision 2025-11-25, with negotiation for older clients.

## Smoke test

With the plugin running in an Isabelle/jEdit HOL session, run the following
command against its endpoint. It uses a temporary theory and tests discovery,
diagnostics, the preceding proof state, unsaved edits, stale revision handling,
slow-step reporting, cancellation and saving.

```sh
python3 smoke_test.py /absolute/path/to/jedit/plugins/jedit_mcp.Plugin/endpoint
```

In a dedicated test session, add `--test-clear-required` to exercise clearing
the Required flags. This option clears existing Required flags for the whole
session.
