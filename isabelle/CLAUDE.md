# Working on the Isabelle theories

Use Isabelle2025-2. The commands below use `isabelle` on `PATH`. On macOS the
executable is `/Applications/Isabelle2025-2.app/bin/isabelle`.

Edit the theories in place. Each model has its own `ROOT` file. From the repository
root, build the model you are working on, for example:

```sh
isabelle build -D isabelle/transport-protocol -o quick_and_dirty=false
```

`cluster-coordination` and `cluster-coordination-everything` both declare the session
`Zen_With_Terms`. Load their session directories separately.

## Naming and proof style

- Follow Java names where applicable. Use `snake_case` for terms and `Camel_Case` for
  theories and types. Give proof-only concepts descriptive names and document their definitions.
- Use descriptive variables based on their types or roles. Avoid single-character variables
  and Isabelle keywords such as `term` in unquoted binders.
- If `blast` or `auto` loops on a conjunction or a large unfolded definition, extract
  the needed conjunct or split the proof and use explicit facts.
- Append conjuncts when existing proofs refer to them by position. Prefer named lemmas where possible.
- Finish with a successful build with `quick_and_dirty=false` and proofs enabled. Never commit a `sorry`.
- Keep forced rebuilds of an entire session tree separate from short timeout experiments.
  A forced build with a short timeout can invalidate the HOL heaps.

## Checking one theory

Run from the model directory. Use the session-qualified theory name and a short
timeout to locate slow proof steps. For example, in `cluster-coordination/`:

```sh
isabelle process_theories -d . -l HOL-Library \
  -o threads=1 -o timeout=5 -o parallel_proofs=0 \
  Zen_With_Terms.Invariants
```

Only the named theory and its dependencies are processed. Single-threaded checking
makes it easier to find the failing command and line in the output. Use `-O` when
you need all messages, including those from imports. If a timeout has no location,
split the suspect proof into smaller steps. Let the current check finish before
starting another. If you need to stop a stale Poly/ML process, stop only your own.

## Formatting

From the repository root, pass theory files or model directories to the shared
formatter. Directories are searched recursively. Use `--check` to report changes
without writing them.

```sh
python3 -I isabelle/scripts/format_isabelle.py isabelle/cluster-coordination
python3 -I isabelle/scripts/format_isabelle.py --check isabelle/snapshots/*.thy
```

The formatter only changes whitespace. Review the diff and build after formatting.

## Cluster coordination working model

From `isabelle/cluster-coordination`:

```sh
python3 -I ../scripts/format_isabelle.py .
isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .
```

For `node_linkD`, append new conjuncts so existing positional references such as
`node_linkD(10)` still refer to the same facts. Splitting a link proof into
`persisted_link` and `transient_link` can help keep automation bounded.

## Snapshot model

Start with the [plan](snapshots/README.md), [design](snapshots/DESIGN.md) and
[conventions](snapshots/CONVENTIONS.md). Treat Elasticsearch source as read-only
when modelling. Keep milestone history out of theory names and comments.

Run these commands from `isabelle/snapshots` before committing:

```sh
python3 -I ../scripts/format_isabelle.py *.thy
isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .
```

The `-b` option writes the Snapshots heap for the fast loop below. If you need a
fresh check, rebuild the Snapshots session only. Use Nitpick and Quickcheck when
you suspect a goal is false. The state record often falls outside their supported fragment.

The [theory index](snapshots/doc/theory-index.md) and `doc/index/<Theory>.txt`
give source line ranges. Search with `rg NAME doc/index`. Use
`scripts/make_theory_index.py --build` to refresh them as described in
[steps/COMMON.md](snapshots/steps/COMMON.md). For the `System_*` theories, start
with the [system digest](snapshots/doc/system-digest.md).

### The fast loop for a new theory (about 8 seconds): `process_theories` on top of the built heap

Do not rebuild the whole session to check a new theory. Build the session once (see above), then check the new theory against its heap, in a directory that is NOT listed in `ROOT`
(use `wip/`), importing the session's theories with the `Snapshots.` prefix. Use ONE thread here, so that a looping command is the last thing in the log and you can see which command it is:

```sh
timeout 300 /Applications/Isabelle2025-2.app/bin/isabelle process_theories \
  -d . -D wip -l Snapshots \
  -o threads=1 -o parallel_proofs=0 -o timeout=300 -o quick_and_dirty=false \
  -O Wip_Theory 2>&1 | tail -60
```

- `theory Wip_Theory imports "Snapshots.System_Closure" begin ... end` (the heap supplies every theory of `Snapshots`, so only the new theory is checked: about 1 second plus about 7 seconds to load
  the heap). Name several theories on the command line if they import each other. Do not filter the output hard (`tail`, not a narrow `grep`): a looping command shows as a missing `Finished`.
- Why the `-b`: `isabelle build -b` writes the session's heap image (about 78 MB), which `process_theories -l Snapshots` loads. Without `-b` there is no heap and `process_theories` builds one (printing
  `Building Snapshots`, 2.5 minutes at one thread). `threads`, `parallel_proofs` and `timeout` may differ freely between `build` and `process_theories`; none of them causes a rebuild (measured, D62).
  If `process_theories` prints `Building Snapshots`, the heap is missing or stale: let it finish, or run the build command above first.
- The heap does not exist while a full build is running (Isabelle removes it at the start), so do not run this concurrently with a build.
- If the full build times out, it does not say which command looped: rerun the failing theory with the command above (one thread) and read the end of the log.
- Editing a theory that is already in `Snapshots` needs the full rebuild. When a `wip/` theory builds, move it to the session directory, list it in `ROOT` and commit. An unfinished one stays in `wip/`, is committed
  as `<step id>: WIP ...` and is listed in your hand-back (D45).
