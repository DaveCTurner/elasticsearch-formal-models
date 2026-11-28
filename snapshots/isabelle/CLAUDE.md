# Working on the snapshot theories

Isabelle is not on `PATH`. Use `/Applications/Isabelle2025-2.app/bin/isabelle`.
Run every command from this directory (`snapshots/isabelle`). Don't copy the theories to a
scratch directory. `ROOT` defines the session `Snapshots`, and `process_theories -d .` finds it
from here.

Read [README.md](README.md) (plan), [DESIGN.md](DESIGN.md) (how the model is built) and
[CONVENTIONS.md](CONVENTIONS.md) (naming, layout, fidelity) before changing a theory. The
elasticsearch source is read-only: never edit it.

## Naming conventions

See CONVENTIONS.md section 1. In short:

- Names follow the Java, in Isabelle `snake_case` (`Camel_Case` for theories and types).
- New concepts that are proof aids with no Java equivalent get a descriptive name and explanatory
  documentation next to their definition.
- No single-character variables. Name variables after their types or roles.
- No comments or names that refer to milestones or to how the model was built up. The theories
  must read as if they had been written in one go (DESIGN.md section 1).

## Iterating on a theory: `process_theories` with a timeout

Some proof methods (notably `blast`, and `auto` on a large definition) can loop for minutes. A
plain `isabelle build` then looks hung. For experiments use `process_theories`, single-threaded,
with a per-command timeout:

```sh
/Applications/Isabelle2025-2.app/bin/isabelle process_theories \
  -d . -l HOL-Library \
  -o threads=1 -o timeout=5 -o parallel_proofs=0 \
  Snapshots.Blob_Container
```

- The theory is named with its session prefix, `Snapshots.<Theory_Name>`.
- `-o timeout=5` stops any single command after 5 seconds, so a looping step fails with
  `*** Timeout`. A step that needs more than 5 seconds is slow enough to be worth rewriting
  (split it up, give it explicit facts) rather than giving it a longer timeout.
- The output usually ends with `At command "by" (line N of ".../Foo.thy")`. Line N is the failing
  step.
- Filter the output:
  `... 2>&1 | grep -v "^$" | grep -B2 -A22 "At command\|Timeout\|rror\|Finished" | head -60`.
- Don't start a second copy while one is running. Kill only your own stale processes
  (`pgrep -fl poly`, then `kill <pid>`), since other `poly` processes may belong to other work.

Only theories that the named theory imports are rechecked, so name the theory you are working on.

Nitpick and Quickcheck are optional: use them when a proof is stuck and you suspect the goal is false.
They have mostly said "outside the supported fragment" on this model (the 15-field state record), so do not
expect them to help, and do not run them as a routine step.

## Before every commit: reformat, then build

```sh
python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy
/Applications/Isabelle2025-2.app/bin/isabelle build \
  -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .
```

The formatter changes only whitespace and is idempotent. The build must finish with no errors.
Never pass `-o quick_and_dirty` or `-o skip_proofs`, and never commit a `sorry`.

## Proof tips

- `blast` and `auto` can loop on a conjunction with many conjuncts or on a large unfolded
  definition. Extract the needed conjunct into its own lemma, or prove the pieces with `simp`
  using explicit facts.
- `term` is an Isabelle keyword. Don't use it as a bound variable outside quotes.
- When adding an item to a conjunctive invariant, append it at the end, since existing proofs may
  refer to conjuncts by position. Prefer named conjuncts (separate definitions) where possible.

## Never rebuild the HOL heaps with a timeout

Do not run `isabelle build -f` (force) together with `-o timeout=60`. It rebuilds HOL, the timeout
kills that, and the HOL heaps are lost, which then takes several minutes to rebuild. To force a
recheck of the `Snapshots` session only, change a theory or delete that session's heap
(`~/.isabelle/Isabelle2025-2/heaps/*/Snapshots`), never force the whole tree.
