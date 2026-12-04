# Working on Isabelle sessions

Use Isabelle2025-2. The commands use `isabelle` on `PATH`. On macOS the executable
is `/Applications/Isabelle2025-2.app/bin/isabelle`.

Edit theories in place. Start with the model's documentation and its `ROOT` file.
The `session` declaration gives the session name and its parent logic. Keep
model-specific build options and proof conventions with the model's documentation.

## Building a session

From the repository root, set `model_dir` to the directory containing the
model's `ROOT` and `session` to the session name declared there. Use eight
threads and parallel proofs for builds. The `-b` option saves the session heap
for checking new theories.

```sh
isabelle build -b -d "$model_dir" \
  -o threads=8 -o parallel_proofs=1 -o quick_and_dirty=false -o skip_proofs=false \
  "$session"
```

Add any dependency directories with additional `-d` options. Load sessions with
the same name in separate invocations. Keep forced rebuilds of the entire
dependency tree separate from short timeout experiments.

## Checking one theory

For a theory already in the session, set `theory` to its declared theory name
and `logic` to an appropriate base session for its imports, such as `HOL` or
`HOL-Library`. Use the session-qualified name for the theory being edited.

```sh
isabelle process_theories -d "$model_dir" -l "$logic" \
  -o threads=1 -o parallel_proofs=0 -o timeout=5 -o quick_and_dirty=false \
  "$session.$theory"
```

This checks the named theory and the dependencies it needs beyond the base
heap. Single-threaded checking and a short timeout help locate slow proof
steps. Use `-O` to see messages from imported theories. If a timeout has no
location, split the suspect proof into smaller steps and check again.

## Developing a new theory in `wip/`

Build the session once with the command above. Put new theories in a `wip/`
subdirectory of the model and keep that directory out of `ROOT`. Import theories
from the built session using qualified names such as `Session.Existing_Theory`.
Set `wip_theory` to the new theory's declared name.

```sh
isabelle process_theories -d "$model_dir" -D "$model_dir/wip" -l "$session" \
  -o threads=1 -o parallel_proofs=0 -o timeout=300 -o quick_and_dirty=false \
  -O "$wip_theory"
```

This reuses the saved heap and checks the new theory. Pass more theory names
if the new theories import one another. Run the check separately from any full
build of the same session. If Isabelle starts rebuilding the session, its heap
is missing or stale. After a new theory checks successfully, move it into the
session's theory tree, add it to `ROOT`, and build the session again.

## Formatting

Set `theory_file` to a changed theory file or a directory to search recursively.
Pass it to the shared formatter from the repository root. Use `--check` to
report proposed formatting changes without writing them.

```sh
python3 -I isabelle/scripts/format_isabelle.py "$theory_file"
python3 -I isabelle/scripts/format_isabelle.py --check "$theory_file"
```

Review the whitespace diff and build the session after formatting.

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
- Finish with a successful build with proofs enabled. Never commit a `sorry`.
