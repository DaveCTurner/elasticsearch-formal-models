# Document-write Isabelle session

Follow the [shared Isabelle guide](../CLAUDE.md) (jEdit MCP, formatter,
`process_theories` / build). Session name: `Elasticsearch_Document_Write`
(see `ROOT`). Model directory: this directory.

```sh
isabelle jedit -d "$PWD" -R Elasticsearch_Document_Write \
  -o threads=8 -o parallel_proofs=1 -o quick_and_dirty=false -o skip_proofs=false
```

Plan and conventions: [README.md](README.md), [DESIGN.md](DESIGN.md),
[CONVENTIONS.md](CONVENTIONS.md). Step agents: [steps/COMMON.md](steps/COMMON.md).
