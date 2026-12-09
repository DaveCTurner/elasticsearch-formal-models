# M45-R report

## Reviewed

- Clocks are ints with unset=-1 (Java long sentinels).
- `may_have_been_indexed_before` matches Java: retry always true and marks
  unsafe; non-retry compares against maxUnsafe then advances seen only.
- Append-only vs updateDocument strategy deferred to M46.

## Ready for M46

Yes — Auto_Id indexing strategy.
