# M74 report — FIDELITY_GAPS B1

## Built

- `primary_if_seq_ok`: when `ifSeqNo`/`ifPrimaryTerm` are `Some`, require
  `¬ live_not_found_or_deleted` before seqno/term match
  (`InternalEngine` ~2125–2135 index, ~2630–2639 delete).
- Lemmas: `primary_if_seq_rejects_not_found_or_deleted`;
  `seqno_occ_rejects_if_seq_on_deleted_or_missing`; updated match shapes.
- No invented System guards.

## Build

MCP: `Primary_Write`, `Safety`, `System` — 0 errors.

## Note

Previously the model could accept `ifSeqNo` against a delete tombstone with
matching seqno/term (resurrect). That was a Java deviation, not a Safety bug
in Java. Safety lemmas now follow Java.