# M5 report

## Built

- `Live_Version_Map.thy`: `Index_version` / `Delete_version`; index + tombstone
  maps; well-formed exclusivity; `lvm_put_index` / `lvm_put_delete` /
  `lvm_maybe_put_index` / `lvm_enforce_safe_access`; get and override lemmas.
- Contracts status Live_Version_Map rows; ROOT entry.

## Findings

- Collapsed Java `current`/`old` dual lookup into one index map + tombstones;
  enough for ≤1 live entry and safe/unsafe characterizing theorems. Refresh
  transition detail can refine in place when Engine_Searcher / realtime get
  need it.
- Unsafe skip clears tombstone and sets `lvm_unsafe` without recording the
  index version (matches `maybePutIndexUnderLock`).

## Open questions / JAVA issues

- None.

## Build

MCP bulk check: 8 theories `checked`, 0 errors (incl. Live_Version_Map).

## M5-R readiness

Ready.
