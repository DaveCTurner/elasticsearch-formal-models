# M8 report

## Built

- `Primary_Write.thy`: request with optional if_seq_no/if_primary_term; OCC
  plan; accept generates seqno + updates Live_Version_Map / LCP; reject leaves
  state unchanged.
- Characterizing lemmas: reject ⇒ no seqno / same state; accept ⇒ assigns
  max+1 and updates live version; OCC shape matches Predicates intent.

## Findings

- OCC before seqno matches Java `planIndexingAsPrimary*`.
- Append-only optimize / version-type conflicts omitted; seqno OCC is the
  characterizing core for T3.

## Build

MCP: Primary_Write checked, 0 errors.

## M8-R readiness

Ready.
