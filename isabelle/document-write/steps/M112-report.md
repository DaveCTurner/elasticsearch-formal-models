# M112 report — FIDELITY_GAPS A9, part 5 (a takeover by a copy of the line keeps every acked write)

## Built

- New theory `Acked_Copies` (after `Started_Copies`, imports
  `Started_Copies` and `Line_Copies`, imported by `Safety`).
  - `covered_copies`: the started copies, and the initializing copies
    other than the routing's primary that the tracker tracks, all without
    the acting primary.
  - The invariant `acked_copies_ok`: each write's replication operation
    targets every covered copy unless that copy has processed the write,
    and every covered copy has processed every acked write.
  - Helper lemmas: `acked_copies_ok_frame` (new operations and acks reach
    every covered copy, a covered copy was covered or has processed the
    write), `acked_copies_ok_shrink` (the covered set shrinks and nothing
    is unprocessed), `acked_copies_ok_rop_update` (a copy's response
    changes the operation but not its targets) and
    `update_from_master_tracked_mono` (in primary mode the routing update
    only drops tracked copies).
  - The invariant is proved over every step
    (`system_step_preserves_acked_copies_ok`) and holds on reachable
    states (`system_reachable_acked_copies_ok`).
  - Theorems `acked_write_on_started_copies`,
    `acked_write_on_tracked_copies` and `takeover_keeps_acked_writes`.
- `Safety`: imports `Acked_Copies`.
  - `takeover_acked_writes_visible`: after a takeover by a started copy of
    the line, each acked or kept write is kept, and a realtime get on the
    new primary returns it or a later kept write of its id.
  - `relocation_keeps_acked_writes`: a relocation handoff keeps each acked
    write acked, with T2 on the target.
  - `a4_failover_witness` gains (4), a reachable state with an acked write
    where the takeover by a started replica of the line is a step, and
    (5), the new primary's refresh after the takeover, after which a search
    returns the acked write's content.
- `ROOT`: `Acked_Copies` after `Started_Copies`.
- Docs: D64; FIDELITY_GAPS A9 closed (heading, "Since M112", status line);
  open decisions O4 resolved, O3 to M113, O12 to B13, closure entry O26;
  README §4; TRACEABILITY; status (Safety / failover closed, and the A3,
  refresh-policy, failover-witness and permit rows).

## Against the plan (`M112.md`)

- Changes 1–3 done as planned.
- The witness has two new parts, not one. Part (4) reaches the takeover
  theorem's premises; part (5) shows the plan's search criterion ("once the
  new primary has refreshed a search shows it") on a run.
- `relocation_keeps_acked_writes` was added so that the relocation half of
  A9's headline has a stated theorem; the plan relied on M95's history
  carrying over.
- No step premise was needed; M111's are enough.
- The five copy-response cases needed an explicit split on the write
  (`acked_copies_ok_rop_update`), since `auto` does not split the updated
  replication map.
- Closing A9 brought up its open decisions: O4 is resolved, O3 is resolved
  toward Java next (M113), and O12 moves to B13 (D64).

## Build

`Elasticsearch_Document_Write`, 44 theories: 0 errors (warnings ignored).
`Acked_Copies` (663 commands) and `Safety` (4,879 commands) were checked
one by one; every theory that depends on `System` is in `Safety`'s imports.
