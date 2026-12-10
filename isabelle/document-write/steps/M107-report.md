# M107 report — FIDELITY_GAPS A8 (a write's refresh policy decides its after-write refresh) and A8 closure

## Built

- `Primary_Write`: `pwr_refresh_policy :: refresh_policy` on
  `primary_write_request`; the theory imports `Refresh_Listeners`. The
  engine ignores the field.
- `System`:
  - `wr_refresh_policy` on `write_receipt`, set by `write_receipt_of`.
  - `system_ack_ok`: with no primary action the ack needs ASYNC and policy
    NONE.
  - `sys_after_write_start` and `sys_replica_write` get the premise
    `needs_refresh = (wr_refresh_policy w ≠ Refresh_none)`.
  - `sys_after_write_finish_refresh` (free policy) became
    `sys_after_write_refresh_immediate` (policy IMMEDIATE; runs
    `post_write_refresh Refresh_immediate loc` and marks every accepted
    write refreshed when reads are allowed) and
    `sys_after_write_refresh_wait_until` (policy WAIT_UNTIL; needs
    `rls_allowed ⟶ w ∈ sys_refreshed_writes`; changes only the action).
  - Text: the receipt note, the ack text and a bullet in the step block
    cite `TransportWriteAction.java:426`, `:488-498`,
    `PostWriteRefresh.java:92-94`, `:96-102`, `RefreshListeners.java:132-167`
    and `IndexShard.java:4281`, `:4998-5020`.
  - The search-receipts proof follows the rename.
- `Restart_Durability`: the kept-search and after-writes proofs follow the
  rename (a WAIT_UNTIL case added to the latter). New final subsection:
  `system_refresh_policies_ok` with `_initial`,
  `after_write_may_respond_refresh_done`,
  `system_refresh_policies_ok_refreshed_all`,
  `system_step_preserves_refresh_policies_ok`,
  `system_reachable_refresh_policies_ok` and
  `reachable_acked_refresh_policy_refreshed`.
- `Safety`:
  - Every request literal has policy NONE; the witnesses that ack with no
    primary action, or apply a replica write, use a `pol` fact; the A5
    witness's start discharges the `needs_refresh` premise;
    `failed_primary_after_write_stays_failed` has the two refresh cases.
  - New final subsection "Refresh policies":
    `finished_refresh_covers_write_on_reachable`,
    `acked_refresh_policy_refreshed_on_reachable`,
    `acked_refresh_policy_search_visible_on_reachable`,
    `acked_refresh_policy_index_search_visible_on_reachable`,
    `system_refresh_without_after_write_blocks_ack`,
    `system_pending_refresh_blocks_ack` and `a8_refresh_policy_witness`.
- Docs:
  - FIDELITY_GAPS: status line, A8 header (CLOSED), "Since M107", bar check,
    limits and closure; the A1 note on A8 and a B18 note;
  - D59; O23 resolved; O25 (closure for a second look);
  - TRACEABILITY: three new rows, five updated;
  - contract status: the System row for the primary after-write, the T1
    section, the A7 rely, and a new section "Safety / refresh policies";
  - README §4 (three theorems) and assumptions A8 and A10.

## Against the plan (`M107.md`)

- Built as planned: items 1 to 5.
- Added beyond the plan: `finished_refresh_covers_write_on_reachable` (the
  action half of the invariant as a theorem), the index corollary,
  `system_pending_refresh_blocks_ack`, and witness part (3).
- One witness lemma covers both policies: it is stated for any policy other
  than NONE and splits on the policy only for the refresh step.
- The WAIT_UNTIL step registers no listener: the listener list only steers
  the forced refresh, whose cap is free, so a registration would add no
  behaviour (D59).
- The plan read `addRefreshListener` as answering at once whenever reads
  are not allowed; once post-recovery has started, Java's listener waits
  for it to finish. The model's post-recovery is one step, so it has no
  such window (D59, FIDELITY_GAPS A8 limit (a)).

## Build

MCP: full session (ROOT, 40 theories) — 0 errors; no `sorry` or `oops`.
Checkpoints pushed under D55: `c9a18553` (the policy on requests and
receipts, the two refresh steps and the invariant) and `d14ee987` (the
Safety theorems and the witness).
