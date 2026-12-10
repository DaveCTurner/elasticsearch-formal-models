# M107-C report

Contract: a write's refresh policy decides its after-write refresh, and A8 is
closed (`doc/contracts/status.md`: System, primary after-write; Safety / T1;
Safety / refresh policies). Requests and receipts carry the policy
(`pwr_refresh_policy`, `wr_refresh_policy`); the primary's and each
replica's action need a refresh exactly when it is not NONE, and an ack
with no primary action needs ASYNC and NONE (O23 resolved). The primary's
IMMEDIATE refresh is an external refresh
(`sys_after_write_refresh_immediate`); its WAIT_UNTIL refresh finishes,
while reads are allowed, only once an external refresh ran after the write,
and at once while they are not (`sys_after_write_refresh_wait_until`), as
Java's `addRefreshListener` and `RefreshListeners.addOrNotify` do. On
reachable states, while reads are allowed, an action that finished its
refresh without failing has its write refreshed
(`finished_refresh_covers_write_on_reachable`), and so does every acked
IMMEDIATE or WAIT_UNTIL write (`system_refresh_policies_ok`,
`acked_refresh_policy_refreshed_on_reachable`), whose EXTERNAL search then
returns it unless a later write of its id was accepted
(`acked_refresh_policy_search_visible_on_reachable`).
`a8_refresh_policy_witness` shows for both policies a pending refresh
holding back an ack and the later acked, search-visible write. A8 is CLOSED
(D59; O25 for a second look); one listener set for the acting primary is
A9's, the listener list, replica searchers and unpromotable shards B18's.
Next: A9.
