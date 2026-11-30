# M10.1 report: clone a snapshot (PLAN, work in progress)

STATUS: plan written; implementation on the WIP branch `m10-1-wip`.

## Plan (from steps/M10-1-java-notes.md)

1. SIP: the entry gets `source :: snapshot_id option`. The create event gains a `source` argument (`Create_snapshot snapshot_id source keys`): a clone is the create rule with a source, because the Java's two tasks give the same entry shape (shard statuses queued or started from the in-flight generation, SIP chain unchanged) and D123 prefers a sub-rule over a new `system_step` rule. Guards: no delete entry holds the source. `delete_request_allowed`: no target is the source of an entry (SIP-G7 for clones).
2. System: `sip_alone` guards `create_source_ok` (the source is a snapshot of the safe data, the keys are shards of the source, the target name rule `create_name_ok` already covers clones, A14). No new `system_step` rule.
3. Shard clone (decision D124): an extension of the shard snapshotter, not a new component. The single record slot per shard key is what makes a clone exclusive with a shard snapshot of the same shard, the status machinery and the report are shared. New positions `Clone_read_history`, `Clone_read_source`, `Clone_write_snapshot`, `Clone_write_generation` (then the existing `Report_result`), rules `start_shard_clone`, `read_clone_history`, `read_clone_source`, `write_clone_snapshot_blob`, `write_clone_generation_blob`, their failures; the master publishes the source of a clone entry in a shared set `clone_sources` (target, source) next to the `INIT` status.
4. Finalizer: no change (the metadata reads of the source are not modelled; the metadata blob choice is already free).
5. Re-prove: staged method, WIP branch `m10-1-wip`.
