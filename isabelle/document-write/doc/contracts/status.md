# Contract / rely cut points

Living index of shared-object and component relies. Updated from M2-C onward.
Not a substitute for theory text.

## Cluster_State (M2)

| Role | Claim |
| --- | --- |
| Guarantee | Successful RMW installs `new_state` when `modify_step current = Some new_state`. |
| Guarantee | `Cluster_state_failed` / `Cluster_state_thrown` leave the register unchanged. |
| Rely (callers) | May treat a successful outcome’s value as the global register contents. |
| Out of scope | Election, publication, Zen — see `isabelle/cluster-coordination`. |

## Lucene (M3)

| Role | Claim |
| --- | --- |
| Guarantee | `lucene_refresh` advances reader generation by one. |
| Guarantee | `lucene_flush` sets flushed generation to the current reader generation. |
| Guarantee | `lucene_disk_copy` copies docs and flushed generation; reader starts at flushed. |
| Rely (callers) | Visibility/durability claims go through these three ops only (no segment fidelity). |

## Local_Checkpoint_Tracker (M4 / M52)

| Role | Claim |
| --- | --- |
| Guarantee | Well-formed ⇒ persisted ≤ processed ≤ max seqno; pending finite and above processed. |
| Guarantee | `lcp_mark_processed` may mark any seqno; advances contiguous prefix while next is pending (M52). |
| Guarantee | `lcp_has_processed` ⇔ seq ≤ processed ∨ seq ∈ pending. |
| Guarantee | `lcp_mark_persisted` / generate preserve well-formedness and monotonicity of the relevant checkpoint. |
| Rely | Callers treat pending ∪ ≤ checkpoint as “processed before” (replica skip). |

## Live_Version_Map (M5 / M58 / M59)

| Role | Claim |
| --- | --- |
| Guarantee | Get consults current then old then tombstones (M59). |
| Guarantee | `before_refresh` moves current→old with empty current; `after_refresh` drops old. |
| Guarantee | Index put records in current and clears tombstone; delete installs tombstone and clears current/old. |
| Guarantee | Safe-access mode records index versions; unsafe skip marks current unsafe. |
| Guarantee | Each live entry carries Lucene uid `lvv_doc_version` (M58). |
| Guarantee | `safe_generation_for_gets` is -1 while current∨old unsafe; else last committed. |
| Rely | Callers hold per-id exclusion (Doc_Id_Lock / A5) around map mutations. |

## Translog (M6)

| Role | Claim |
| --- | --- |
| Guarantee | Append returns a location that reads back the operation. |
| Guarantee | Sync up to a present location covers that location (and prior synced ≤ it). |
| Guarantee | Successive appends produce ordered locations (generation, then offset). |
| Guarantee | Operations are concrete: index (id, seqno, term, version, source), delete (id, seqno, term, version) and no-op (seqno, term), as `Translog.Index` / `Delete` / `NoOp` (M100). A sync keeps earlier coverage, and a sync up to a present location covers it (`translog_sync_keeps_covers`, `translog_sync_up_to_covers`). |
| Guarantee | `translog_durable` keeps exactly the operations at synced locations, what recovery reads up to the checkpoint (`translog_durable_ops`; none before a sync, `translog_durable_unsynced`). A sync up to the last location (`translog_last_location`) keeps every operation durable, as `sync()` does (`translog_sync_last_covers`, `translog_durable_sync_last`) (M101). |
| Rely | Callers use `translog_location_le` for WAIT_UNTIL / durability frontiers. |

## Write_Durability (M60)

| Role | Claim |
| --- | --- |
| Guarantee | REQUEST + location ⇒ sync pending until `sync_after_write`; then location covered. |
| Guarantee | ASYNC never starts sync-pending; may respond without syncing the location. |
| Guarantee | Sync/refresh failure blocks `after_write_may_respond`. |
| Rely | Translog sync frontier; System ack composition M70. |

## Retention_Leases (M61)

| Role | Claim |
| --- | --- |
| Guarantee | Renew requires existing lease and non-decreasing retaining seqno. |
| Guarantee | Retention lock held ⇒ `min_retained_seq_no` does not advance. |
| Guarantee | Unlocked get advances min retained to max(old, computed floor); monotone. |
| Guarantee | Peer-recovery floor ≤ 1 + safe-commit LCP; without peer-recovery floor = 1 + GCP. |
| Rely | Callers supply GCP / leases / safe-commit LCP. |

## Primary_Terms (M66)

| Role | Claim |
| --- | --- |
| Guarantee | Well-formed ⇒ operation ≤ pending; idle ⇒ equal. |
| Guarantee | Bump (idle, new > pending) sets pending and blocking phase. |
| Guarantee | Apply after block sets operation := pending and returns to idle. |
| Guarantee | Replica accepts iff op_term ≥ operation; primary ops bounded by operation. |
| Rely | Operation permits drain during blocking (M67). |

## Operation_Permits (M67)

| Role | Claim |
| --- | --- |
| Guarantee | Unblocked acquire increments active; queued block delays acquire. |
| Guarantee | Block held only after drain (active=0); release of last block flushes delayed into active. |
| Guarantee | Closed refuses acquire; `bump_terms_under_block` aligns terms when idle+drained. |
| Guarantee | Abandon (M95): a queued block that never acquired the permits leaves the queue; the last one releases the delayed operations. |
| Guarantee | `permit_available` (M96): not closed and no block queued, exactly when an acquire would be granted at once (`permit_available_iff_acquire`). |
| Rely | Callers own their blocks: relocation's steps and the promotion's blocked step are the only System users (M95, D30). Recovery's steps only test `permit_available` and hold no permit (M96, D36). |

## Replica_Permit_Effects (M69)

| Role | Claim |
| --- | --- |
| Guarantee | After immediate acquire: reject stale op_term without GCP/MSU updates. |
| Guarantee | Accept path advances replica GCP (max) and MSU before engine apply. |
| Guarantee | Queued block delays acquire with no GCP/MSU side effects yet. |
| Rely | Operation_Permits / Primary_Terms / Max_Seq_No_Of_Updates. |

## Rare_Paths (M62)

| Role | Claim |
| --- | --- |
| Guarantee | Soft-deletes recovery auto_id=-1 ⇒ no auto-id optimize plan. |
| Guarantee | `optimize_auto_generated_id=false` ⇒ plan is None even with auto-id. |
| Guarantee | Unpromotable refresh: closed engine fails; else wait until flush covers location then record refresh gen. |
| Rely | Auto_Id / Refresh_API; transport of unpromotable refresh out of scope. |

## Engine_Searcher (M7)

| Role | Claim |
| --- | --- |
| Guarantee | INTERNAL refresh advances internal generation only. |
| Guarantee | EXTERNAL refresh advances both generations. |
| Guarantee | EXTERNAL visibility requires change generation `<` EXTERNAL generation (ops in that refresh). |
| Rely | Lucene refresh/index from M3; scopes are this façade, not Lucene itself. |

## Version_Type (M58)

| Role | Claim |
| --- | --- |
| Guarantee | INTERNAL MATCH_ANY never conflicts; MATCH_DELETED conflicts iff not deleted. |
| Guarantee | EXTERNAL / EXTERNAL_GTE never conflict when current is NOT_FOUND. |
| Guarantee | `update_version` INTERNAL increments (or 1 from NOT_FOUND); EXTERNAL* uses expected. |
| Rely | Primary_Write applies after ifSeqNo OCC. |

## Primary_Write (M8 / M58)

| Role | Claim |
| --- | --- |
| Guarantee | OCC fail ⇒ reject, no seqno, state unchanged. |
| Guarantee | OCC ok ⇒ accept and assign `max_seq_no + 1`, then update live version map. |
| Guarantee | OCC = ifSeqNo/ifPrimaryTerm then VersionType (M58); accept stores `update_version`. |
| Rely | Live_Version_Map get for OCC; LCP generate/mark; per-id lock (A5). |

## Replica_Apply (M9)

| Role | Claim |
| --- | --- |
| Guarantee | Processed seqno ⇒ skip; version map unchanged. |
| Guarantee | Stale vs newer live ⇒ keep newer live entry. |
| Guarantee | Apply updates live version; no ifSeqNo on replica ops. |
| Guarantee | A replica apply step marks the op's seqno processed and keeps every seqno processed before (M93). |
| Guarantee | An applied op writes the replica's Lucene store with the op's content and doc values (index) or removes the doc (delete); skipped and stale ops leave the store (M94). |
| Guarantee | Every outcome (applied, stale, already processed) appends the op to the copy's own translog (`res_translog`) unless its origin is the translog, at `replica_translog_location`; an applied op goes Lucene → translog → version map → processed; an op from the translog is marked persisted at once (`replica_apply_step_translog_fields`, M100). `replica_sync_translog loc` syncs up to `loc` and marks persisted at the processed checkpoint (B19). |
| Rely | LCP processed prefix; Live_Version_Map; Lucene; Translog. |

## Replication_Tracker (M10 / M63)

| Role | Claim |
| --- | --- |
| Guarantee | GCP ≤ min in-sync local checkpoint when defined. |
| Guarantee | Non-empty pendingInSync blocks GCP advance. |
| Guarantee | Advance is monotone in GCP. |
| Guarantee | Mode bits (M63): relocated ⇒ ¬primary; handoff ⇒ primary ∧ pending empty. |
| Guarantee | Handoff/relocated ⇒ `try_add_in_sync` / LCP update / mark-pending refuse. |
| Guarantee | Wait/notify (M64): behind GCP ⇒ pending wait; LCP catch-up promotes + clears pending; interrupt clears pending and recomputes GCP. |
| Guarantee | CS update (M65): allowed during handoff; primary refuses fabricated in-sync IDs; removes unknown aids from pending/checkpoints. |
| Guarantee | In-sync growth (M93): only activate-primary (its id), begin-mark and notify (the id named) and CS update (ids it lists) add in-sync ids; handoff steps and interrupt keep the set. |
| Guarantee | Replica-mode tracker (M94): `tracker_as_replica gcp` keeps the in-sync set, sets tracked local checkpoints to `UNASSIGNED`, takes the given GCP and clears primary mode, handoff, relocated and pending in-sync; it keeps `tracker_gcp_ok`. |
| Guarantee | Primary context (M95): `activate_with_primary_context` keeps the in-sync set, checkpoints and pending set, sets primary mode, clears handoff and relocated and advances the GCP; it keeps `tracker_gcp_ok`. |
| Guarantee | Mode flags (M95): begin-mark, notify, interrupt and CS update keep primary mode and the handoff flag; `activate_primary_mode` keeps the handoff flag and succeeds only outside primary mode. |
| Guarantee | Tracking (M96): `initiate_tracking` needs primary mode, no handoff and a known id, and only adds the id to the tracked set; it keeps the in-sync, pending and known sets and `tracker_gcp_ok`. Begin-mark refuses unknown, untracked and pending ids; notify refuses unknown ids. |
| Guarantee | `tracker_tracking_ok` (M96): in-sync and pending copies are tracked, pending ones are not in-sync, and copies are pending only in primary mode outside a handoff; every tracker operation the System uses keeps it. |
| Guarantee | Set growth (M96, `*_sets`): activate-primary adds at most its own id to the in-sync and known sets; begin-mark (known id) adds at most its id to in-sync and pending; notify (known id) moves at most its id from pending to in-sync; CS update adds to in-sync only ids it lists and to the known ids only listed in-sync or initializing ids; tracking, interrupt, removal, the handoff steps and the replica-mode and primary-context conversions add none. |
| Rely | Callers maintain in-sync checkpoint map completeness. |

## Replication_Operation (M11 / M68)

| Role | Claim |
| --- | --- |
| Guarantee | Ack requires primary applied. |
| Guarantee | Per-copy state (M93): `mark_primary_applied targets unavailable` makes each target replica-pending and each unavailable in-sync copy mark-stale-pending; may ack iff primary applied, not failed and no copy pending (`replication_may_ack_iff`). |
| Guarantee | A copy step applies only to a pending copy of that kind; a replica failure moves the copy to fail-shard-pending; completing fail-shard or mark-stale resolves it as removed and does not fail the operation; only no-longer-primary fails it. |
| Guarantee | Copy steps keep the targets and the unavailable set; once may-ack holds, no copy step applies (`may_ack_blocks_copy_steps`). |
| Rely | System samples the group from the tracker and routing; a replica success comes with the replica apply (M93). |

## Realtime_Get (M12)

| Role | Claim |
| --- | --- |
| Guarantee | Version-map hit returns that live version. |
| Guarantee | Searcher fallback uses INTERNAL scope only. |
| Guarantee | EXTERNAL generation unused for realtime get. |
| Rely | Live_Version_Map, Translog, Engine_Searcher INTERNAL. |

## Refresh_Listeners (M13)

| Role | Claim |
| --- | --- |
| Guarantee | Listeners inert while `rls_allowed = False`. |
| Guarantee | NONE leaves state unchanged. |
| Guarantee | IMMEDIATE advances EXTERNAL generation. |
| Guarantee | WAIT_UNTIL registers listener; fires when location covered. |
| Rely | Post-recovery enable before listeners are live. |

## Refresh_API (M56 / M57)

| Role | Claim |
| --- | --- |
| Guarantee | Public shard refresh inert while listeners not allowed. |
| Guarantee | When allowed, advances EXTERNAL independently of write RefreshPolicy. |
| Guarantee | Preserves `rls_allowed` and `rls_synced_through`. |
| Guarantee | Force refresh (M57): no-op under listener cap; at/above cap forces EXTERNAL (`too_many_listeners`). |
| Rely | Same listener/searcher state as M13; System step `sys_public_shard_refresh`. |

## Primary_Promotion (M14 / M28 / M29 / M94)

| Role | Claim |
| --- | --- |
| Guarantee | Phases (M94): idle (target term recorded) → resyncing (resync started from a start and a max seqno) → resync done. |
| Guarantee | Gap fill (M28, M94): on a well-formed checkpoint tracker `fill_seq_no_gaps_lcp` sets processed and persisted to the existing max; max unchanged. |
| Guarantee | Resync (M29): send moves remaining→in-flight; ack requires in-flight; complete only when drained. |
| Rely | System runs the term bump, activation and gap fill on the shard's terms, tracker and primary engine in one blocked step (M94, D22). |

## Recovery (M15 / M22 / M30 / M31 / M55 / M96)

| Role | Claim |
| --- | --- |
| Guarantee | State (M96): per target, a phase (started, tracked, marking, finalized, done), a failed flag, the source's allocation id and whether it is a primary relocation; `peer_recovery_initial source relocation` is started and not failed. |
| Guarantee | `recovery_running`: not failed and not done. `recovery_marked`: the phase is marking or later, whether or not the recovery failed afterwards. |
| Rely | System runs the steps on the acting primary's tracker, permits and primary engine and on the target's replica engine (M96, D31–D33). The M15–M55 private copies (files, translog operations, listeners, starting seqno) and their lemmas are gone; `Recovery` no longer imports `Safe_Commit`. |

## Relocation (M16 / M23 / M32 / M95)

| Role | Claim |
| --- | --- |
| Guarantee | State (M95): the phase (blocked, drained, handoff started) and the target's allocation id; `relocation_initial target` is blocked. |
| Rely | System runs the block, drain, handoff and failures on the shard's permits, tracker, engines and routing (M95). The M16–M32 private copies (in-flight count, searcher, listeners, tracker) and their lemmas are gone. |

## Shard_Failure (M33 / M34)

| Role | Claim |
| --- | --- |
| Guarantee | Successful fail removes copy from serving and, unless that would empty the master's in-sync set or the copy is the only active primary (`in_sync_after_removal`, M97), from in-sync; records failed. |
| Guarantee | In-sync retention (M97): removing a copy keeps every other in-sync id (`in_sync_after_removal_keeps`); failing or unassigning never empties a non-empty in-sync set (`fail_shard_copy_in_sync_nonempty`, `fail_and_promote_in_sync`, `fail_node_copies_in_sync`, `unassign_shard_copy_in_sync`) and keeps active copies in-sync (`fail_shard_copy_serving_in_sync`). |
| Guarantee | Primary allocation (M97): `initialize_primary` assigns the copy, makes it the routing primary and increments `srv_primary_term`; it changes nothing else. `fail_shard_copy`, unassigning and starting a relocation keep the term (`routing_term_unchanged`), and they never add a routing primary (`removal_keeps_primary`). |
| Guarantee | Failure with promotion (M99, D48): `fail_and_promote` is `fail_shard_copy`, and when the failed copy is the active primary it also makes `promoted_copy` the routing primary (a started, non-failed copy in the in-sync set other than the failed one, the named copy if it is one, none if there is none) and increments the term (`fail_and_promote_primary`, `fail_and_promote_new_primary`, `promoted_copy_None`). With `relocation_target_ok` the promoted copy is still started and not failed (`fail_and_promote_promoted_started`), and `fail_and_promote` keeps `relocation_target_ok` and, given that and active copies in-sync, `started_primary_ok`. |
| Guarantee | Failed copy does not `shard_copy_may_serve`. |
| Guarantee | Failed/thrown cluster-state RMW leaves routing unchanged. |
| Guarantee | Node failure (M34, M99): `fail_and_promote` over the node's allocation list in turn, with a promotion choice per copy; the term ends at most one higher (`fail_node_copies_term`); a new primary is a started in-sync copy of the state before, is still started and not failed after, and the term rose (`fail_node_copies_new_primary`, `fail_node_copies_promoted_started`). |
| Guarantee | Unassign (M35): leaves assigned/serving/in-sync; does not mark failed. |
| Guarantee | Replica allocation (M96, replaces M36's reassign): `initialize_replica` adds the copy to the assigned set only; `start_replica` adds it to serving and to the master's in-sync set; neither changes the primary, term, failed set or relocation. |
| Guarantee | Failing or unassigning the routing primary also fails or unassigns its initializing replicas (`copies_failed_with`, M96). |
| Guarantee | Relocation (M95): `start_primary_relocation` assigns the target and records it; `complete_primary_relocation` makes it routing primary, serving and in-sync and removes the source, at the same term. Failing or unassigning the routing primary also fails or unassigns its target; either end leaving clears the relocation (D27). |
| Rely | Cluster_State RMW; Replication_Tracker in-sync sets. |

## System (M17 / M24)

| Role | Claim |
| --- | --- |
| Guarantee | `system_guarantee_holds` — the tracker's GCP is well-formed and the primary terms are well-formed (ack facts are in `system_replication_ok` since M93; the listener conjunct went in M96, D37). |
| Guarantee | Replication (M93, M94, M96): one operation per accepted write, created at primary completion; its targets are the tracked copies with a routing entry other than the acting primary `sys_primary_aid`, and the in-sync copies without a routing entry are marked stale (`system_step_new_replication_group`; in a reachable state every in-sync copy other than the acting primary is one or the other); the copy's write applies the write on that copy's engine, and its success follows its after-write (M100, below); fail-shard / mark-stale completion removes the copy from in-sync and retires its id; tracker steps never re-add a retired id; reachable invariant `system_replication_ok`. |
| Guarantee | Replica write and after-write (M100, D50): `sys_replica_write` is the only step that applies an op on a copy: the write's own op, on a target of its live operation, under a permit, once per copy; it records the copy's after-write action (`sys_replica_after_writes`) at the append's location, with sync fixed by the durability then. Steps sync (under a permit), fail the sync, refresh and fail the refresh; `sys_replica_respond_success`, the only success step, needs a finished action without failure and a permit. The free replica apply is gone. Actions are cleared with the replication operations. Reachable invariant `system_replica_after_writes_ok`: an action belongs to a live operation, its copy has processed the write, the write's op is in the copy's translog at the action's location and synced there once a REQUEST action has synced; a copy is replicated only with a finished action. |
| Guarantee | Primary after-write (M106, D58): `sys_primary_after_writes` holds one action per write. `sys_after_write_start` starts it once, for an accepted write with a replication operation, not yet acked, with a permit held, at a location that holds the write's own operation in the primary's translog, with the durability read then. Steps finish the core part, sync the primary's translog up to the action's location (under a permit, marking the processed checkpoint persisted), fail the sync, refresh and fail the refresh. The ack of a write reads its own action; with none it needs ASYNC and, since M107, refresh policy NONE. Since M107 (D59) the primary's and each replica's action need a refresh exactly when the write's policy is not NONE; the primary's IMMEDIATE refresh is an external refresh, and its WAIT_UNTIL refresh finishes only once an external refresh ran after the write, or at once while reads are not allowed. The hand-over, store recovery, restart and crash drop every action; the relocation drain needs every started action to have nothing pending. Reachable invariants `system_translogs_bounded` and `system_primary_after_writes_ok` (Restart_Durability): an action's write is accepted, its location holds the write's operation and is synced once a REQUEST sync finished without failure, and an acked write's action may respond. |
| Guarantee | Initial system satisfies the composition guarantee. |
| Guarantee | Peer recovery (M96): the master initializes a replica with a fresh, unretired id while its routing primary is serving and not failed; the acting primary applies the master's in-sync set and initializing copies; a recovery starts once per target id, from the acting and routing primary, when its tracker knows the target and a permit is available; tracking copies the primary engine into the target's engine (D31); the mark runs `begin_mark_allocation_in_sync` with the target engine's processed checkpoint; finalize needs the target in-sync; a primary relocation's recovery is done only once the target is the acting primary; the master starts an initializing copy whose recovery is done; a running recovery can fail at any time, which interrupts its pending mark. Start, tracking, mark and finalize need the source to be the acting primary. |
| Guarantee | `system_used_ok` and `system_peer_recovery_ok` (M96, reachable, `system_reachable_peer_recovery`): every id the tracker, routing, recoveries, relocation or acting primary mention was assigned by the master; a replica or relocation target that is in-sync or pending in the tracker, in-sync or primary in the routing, the acting primary or a relocation's target has a recovery that reached the mark (`peer_copy_in_sync_only_after_recovery`). |
| Guarantee | `system_tracking_ok` (M96, reachable): the acting primary's tracker satisfies `tracker_tracking_ok`. |
| Guarantee | Failover (M94, M99): the step that fails the active primary promotes a started, non-failed copy in the master's in-sync set, if there is one, and bumps the routing term either way (D48); the unassign step takes only a copy other than the routing primary; a copy takes over when it is the routing primary with a term above the pending term: its engine becomes `sys_primary`, the tracker its replica-mode tracker, and the engine's write sets restart (the run's history and ack record carry over, M103); one blocked step bumps the operation term to the routing term, activates primary mode with the engine's processed checkpoint, fills gaps on the engine and starts the resync from GCP + 1. The operation term rises only there. |
| Guarantee | Relocation (M95): the master relocates a serving, non-failed routing primary to a fresh, unretired target. The acting primary, when it is the routing primary, the target is in-sync, the target's recovery from it as a primary relocation is finalized (M96) and the tracker is in primary mode, queues a block on the shared permits (this alone creates `sys_relocation`); the drain acquires it once no permit is active and every write is finished; the handoff start checks routing, no resync, target tracked and `start_relocation_handoff`; the end makes the target the acting primary with the primary context and fresh permits, puts the source's engine into `sys_replicas`, and keeps the engine, history and term (D26). Abort and both failures release the block or the delayed operations. The master completes the relocation once the target is the acting primary and its recovery is done (M96). |
| Guarantee | `system_relocation_ok` (M95, reachable): no handoff flag without a relocation; during one the tracker is in primary mode and a block is queued; from the drain on the block is held with no active permit; the handoff flag holds exactly in the handoff phase. `relocation_blocks_writes`: from the drain until the relocation ends, no permit is active and no step accepts a write. |
| Guarantee | `system_primary_processed_ok` (M95, reachable): the primary engine has processed every accepted write; used for the source's engine at the end of the handoff. |
| Guarantee | Primary allocation (M97): with no routing primary, no active copy and an empty in-sync set, the master allocates a fresh id as an initializing primary and bumps the routing term (D48). The node takes over from it only by a store recovery: a new shard at the routing term with an empty engine and baseline, a replica-mode tracker at GCP `NO_OPS_PERFORMED`, fresh permits, no promotion or relocation, listeners off and an empty write history (D39, D40). The master starts it once the node has taken over and run the post-recovery (D41). Activation needs the started routing primary at the routing term with no promotion (D42); promotion needs a started copy (D43). Existing-store allocation (M102, D53): with no routing primary and no active copy, the master allocates an in-sync id as primary under the same id, assigned again and no longer failed, and bumps the routing term. The node takes over from it only by a restart from the store, which needs the copy crashed and no acting primary (Safety / crashes). The master starts a primary only from a shard created at the routing term. |
| Guarantee | `system_terms_ok` and `system_serving_in_sync_ok` (M97, reachable): the shard's pending term and a promotion's term are at most the routing term (D45); active copies are in the master's in-sync set. The operation term never decreases on reachable states (`system_reachable_operation_term_monotone`). |
| Guarantee | `in_sync_never_empty_after_start` (M97): once a copy is active, the master's in-sync set is never empty again, so no empty-store allocation follows; `new_primary_after_start`: after that, a new routing primary is an in-sync copy at a higher term, either started and promoted or (M102) allocated from its store while no copy is active, or the relocation target at the same term. `system_step_new_acting_primary`: the node takes over only by a hand-over, a store recovery, a restart from the store (M102) or a relocation handoff. |
| Guarantee | Primary mode (M98, D47): a permit is granted at once only in primary mode, and a primary write needs primary mode. `primary_permits_need_primary_mode` (reachable): a step that raises the active permit count ends in primary mode, unless it is the replica permit path. `system_step_leaves_primary_mode`: a step that leaves primary mode gives the shard fresh permits. |
| Guarantee | `relocation_target_ok` and `started_primary_ok` (M99, reachable): a relocation target is not started or failed and the routing primary is another copy; started copies are not failed, and a started copy, or an initializing copy other than the primary, exists only while the routing primary is started (`started_copy_has_started_primary`). `failure_promotes_started_copy`: a copy promoted when the active primary fails, alone or with its node, was started and in-sync, is still started and not failed, and the term rises. `system_step_routing_term_at_most_one`: no step raises the routing term by more than one. |
| Guarantee | `system_unstarted_ok` (M98, reachable), `unstarted_shard_has_no_writes`: while the master's in-sync set is empty, the node is not in primary mode and has no promotion, relocation, replication operation, accepted write or acked write. `takeover_keeps_writes`: when the node takes over as primary it keeps every accepted and acked write, unless it hands over to a promoted copy (D23). `system_idle_ok` (M102, reachable): with no acting primary, the node is not in primary mode and has no promotion, relocation, replication operation, accepted write or acked write, so a restart from the store discards no write. |
| Rely | The other copies' replica permits share `sys_permits` with the primary's and need no primary mode (A10; A9 closed with it there, D64). |
| Guarantee | `system_reachable` ⇒ `system_guarantee_holds` (M26 LTS skeleton). |
| Guarantee | Acquire only when `¬ holds_doc_id_lock`; locked primary write requires hold (M27 / A5). |
| Guarantee | PrimaryReplicaSyncer send / ack / complete steps (M29); the resync starts in the promotion's blocked step (M94). |
| Guarantee | Peer-recovery file-phase and translog-phase steps (M30, M31; replaced in M96 by the per-target steps above). |
| Guarantee | Relocation steps (M32, replaced in M95 by the routing-driven steps above). |
| Guarantee | Assign / fail shard-copy routing steps (M33; the assign step was replaced in M97 by primary allocation and store recovery; the fail step promotes since M99, D48); no silent serve after fail. |
| Guarantee | Fail-node-copies step (M34; with promotion since M99). |
| Guarantee | Unassign shard-copy step (M35). |
| Guarantee | Reassign + start peer-recovery step (M36; replaced in M96 by replica allocation and per-target recovery). |
| Guarantee | Message bag send/deliver/drop/duplicate (M37 / A3); bag steps do not grant ack. |
| Guarantee | Stores and crashes (M101, D52; replaces M38's in-place restore): each copy has a store (`sys_stores`) with its last commit (`capture_baseline`: flushed Lucene, processed checkpoint, max seqno, max unsafe auto-id timestamp), and `system_durable_store` adds the synced part of the copy's own translog. The flush syncs the whole translog and commits; periodic syncs sync a live copy's whole translog; the after-write sync syncs the primary's translog up to its location. `sys_crash_primary` and `sys_crash_replica` fire in any state for a live assigned copy, write its durable translog into its store and mark it crashed; the primary's crash also ends the acting primary and resets the node's memory, and clears the engine's write sets; the run's history and ack record survive (M103, D54); a restart from a store of the copy's own line keeps the acked writes whose operation the store holds (M104, D56; other stores O19). A promotion closes the acting primary it replaces in the same way (M102, D53). A crashed copy takes no step until it restarts from its store (M102, `sys_restart_from_store`): the engine opens on the commit, replays each store operation above the commit's local checkpoint once with origin LOCAL_TRANSLOG_RECOVERY, flushes into the store and fills gaps, and the copy becomes the acting primary of a new shard at the routing term. Reachable invariant `system_crashed_ok`: the acting primary is live and only assigned ids crash. |
| Guarantee | Stale CS view / adversary RMW / rmw-from-view (M39 / A13); stale success refused; no silent ack. |
| Guarantee | Refined Predicates over System (M40): acked / refreshed_for / serving_* / visibility / OCC. |
| Guarantee | T3 on reachable (restated M92, see Safety / T3). Since M101 a crash ends the primary and clears its uid locks (`crash_resets_primary_node`). Since M102 a restarted copy writes at the routing term the master raised when it allocated the copy again (D53); Since M103 T3 holds over the run's history across crashes and restarts (`seqno_occ_on_history`, A6). |
| Guarantee | T2 on reachable + serving-realtime / crash breaks acked-live (M42). |
| Guarantee | T1 on reachable + serving-search / refreshed_for bridge (M43). |
| Out of scope | Lucene segment/merge fidelity (Phase G non-goal). |

## Auto_Id (M45)

| Role | Claim |
| --- | --- |
| Guarantee | Well-formed ⇒ maxUnsafe ≤ maxSeen; both ≥ unset (-1). |
| Guarantee | `update_auto_id_timestamp` raises maxSeen; raises maxUnsafe iff unsafe. |
| Guarantee | Retry ⇒ `may_have_been_indexed_before` true and bumps maxUnsafe. |
| Guarantee | Non-retry ⇒ may-have iff maxUnsafe ≥ ts; advances seen only. |
| Rely | Callers only pass ts ≥ -1; append-only strategy in M46. |

## Auto_Id strategy (M46)

| Role | Claim |
| --- | --- |
| Guarantee | No auto-id ⇒ `plan_auto_id_index_mode` is None (no append-only). |
| Guarantee | Retry with auto-id ⇒ Lucene_update_document. |
| Guarantee | Fresh auto-id (maxUnsafe < ts) ⇒ Lucene_add_document / optimize. |
| Guarantee | Primary accept advances `pes_auto_id` via `primary_auto_id_step`. |

## Engine_NoOp (M54)

| Role | Claim |
| --- | --- |
| Guarantee | Fresh NoOp installs seq in Lucene tombstone set (when not already processed). |
| Guarantee | From-translog origin skips translog append; otherwise appends and records seq. |
| Guarantee | `inner_noop` always yields `lcp_has_processed` for the NoOp seq. |
| Rely | `fillSeqNoGaps` uses primary-origin NoOps then sync persisted (M70 System wire). |

## Operation_Origin (M53)

| Role | Claim |
| --- | --- |
| Guarantee | `origin_is_recovery` ⇔ PEER_RECOVERY ∨ LOCAL_TRANSLOG_RECOVERY. |
| Guarantee | Tragic document failure ⇔ REPLICA ∨ PEER_RECOVERY ∨ LOCAL_RESET. |
| Guarantee | LOCAL_TRANSLOG_RECOVERY is recovery but not tragic. |
| Guarantee | Recovery origins do not throttle (`origin_may_throttle`). |
| Rely | Primary requests use `Origin_primary`; non-primary ops carry replica/recovery/reset origin. |

## Auto_Id commit userData (M47)

| Role | Claim |
| --- | --- |
| Guarantee | Commit userdata = maxUnsafe; restore sets seen=unsafe=ts. |
| Guarantee | The commit records maxUnsafe (`capture_baseline_fields`, M101); a restart from the store loads it (`restarted_primary`, M102). |
| Guarantee | Propagate-from-primary raises maxUnsafe/maxSeen via max. |

## Safe_Commit (M48)

| Role | Claim |
| --- | --- |
| Guarantee | Found safe commit (matching UUID) has max_seq_no ≤ GCP. |
| Guarantee | Nonempty list always yields Some (fallback oldest). |
| Guarantee | recovery_starting_seq_no = localCheckpoint + 1. |

## trimUnsafeCommits (M49)

| Role | Claim |
| --- | --- |
| Guarantee | If tip already safe, trim is a no-op. |
| Guarantee | If tip unsafe and safe ∈ commits, trimmed tip = safe. |
| Guarantee | find_safe_index_commit returns only commits with max_seq_no ≤ GCP. |

## Safety / T3 (M18)

| Role | Claim |
| --- | --- |
| Guarantee | `seqno_occ_correct` — one step: accept iff OCC on the resolved current version; reject unchanged; accept assigns seqno. |
| Guarantee | `seqno_occ_correct_on_reachable` (M92) — on reachable states, a CAS write (internal, MATCH_ANY) is accepted iff the last accepted write to its id since the last crash or primary change (M94, D23) is an index with that seqno and term; with none, iff the version restored by the crash or held by the promoted engine matches (`seqno_occ_unwritten_on_reachable`). |
| Guarantee | Accepted writes (M92): seqnos unique, terms monotone in seqno and at most the operation term; a newly accepted write carries the operation term (`accepted_write_uses_operation_term_on_reachable`); the operation term never decreases. |
| Guarantee | CAS with another primary term rejects. |
| Guarantee | `seqno_occ_on_history` (M103) — on reachable states, a CAS write (internal, MATCH_ANY) naming (s, t) is accepted iff the run's history has an index of its id with seqno s and term t whose version is the id's current one. For any version type, acceptance needs such a write (`seqno_occ_accept_names_history_write`). A CAS naming a history write w is accepted iff w indexes the id and is its current version (`seqno_occ_names_history_write`); one naming no history write is rejected (`seqno_occ_unknown_rejected`). |
| Guarantee | `system_current_version_in_history` (M103) — on reachable states, the current version of every id is the version of a history write: by `system_provenance_ok`, every version map entry, Lucene doc value and translog operation of the primary engine, every replica engine and every store comes from the history. |

## Safety / T2 (M19)

| Role | Claim |
| --- | --- |
| Guarantee | `acked_realtime_get_visible_on_reachable` (M90) — on reachable states, every write acked since the last crash or failover takeover (M94; a relocation keeps the history, M95): realtime get returns its result or that of a later accepted write to the same id. |

## Safety / T1 (M20)

| Role | Claim |
| --- | --- |
| Guarantee | `acked_refreshed_search_visible_on_reachable` (M91) — on reachable states, every write acked and covered by a later EXTERNAL refresh since the last crash or failover takeover (M94; a relocation keeps the history, M95): EXTERNAL search returns its result unless a later write to the same id was accepted. |
| Guarantee | IMMEDIATE refresh after index exposes doc on EXTERNAL. |
| Guarantee | Since M107 an acked IMMEDIATE or WAIT_UNTIL write needs no refresh premise while reads are allowed (Safety / refresh policies). |

## Safety / ack and replication group (M93, FIDELITY_GAPS A3)

| Role | Claim |
| --- | --- |
| Guarantee | `acked_write_replicated_or_removed` — on reachable states, an acked write's operation may ack, and every copy in its sampled group has processed the write's seqno on its own engine or was removed from in-sync by the master and retired. |
| Guarantee | `acked_write_on_in_sync_copies` — every sampled copy the master still lists in-sync has processed an acked write. Since M113 the primary's tracker keeps a removed copy until it applies the master's routing, as Java's does, so the theorem reads the master's in-sync set (D65). |
| Guarantee | `system_step_ack_event` — a write is acked only by a step where `system_ack_ok st w` holds; `no_ack_right_after_mark_primary` — not right after the primary op while any other in-sync copy exists. |
| Rely | Copies that become in-sync after the group was sampled are not covered (B11, B12). Since M96 such a copy got there through its recovery, and once tracked and in the routing it is a target of every later write. Acks since the last crash (A6) or failover takeover (D23); a relocation keeps them (D26). Since M112 every started copy, not only the sampled ones, has processed every acked write, and a takeover by a started copy of the line keeps them as kept writes (Safety / failover). |

## Safety / replica durability (M100, FIDELITY_GAPS A5)

| Role | Claim |
| --- | --- |
| Guarantee | `acked_write_durable_on_replicas` — on reachable states, an acked write's operation may ack, and every copy it targeted finished its own after-write action for the write, and when that action was REQUEST the copy's translog holds the write's own op at a synced location (`replica_holds_durably`), or the copy was removed and retired (since M113 the primary's tracker keeps it until the routing update, D65). |
| Guarantee | `a5_replica_durability_witness` — for copies p ≠ r under REQUEST: (1) a reachable state where r has applied the write and its action waits for the sync, so r cannot answer and the write cannot be acked; (2) a reachable state where the write is acked, r is replicated, r holds the write durably, and the acting primary p has its own REQUEST action for the write (M106); (3) a reachable state where r has answered, so the replication operation may ack, but p's REQUEST action waits for its sync and the write cannot be acked (M106). The run starts from `a4_recovery_witness` (3). |
| Rely | Durable means synced in the copy's translog; since M102 a crashed copy that the master allocates as primary restarts from it (A6). Since M106 the primary's after-write action is the write's own (Safety / primary durability). |

## Safety / crashes (M101–M105, FIDELITY_GAPS A6)

| Role | Claim |
| --- | --- |
| Guarantee | `crash_enabled` — the acting primary, and every other live copy the master assigned, can crash in any state. |
| Guarantee | `crash_keeps_durable_stores` — the step that crashes or closes a copy adds exactly that copy to `sys_crashed_copies` and leaves `system_durable_store` unchanged for every copy. `crash_resets_primary_node` — when that copy is the acting primary, either the step leaves no acting primary and resets the engine, tracker, permits, uid locks, promotion, relocation, realtime map, listeners, max-seqno-of-updates, after-write actions and replication operations, or it is the hand-over to another started routing primary (M102). |
| Guarantee | `crashed_copy_inert` — on reachable states, a step keeps a crashed copy crashed and not the acting primary, and leaves its engine entry and durable store unchanged, unless it is the copy's restart from its store (M102): the copy is the routing's initializing primary, no copy acts as primary, and the restart replays each store operation above the commit's local checkpoint once. |
| Guarantee | `a6_crash_durability_witness` — with one copy p under ASYNC: (1) a reachable state where a write is acked with no sync, and a crash after which p's store holds neither the write's operation nor its document; (2) the same with a periodic sync before the crash, after which p's store holds the operation. |
| Guarantee | `existing_store_primary_enabled` (M102) — with no routing primary and no active copy, the master can allocate any in-sync id as primary under that id, at the next term, keeping the in-sync set. `restart_from_store_enabled` — the routing's initializing primary, crashed, with a non-empty in-sync set and no acting primary, can restart when its replay set is finite; `reachable_restart_enabled` (M105) — on reachable states it always is (`system_translogs_finite`, resolves O21). |
| Guarantee | `crashed_in_sync_copy_restarts` (M105) — on reachable states with no routing primary, no started copy and no acting primary, a crashed in-sync copy can be allocated as primary from its store and restart in the next step. `crashed_copy_restart_keeps_acks` — when the copy is of its own line, that restart keeps every write of the ack record whose operation its store holds, and a realtime get returns it or a later kept write of its id. |
| Guarantee | `restart_replays_store` (M102) — on reachable states, a step that brings a crashed copy back is its restart from the store. Afterwards the copy acts as primary at the routing's term with primary terms at that term; its translog has the store's operations in the next generation; every operation in the store is processed; a document that no replayed operation names has the commit's content and metadata; and the store's commit has the engine's documents. |
| Guarantee | `a6_restart_witness` (M102) — with one copy p: p acks a write of d and syncs its translog, p's node crashes, the master fails p (still in-sync as the last copy) and allocates p from its store at a higher term, p restarts and a realtime get of d returns the acked write again; p then finishes its recovery, is started and activates, and accepts a new write at a higher term than the acked one. |
| Guarantee | `history_keeps_writes`, `ack_record_in_history` (M103) — no step removes a write from the history (`sys_history`) or the ack record (`sys_ack_history`); the engine's accepted and acked writes lie inside them, and every acked write is in the history. |
| Guarantee | `history_seqno_term_unique`, `primary_mode_entry_above_history`, `writes_after_primary_mode_ends_use_higher_term`, `writes_after_crash_use_higher_term` (M103) — on reachable states no (seqno, term) names two writes of the history; a copy enters primary mode only at an operation term above every history term; once a copy is out of primary mode, as after the acting primary crashes or is closed, every write that enters the history has a higher term than every write already in it. |
| Guarantee | `a6_history_witness` (M103) — with one copy p under ASYNC: p acks a write w of d with no sync and crashes, so p's store lacks w's operation; the ack record keeps w; after the restart p accepts a write w2 of d with w's seqno at a higher term; both are in the history, d's current version is w2's, and a CAS naming w's seqno and term is rejected. |
| Guarantee | `restart_keeps_durable_acks` (M104) — on reachable states, when a crashed copy whose store is of its own line restarts, every write of the ack record whose operation is in that store becomes a kept write, and a realtime get on the restarted primary returns it or a later kept write of its id. `restart_keeps_committed_acks` — the same premise holds for every acked write the store's commit shows (`store_commit_has_op`). |
| Guarantee | `kept_write_realtime_visible`, `kept_write_search_visible` (M104) — on reachable states, a realtime get of a kept write's id returns it or a later write of its id that the engine kept or accepted; once the acting searcher has run an external refresh (M108; after a restart, the post-recovery refresh), a search returns it unless such a later write exists. |
| Guarantee | `acked_request_write_durable_in_replica_stores`, `acked_request_write_survives_replica_crash` (M104) — on reachable states, a live copy other than the acting primary that an acked write targeted and the master lists in-sync (since M113, D65) has finished its after-write action, and under REQUEST its durable store has the write's operation, which a crash of that copy keeps in its store. |
| Guarantee | `a6_async_replica_loss_witness` (M104) — with copies p and r under ASYNC: r applies a write and answers before any sync, the write is acked, and r's crash leaves r's store without the write's operation. `a6_restart_witness` part 2 — the restart of p from a store with a synced ack keeps the write, a realtime get returns it, and after the post-recovery refresh a search returns it. |
| Rely | The primary's crash clears the engine's write sets, so T1 and T2 over the engine's acked writes cover acks since the last crash or primary change; across a restart they hold for the kept writes of a store of the copy's own line (M104), and across a takeover for the writes the promoted engine covers (M108); restarts of other stores keep nothing (O19, B9–B11). The primary's own REQUEST durability is A7's (Safety / primary durability, M106). The restart's global checkpoint is `NO_OPS_PERFORMED` (O20); the gap no-ops have no translog entries (B8). |

## Safety / primary durability (M106, FIDELITY_GAPS A7)

| Role | Claim |
| --- | --- |
| Guarantee | `reachable_acked_request_primary_synced` (Restart_Durability) — on reachable states, an acked write whose primary action was built under REQUEST has the action's location holding the write's operation in the primary's translog, synced there. |
| Guarantee | `acked_request_write_durable_on_primary` — on reachable states, such a write's operation is in the acting primary's durable store. `acked_request_write_survives_primary_crash` — a step that crashes the acting primary leaves the operation in its store. |
| Guarantee | `acked_request_write_kept_by_primary_restart` — when the acting primary's store is of its own line, the primary crashes, stays crashed for any number of steps and then restarts, the restart keeps the write, and a realtime get returns it or a later kept write of its id. `crash_keeps_own_store`, `crashed_keeps_own_store` — a copy that crashes, or stays crashed, keeps its store of its own line. |
| Guarantee | `failed_primary_after_write_not_acked` — on reachable states, a write whose primary action failed its sync or refresh is not acked. `failed_primary_after_write_stays_failed` — a step keeps a failed action failed, or drops every action. |
| Rely | The guarantee is for actions built under REQUEST: Java fixes `sync` in the action's constructor, so a write whose action was built under ASYNC is not synced even if the durability is REQUEST at its ack. Since M107 `needs_refresh` and the refresh step follow the write's policy (Safety / refresh policies); a write holds no permit of its own (A10, O7); Java's engine failure after an fsync failure is left to the crash and shard-failure steps (B19). |

## Safety / failover (M108–M112, FIDELITY_GAPS A9, closed)

| Role | Claim |
| --- | --- |
| Guarantee | `takeover_reads_promoted_engine` — after a takeover by a copy, the acting searcher is a searcher over that copy's own Lucene store, reads are allowed, no listener waits, and a search shows nothing until the next external refresh. |
| Guarantee | `takeover_keeps_covered_writes` — on reachable states, a takeover keeps every history write that the promoted engine covers (its realtime get and Lucene show the write, or a later history write of its id, at a seqno at or below its maximum), and a realtime get on the new primary returns it or a later kept write. `kept_write_search_visible` gives T1 for them after the new primary's next refresh. `a4_failover_witness` — the acked write the promoted copy applied is kept by the takeover. |
| Guarantee | `system_msu_ok` (Failover, M109) — on reachable states, the primary's MSU and the MSU each replication request carries cover every earlier accepted write on the write's document (I1) and, for a delete or an index of a live document, the write itself (I2); a copy that applied a write holds at least the MSU its request carried. `replicated_write_msu_covers_earlier_writes`, `replicated_write_msu_below_seq_no` — I1 and I2 as theorems. |
| Guarantee | `replica_append_only_has_no_gap` — a copy that takes the append-only path for a replicated write has applied every earlier accepted write on its document, and the document was not live before it. `replica_no_append_only_after_later_write` — a copy that applied a later write on the document does not take it. `a9_msu_witness` — reachable states with each theorem's premises. |
| Guarantee | `system_line_copies_ok` (Line_Copies, M110) — on reachable states, each copy in `sys_line_copies` processed no seqno above the primary's max; for each document on which it processed a write of the line, it resolves the version of the latest such write and its realtime get and Lucene show it; for each other document it resolves the line's restored version and covers the line's kept writes; its MSU covers the earlier writes of every write it processed. `system_engines_ok`, `system_line_base_ok` — every engine and store is well formed, and the line's restored versions and kept writes are below its writes. |
| Guarantee | `line_copy_covers_processed_writes`, `line_copy_covers_acked_writes`, `line_copy_covers_kept_writes` — such a copy covers every accepted write it processed, every acked write it processed and every kept write of the line. `promoted_copy_in_new_line` — a copy that takes over is a copy of the line it starts. `a9_msu_witness` (4), `a4_failover_witness` (3), `a9_line_copies_witness` — reachable states with each theorem's premises, and a takeover that leaves out a copy that processed a write the new primary did not. |
| Guarantee | `system_started_copies_ok` (Started_Copies, M111) — on reachable states, a retired copy is in neither the master's in-sync set nor its initializing copies; started copies and relocation targets are assigned; an initializing copy other than the routing's primary has a recovery only while the acting primary's pending term is at least the routing's; in replica mode nothing is accepted, replicated or acked, and with an acting primary no such copy has a recovery; in primary mode the tracker tracks every started copy, the acting primary and a relocation target while the master has them in-sync or initializing, and every such copy whose recovery finalized. |
| Guarantee | `retired_copy_never_started`, `replica_mode_writes_nothing`, `primary_tracks_started_copies` — the invariant's parts as theorems. `new_replication_targets_started_copies` — the step that creates a write's replication operation targets every started copy other than the acting primary. `a9_started_copies_witness` — a reachable step whose new operation targets the one started replica, a reachable retired copy, and a reachable state in replica mode. |
| Guarantee | `acked_copies_ok` (Acked_Copies, M112) — on reachable states, each write's replication operation targets every started copy and every tracked initializing copy other than the routing's primary, all without the acting primary, unless that copy has processed the write; and each of those copies has processed every acked write. `acked_write_on_started_copies`, `acked_write_on_tracked_copies` — the second part as theorems. |
| Guarantee | `takeover_keeps_acked_writes` — on reachable states, a takeover by a started copy of the line other than the acting primary keeps every acked write and every kept write as a kept write. `takeover_acked_writes_visible` — after that step, a realtime get on the new primary returns each of them or a later kept write of its id; `kept_write_search_visible` gives T1 once it has refreshed. `relocation_keeps_acked_writes` — a relocation handoff keeps every acked write acked, with T2 on the target. `a4_failover_witness` (4) — a reachable state with an acked write where the takeover by a started replica of the line is a step; (5) — after the takeover and the new primary's refresh, a search returns the acked write's content. |
| Rely | M111's four step premises are Java's orders (D63): a fail-shard or mark-stale completes only once the master has the copy neither in-sync nor initializing (the master's term check is not modelled, B13); both activations of primary mode need the tracker's in-sync set to hold the master's; the primary starts only as a primary; a peer recovery starts only from a source at the routing's term. M112 adds no premise (D64); its copies join only by peer recovery, which copies the primary's engine when tracking starts (D31, B11), as a relocation's source, or when the master starts a tracked copy. Only the line's copies are claimed (D60, D62): a copy outside the set needs Java's rollback and resync (B9, B10), and a recovery target copies the primary's engine in one step (B11). The MSU invariants are over the current line's writes; the permit step's free MSU marker and the global `sys_msu` remain (B3). Replica searchers and refreshes are not modelled (B18), so the promoted searcher claims less visibility than Java's. |

## Safety / refresh policies (M107, FIDELITY_GAPS A8)

| Role | Claim |
| --- | --- |
| Guarantee | `system_refresh_policies_ok` (Restart_Durability) — on reachable states, while reads are allowed, a primary action whose write's policy is not NONE and whose refresh finished without failing has its write refreshed, and so does every acked write whose policy is not NONE. |
| Guarantee | `finished_refresh_covers_write_on_reachable`, `acked_refresh_policy_refreshed_on_reachable` — the invariant's two halves as theorems. `acked_refresh_policy_search_visible_on_reachable` — on reachable states, while reads are allowed, the EXTERNAL search of an acked IMMEDIATE or WAIT_UNTIL write returns its result unless a later write to the same id was accepted; the index corollary returns its content. |
| Guarantee | `system_refresh_without_after_write_blocks_ack`, `system_pending_refresh_blocks_ack` — a write whose policy is not NONE is not acked with no primary action or with its refresh pending. |
| Guarantee | `a8_refresh_policy_witness` — for each policy other than NONE, on a one-copy index under ASYNC: (1) a reachable state where the write's refresh is pending, reads are allowed, the write is not refreshed and it cannot be acked; (2) a later reachable state where it is acked, reads are allowed and search returns its content (WAIT_UNTIL after a shard refresh, IMMEDIATE after its own); (3) a reachable state with every premise of `finished_refresh_covers_write_on_reachable`. |
| Rely | WAIT_UNTIL's coverage is the ghost `sys_refreshed_writes` (an external refresh since the write), not the listener list or `rls_synced_through` (B18). While reads are not allowed nothing is claimed; Java answers WAIT_UNTIL listeners at once then, and the post-recovery refresh covers every accepted write. One listener set for the acting primary, since M108 a promoted copy's own; replica refresh changes no searcher and unpromotable shards are not modelled (B18). |

## Safety / index creation witnesses (M97, FIDELITY_GAPS A4)

| Role | Claim |
| --- | --- |
| Guarantee | `index_created_witness` — for any term t and copy p there is a reachable `one_copy_state p (t + 1)`: p is the routing and acting primary at t + 1, serving and in-sync in the routing and in the tracker, the tracker is in primary mode at GCP `NO_OPS_PERFORMED`, listeners are enabled, nothing has been written. The run: from the initial state at t, the master allocates p, the node recovers it from the empty store and runs the post-recovery, the master starts it, p activates. |
| Guarantee | `a4_reallocation_witness` — for p ≠ p2 there is a reachable state where p is failed, p2 is the routing and acting primary, the routing and operation terms are t + 2, and the in-sync set is empty: p is allocated and recovered from its store, fails before it starts, which does not raise the term (M99), and p2 is allocated from an empty store and recovered. |
| Guarantee | `a4_last_copy_failure_witness` — there is a reachable state where the only, started copy p has failed, there is no primary and no active copy, p is still the only in-sync id, the routing term is t + 2 because it rose at p's failure (M99), and every state reachable from it has a non-empty in-sync set. |
| Rely | Non-vacuity only. Every witness that writes starts from `index_created_witness`: the T1–T3 witnesses since M98, and the A4 recovery, A3, failover and relocation witnesses since M97, so the T3, recovery, failover and relocation witnesses need a positive term. |

## Safety / recovery witness (M96, FIDELITY_GAPS A4)

| Role | Claim |
| --- | --- |
| Guarantee | `a4_recovery_witness` (1) — for copies p ≠ r there is a reachable state where r is a replica the master allocated, its recovery is tracked, r is a replication target and r is not in-sync in the tracker. |
| Guarantee | `a4_recovery_witness` (2) — a reachable state where r's recovery is marking, r is in-sync in the tracker, the master still lists r as initializing and r is not in the master's in-sync set. |
| Guarantee | `a4_recovery_witness` (3) — for a positive term t, a reachable `two_copy_state p r t`: p is the routing and acting primary at term t, p and r are serving and in-sync in the tracker and the routing, r's recovery from p is done and no other copy has a recovery, the used allocations are p and r, r is a copy of the line (M110), nothing has been written. The run: the index is created with p as its started and activated primary (`index_created_witness`, M97), the master initializes r, p applies the routing, r's recovery starts, tracks, marks, finalizes and completes, the master starts r. |
| Rely | Non-vacuity only. `a3_replication_witnesses` and `a4_failover_witness` start from (3); no write happens before r's recovery here (the relocation witness has one), the mark never waits, and no two recoveries run at once. |

## Safety / failover witness (M94, FIDELITY_GAPS A4)

| Role | Claim |
| --- | --- |
| Guarantee | `a4_failover_witness` (1) — for copies p ≠ r there is a reachable state with an acked write of d (content c, seqno 0, term t) and a state reachable from it where r is the routing and acting primary, p is failed, the routing and operation terms are t + 1, the tracker is in primary mode with r in-sync, and realtime get of d returns c. The run starts from `a4_recovery_witness` (3) (M96): p writes, r applies, the write is acked, the master fails p and promotes r in one routing change, which raises the term to t + 1 (M99), r takes over and runs its blocked section. |
| Guarantee | `a4_failover_witness` (2) — there is a reachable state where r is the routing and acting primary at operation term t + 1 and has accepted a write of d conditional on (seqno 0, term t), at term t + 1 with seqno 1, and realtime get of d returns its content. The CAS passes only because r's engine holds p's write at (0, t). |
| Rely | Non-vacuity only. Survival of acked writes across a takeover by a started copy of the line is `takeover_keeps_acked_writes` (M112, Safety / failover); parts (3)–(5) of the witness reach its premises. |

## Safety / relocation witness (M95, FIDELITY_GAPS A4)

| Role | Claim |
| --- | --- |
| Guarantee | `a4_relocation_witness` (1) — for copies p ≠ q there is a reachable state with an acked write of d (content c, seqno 0, term t) and a state reachable from it where q is the routing and acting primary, p has left the routing, no relocation is recorded in the routing or on the node, the routing and operation terms are still t, the write is still acked, p's engine has processed it, the tracker is in primary mode with q in-sync, and realtime get of d returns c. The run: p writes and acks, the master relocates p to q, p applies the routing, q recovers from p (start, tracking, mark, finalize), p blocks, drains, starts and completes the handoff, q's recovery completes, the master completes the relocation (M96). |
| Guarantee | `a4_relocation_witness` (2), (3) — reachable states with the relocation drained and with the handoff started, so `relocation_blocks_writes` constrains reachable states. |
| Guarantee | `a4_relocation_witness` (4) — there is a reachable state where q is the routing and acting primary at operation term t and has accepted a write of d conditional on (seqno 0, term t), at term t with seqno 1, and realtime get of d returns its content. |
| Guarantee | `a4_relocation_witness` (5) (M96) — a reachable state with the acked write where q's recovery is tracked, q is a replication target and not in-sync, and q's own engine has processed the write. |
| Rely | Non-vacuity only. The history carries over because the target's primary engine is the source's (D26, O6); q's own engine from (5) is not installed at the handoff. |

## Safety / Phase-F independence (M24)

| Role | Claim |
| --- | --- |
| Guarantee | T3 OCC predicate ignores recovery/promotion fields. |
| Guarantee | The ack condition ignores the relocation field (`system_ack_ok_ignores_relocation`, System). The M24 T2 and T1 independence lemmas went with the predicates they were about (M90, M91). |
