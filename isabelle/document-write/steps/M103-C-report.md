# M103-C report

Contract: the run's write history and ack record survive every crash, and T3
holds over the whole history (`doc/contracts/status.md`: Safety / T3, Safety /
crashes; System stores and crashes). `sys_history` holds every write a primary
accepted and `sys_ack_history` every write a client saw acked; no step removes
from them (`history_keeps_writes`), and the engine's accepted and acked writes
lie inside them (`ack_record_in_history`). On reachable states no seqno and
term name two writes of the history (`history_seqno_term_unique`): as in Java,
where the master raises the term when it initializes or promotes a primary and
a restarted shard starts at the index's term, a copy enters primary mode only
at an operation term above every history term
(`primary_mode_entry_above_history`), so once a copy is out of primary mode,
as after its crash or close, every later write has a higher term than every
earlier one (`writes_after_primary_mode_ends_use_higher_term`,
`writes_after_crash_use_higher_term`). Every version the primary engine, a
replica engine or a store holds comes from the history (`system_provenance_ok`),
so a compare-and-set is accepted only when its seqno and term name an index of
its id in the history that is the id's current version, and under internal
versioning with no expected version exactly then (`seqno_occ_on_history`). A
write acked under ASYNC and lost at the crash stays in the ack record, and
after the restart a compare-and-set naming it is rejected although its seqno
was given out again at a higher term (`a6_history_witness`). A6 stays open
(D52, D54): T1 and T2 across restarts for the acks Java keeps, and REQUEST
against ASYNC on replica stores, are M104 (O19); O20, O21 and B8 are open.
