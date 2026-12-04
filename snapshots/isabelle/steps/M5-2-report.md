# M5.2 report: the removal tails as a primary component

Done. Commits: Java notes 415079d, A3 for index ids 1a76b61, theories (one each) `Removal_Tails_Contract` (rules, rely, guarantee), `_Rely` 20a267b, `_Steps` f33c137, `_Guarantees` 112ec77, documents 4843ec7; this report
follows. No `JAVA_ISSUES.md` entry. The closure of `Removal_Tails_Guarantees` is data-level only (Contract_Events, Boundary_Events, Repository_Data*, Blob_Container): no monolith theory, no other component. No existing theory changed (only `ROOT`; `Boundary_Events.thy` not touched).

## Built
- `Removal_Tails_Contract`: state `'view removal_shared` (store, opaque `removal_view` the component never changes), `removal_record` (list as received: `removal_list_blobs`, `removal_list_containers`, fixed; work left:
  `removal_blobs_left`, `removal_containers_left`), `removal_local` (records keyed by a number, ghost `removal_received`), events `Finalize_list_received`, `Delete_list_received`, none out. Locale `removal_tails` fixes the parameter
  `protected_blobs`. Rules: `removal_create_record`, `removal_remove_blob`, `removal_list_container`, `removal_finish_record`; `removal_step`, `removal_initial`, `removal_rely`, `removal_guarantee`, `sublocale removal: labelled_rely_guarantee`.
- `_Rely`: `removal_guarantee_after_rely`. `_Steps`: one `*_guarantee` lemma per rule, `removal_step_guarantee`. `_Guarantees`: the three obligations, `removal_guarantee_holds`, `dc_g1_removal_names_listed`,
  `dc_g2_removal_keeps_protected`, `dc_g2_protected_blob_stays`, `dc_g3_record_received`, `dc_g3_created_by_receive`, `removal_record_fixed`, `dc_g6_removal_frame`, `dc_g6_remove_absent_blob`,
  `dc_g6_shared_blob_second_removal`, `dc_g6_removals_commute`.

## Footprint
Local: the removal records (any number) and the ghost of received lists. Shared, read and written: the blob store (remove one blob, list one container). Shared, read only by the parameter: `removal_view`. Events: the two lists in, nothing out.

## Rely, and what the composition must prove (the specification of the system-level protection clause)
Write `P` for `protected_blobs`. "Environment step" means any step of any other component, or any operation started since the list was fixed.
| Conjunct | Id | The composition must prove | From |
| --- | --- | --- | --- |
| locale assumption `protected_blobs_shrink_on_removal` (P of a store with blobs removed is within P) | none | the real P is a closure of roots computed from data, records and statuses (`blob_closure`, `reachable_blobs`): removing blobs only shrinks the closure | M5.4 by construction of P |
| guard of both receive rules: list and present blobs of listed containers are outside P at receipt | FN-G5, DC-G1 | the emitted list is outside P at the emission step: data side `fn_g5_cleanup_list_unreferenced`, `dc_g6_removals_unreferenced`, `dc_g1_removals_fixed`; in-flight side: nothing started since the commit protects a listed blob (see "for M5.4") | FN, DC, SIP-G3, SH-R1 |
| `rely_removal_listed_blobs_unprotected` (blob left, not in P, stays out of P) | DC-G2, DC-R6, DC-R4 | every other step keeps it. RP publish: data is the caller's, built on the safe data (`rp_g6_commit_built_on_safe`), which does not name a listed blob. FN/DC data: new references are fresh (A3, `rely_finalize_fresh`) or already in the safe data. SH: a new shard record's history is a shard generation blob of the safe or in-flight data, never a replaced one (`rely_shard_history_stays`, SIP queueing, SH-G6/DC-R7). RS: a restore reads blobs of a remaining snapshot, never a listed one (DC-R3, SIP-G7, RS-G3). A derived name (`snap-S`, `meta-S`) comes back only if S is reused: DC-R4, open across sessions | RP, FN, DC, SH, RS, SIP, A3 |
| `rely_removal_container_blobs_unprotected` (present blob of a container not yet listed, not in P, stays out) | DC-G2, DC-G6 | the container is of an index the safe data no longer names, and no operation that names the index id exists afterwards: `removed_containers`, A3 for index ids (D13), SIP-G3 | DC, A3, SIP |
| `rely_removal_containers_unwritten` (absent blob of an unlisted container stays absent) | DC-R6 | no step of any component creates a blob under an index id that the safe data does not name: SH-G2 confinement (shard blobs are named by the shard's index id), FN's index metadata blobs, DC's rewritten shard generation blobs (shards of surviving indices only), A3 for index ids | SH, FN, DC, A3 |
The other conjunct-free facts: a record's work and list are local (no environment step touches them), so DC-G1 (local), DC-G3, the independence of records and the fixed list need no rely.

## Proved (through the three obligations)
DC-G1 local half (`dc_g1_removal_names_listed`: a step that changes the store removed a blob named by a record's list or inside its containers), DC-G2 (`dc_g2_removal_keeps_protected`: no step changes a blob of P), DC-G3 (a record exists only for a received list, created by the step that receives it), DC-G6 local
(frame, absent blob, shared blob, commutation), the list is fixed and the work left never exceeds it (`removal_record_fixed`). **DC-G2 is suspiciously easy:** it is the rely restated, as designed (the content is the table above, not the proof); `dc_g3_*` is by construction; I record it and stop.

## Modelling decisions and abstractions
- The protected set is an opaque function of `'view removal_shared`; the composition instantiates `'view` and `protected_blobs`. One assumption on it (shrinks on removal). Records are keyed by a number (`nat`), not by operation, so overlapping tails of any operations coexist.
- The rely is stated on each record's *work left*: a blob left (even absent) and the present blobs of a container not yet listed. It is as weak as the proof allows: nothing about the view, blobs of no record, or a container after its listing.
- Container drop: one listing effect (`list_blobs_by_prefix` over `blob_index`), found blobs join the record, then ordinary removals. An absent container finds nothing (S3 lists nothing, FS throws and the tail logs). Abstraction: one listing for a paged one, covered by `rely_removal_containers_unwritten`.
- One blob per step in any order covers the bulk call of the Java (batches, a failure in the middle). A finished record is dropped when nothing is left. A failed removal has no step. Initial shared state is arbitrary.

## Java answers (details in `M5-2-java-notes.md`)
1. **Index ids (D13): confirmed fresh.** `RepositoryData.resolveNewIndices` (RD 584-598) reuses an id only while the name is in the data or in flight, else `UUIDs.randomBase64UUID()`; the clone refresh also mints one (SS 1324). A3 in `README.md` section 5 now names index ids. No issue.
2. **Tails overlap, in every combination.** The finalize tail is one task after the response; a delete tail is up to `2 + containers` tasks after the response, in any order; the next operation starts as soon as the response is processed. A finalize and a following delete share `index-<N>` names; no-op for the second remover.

## Contract text wrong or missing (ids untouched)
- DC-G1/G2 "one blob per step": the Java uses bulk calls and a container drop that lists when it runs; the contract has no listing effect and no rely that a container is not written into (now `rely_removal_containers_unwritten`).
- DC-G2 says the protected set is one clause: its parameterised form and the one assumption (shrinks on removal) are not in the contract. DC-G3 "the removals are not undone by anything later" is false for a derived name that is re-created (DC-R4).
- The window of 1000 generations (finalize) and none (delete) is noted in M5.1.

## For M5.4
- The receive guard holds at the *emission* step, but the lists are fixed at the commit and emitted after the report, and the next operation can start in between (the Java starts the tail in the same task, the model does not order it). M5.4 should treat a list that is fixed but not yet emitted
  as a record for the rely (a virtual record on the emitter's side), or prove the guard through the interval. Without it the guard is unproved for the in-flight half.
- Instantiate `removal_tails` with `'view` the shared state of the system and `protected_blobs` the real P; prove the assumption and the three conjuncts for every other component's step (the table). The emitter's events join `Finalize_list_received (Cleanup_list b)` with FN's `Emit_cleanup_list`, `Delete_list_received (Delete_cleanup_list b c)` with DC's `Emit_removal_list`.
- Names to reuse: `removal_rely`, `removal_guarantee`, `removal_unprotected`, `removal.reachable_state`, `dc_g2_removal_keeps_protected`.

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:21 elapsed time, 0:01:18 cpu time, factor 0.97`. No `sorry`.
