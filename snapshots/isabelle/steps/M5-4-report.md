# M5.4 report: the `protects` footprints of the finished components

Done. Commits: `Repository_Data_Footprints` 1d7fa80 (shared store lemmas), `Shard_Snapshotter_Footprint` 6996ee4, `Root_Protocol_Footprint` 1a4105a, `Finalizer_Footprint` 3f76dd9,
`Delete_Snapshots_Footprint` 11e9ae4, documents 03037a2; this report follows. No existing component theory, monolith theory or framework theory changed (only `ROOT`, `CONVENTIONS.md`,
`status.md`, `steps/README.md`). No `JAVA_ISSUES.md` entry. The **removal component protects nothing** (it removes), so it has no footprint; restore is M5.3's.

## Built, per component
Each theory proves the four facts: (a) where the footprint changes, (b) stability under the rely, (c) removal never grows it (`X_protects_removed`, and `X_protects_shrink_on_removal` in the form
of the locale assumption `protected_blobs_shrink_on_removal`, over `delete_blobs_effect`), (d) the stay conjuncts of the rely are **equivalent** to "the footprint blobs stay present" (an iff, so a
removal-only step that removes no footprint blob satisfies them, and conversely). Shared lemmas: `Repository_Data_Footprints` (`blobs_removed`, `reachable_blobs_stable`, `repository_data_at_stable`, ...).

| | SH `shard_protects records shared` | RP `root_protects local shared` | FN `finalize_protects local shared` | DC `delete_protects local shared` |
| --- | --- | --- | --- | --- |
| Is | per record, `record_relied_blobs`: generation blob read and its data blobs, the history's data blobs, the new generation blob and its data blobs (written or outstanding), the `snap-` blob and its data blobs | root blobs from the safe generation up; the blobs the safe data reaches (permanent); the blobs the write in flight's data reaches | shard results' closure and expected root and data until the data is built / the request sent; metadata blobs; new data's references; new root | expected root and data until the request is sent; new shard generation blobs; new data's references; new root |
| Reads local | records | `root_operation` | the position | the position |
| Reads shared | store only (content of the generation and `snap-` blobs of records) | register (`generation`), store (root of the safe generation, shard blobs the data names) | store (root of expected, shard blobs named) | store (same) |
| Changes at | start adds the new record's (`shard_protects_start`); generation write adds the new blob and the new stored files (`..._write_generation`); `snap-` write adds that blob; read, upload, report only shrink or keep | start adds the data's references (`root_protects_start`); the commit shrinks it (`root_protects_commit`: the references become the safe data); every other step keeps or shrinks | start; read adds `snapshot_metadata_blobs`; commit adds the new root; send shrinks to the new data's references, which it held (`..._send_write_index_gen`); report and emit shrink | start; each shard write adds that one blob (`..._write_shard_generation`); commit adds the new root; send shrinks to the new data's references, which old data plus new shard blobs held; report and emit shrink |
| Stable under rely | `shard_protects_stable_after_rely` (no guarantee needed) | `root_protects_stable_after_rely` (needs `root_guarantee`) | `finalize_protects_stable_after_rely` (needs `finalizer_guarantee`) | `delete_protects_stable_after_rely` (needs `delete_guarantee`) |
| Iff the rely | `rely_shard_history_stays_iff_protects` | `root_rely_stays_iff_protects` (roots, safe data, references) | `finalizer_rely_stays_iff_protects` (three conjuncts) | `delete_rely_stays_iff_protects` (two conjuncts) |

Data-level lemma worth knowing: `Delete_Snapshots_Footprint.reachable_blobs_remove_snapshots`: the new data reaches only what the old data reached plus the new shard generation blobs
(the retained entries' files were the old blob's). So the delete's send step takes on nothing new.

## What the rely did not say, and what needed a hypothesis (findings, components unchanged)
- **Marker generation blobs (SH).** `rely_shard_markers` (c) says a marker names an intact generation in the new state, which is a stay fact for a marker that remains, but it is not in
  `rely_shard_history_stays`. The footprint covers records only. M5.6 must add the blobs of `Init_marker ... (Shard_generation uuid)` (generation blob and its data) to the union, for as long as
  the marker is in the shared set, or show them inside the safe or in-flight data footprint. This is the one footprint whose stay obligation is spread over two conjuncts.
- **Stability needs the guarantee for RP, FN, DC.** The footprint of a position reads the store at roots the position must find present (expected root, shard results' roots, new data's references, safe root).
  The rely lets the environment create an absent blob (it only forbids replacing and, for FN/RP, writing metadata and root names), so on an unreachable state the set could grow. The lemmas take the
  component's guarantee as a hypothesis (`intact`, `finalize_results_ok`, `references_present`, `root_write_ok`): nothing outside the guarantee was assumed.
- **RP mark-corrupted.** The step would set `generation` to the corrupted sentinel and enlarge the roots part; it is excluded by the guarantee (`root_mark_repo_corrupted_unreachable`).
- **Listed but not emitted.** FN and DC at `Emit_cleanup_list` and `Emit_removal_list` have footprint `{}`, since no stay conjunct covers them. M5.2 asked that the list fixed at the commit be treated as a
  virtual removal record until emitted; the footprints do not do that, M5.6 must.
- Footprints hold names, not only present blobs (outstanding data blobs, the pending root, the metadata blobs not yet written); present blobs are what the rely keeps.

## Boundaries
No footprint needed another component's state. FN copies its shard results when it starts, SH reads no markers, the root protocol's register is its own. The restore's footprint needed no change.

## For M5.6
- `protected_blobs` of the system is the union of `shard_protects`, `root_protects`, `finalize_protects`, `delete_protects`, `restore_protects`, each on its component's view of the one store, plus the marker blobs above.
  The safe data is inside `root_protects`, so no separate term. Each `X_protects_shrink_on_removal` is the assumption for its part; the union follows by monotonicity, once the composite state
  has a single store field that each component's `X_store := ...` is a projection of.
- DC-G2 for each footprint: a step that satisfies the rely conjuncts removes no footprint blob (iff lemmas, one direction), and a removal list that avoids the union satisfies them (other direction).
- Names to reuse: `blobs_removed`, `delete_blobs_effect_removed`, `blobs_write_once`, the `X_protects_stable_after_rely` lemmas (they take `X_rely` and `X_guarantee`), `X_rely_stays_iff_protects`.

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:31 elapsed time, 0:01:28 cpu time, factor 0.97`. No `sorry`. The footprints were not suspiciously easy except (d), which is the rely restated by design.
