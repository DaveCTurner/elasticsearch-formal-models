# Open decisions

Unapplied review proposals and unsupervised decisions worth a second look.

| Id | Topic | Notes |
| --- | --- | --- |
| O1 | Formatter not applied during gap work | `format_isabelle.py --check` reports changes in `System`, `Safety`, `Primary_Write`, `Primary_Terms`, `Lucene` both before and after M92. Gap commits keep the existing layout so their diffs stay reviewable; a single whitespace-only formatting commit can follow. (D16) |
| O2 | A3 closed on the sampled group (D21) | The agent closed A3 without the stronger "every copy in-sync at a later state has the acked write", which needs recovery and in-sync entry (B11, B12). If A3 should cover it, reopen A3 and take B11/B12's tracking first. |
| O3 | In-sync removal at the master acknowledgement (D19) | The primary's tracker drops a failed copy when the master acknowledges fail-shard / mark-stale, and CS updates may not list retired ids. Java's tracker keeps the id until the removing cluster state arrives. Splitting the master's in-sync set from the tracker's (A9) would restore the window. |
| O4 | Write history restarts at a primary change (D23) | Takeover by a promoted copy clears accepted, acked and refreshed writes and their replication operations, as a crash does, so T1–T3 and A3 cover writes since the last primary change. Clients keep acks across failover; the history should span engines (A9), with crash survival in A6. |
| O5 | Master fails and promotes in two steps (D25) | Java promotes in the same routing change that fails the primary, choosing by node version. The model's split and free choice only add interleavings, but a copy assigned while no primary exists becomes routing primary without a term bump, and the node never takes over from it (A4, M96). |
| O6 | Relocation target takes over the source's engine (D26) | The target's primary engine is the source's at the handoff, so the history spans the relocation and T1–T3 hold across it. Java's target has its own engine built by recovery; the equivalence needs recovery to deliver every operation (B11). M96 must prove that, or install the target's own engine and carry the history across engines (as A9 needs for failover). |
| O7 | Drain waits for finished writes, not for permits held by writes (D28) | A Java write holds its permit through replication and post-write actions; the model's writes do not, so the drain checks `system_writes_finished`. The general permit/write coupling is A10. |
| O8 | Relocated source is not failed on a routing change (D29) | Java fails a relocated source when its routing changes (cancel after the handoff); the model keeps it as the target's replica until a master fail step. The end of the handoff does not re-check the routing, which over-approximates Java's lagging check. |
