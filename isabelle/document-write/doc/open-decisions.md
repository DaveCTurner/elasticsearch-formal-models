# Open decisions

Unapplied review proposals and unsupervised decisions worth a second look.

| Id | Topic | Notes |
| --- | --- | --- |
| O1 | Formatter not applied during gap work | `format_isabelle.py --check` reports changes in `System`, `Safety`, `Primary_Write`, `Primary_Terms`, `Lucene` both before and after M92. Gap commits keep the existing layout so their diffs stay reviewable; a single whitespace-only formatting commit can follow. (D16) |
| O2 | A3 closed on the sampled group (D21) | The agent closed A3 without the stronger "every copy in-sync at a later state has the acked write", which needs recovery and in-sync entry (B11, B12). If A3 should cover it, reopen A3 and take B11/B12's tracking first. |
| O3 | In-sync removal at the master acknowledgement (D19) | The primary's tracker drops a failed copy when the master acknowledges fail-shard / mark-stale, and CS updates may not list retired ids. Java's tracker keeps the id until the removing cluster state arrives. Splitting the master's in-sync set from the tracker's (A9) would restore the window. |
