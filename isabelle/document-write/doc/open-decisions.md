# Open decisions

Unapplied review proposals and unsupervised decisions worth a second look.

| Id | Topic | Notes |
| --- | --- | --- |
| O1 | Formatter not applied during gap work | `format_isabelle.py --check` reports changes in `System`, `Safety`, `Primary_Write`, `Primary_Terms`, `Lucene` both before and after M92. Gap commits keep the existing layout so their diffs stay reviewable; a single whitespace-only formatting commit can follow. (D16) |
