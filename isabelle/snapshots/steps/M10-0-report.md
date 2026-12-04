# M10.0 report: cheap `system_step` rules (survey; stopped, no conversion)

Verdict: the mechanisms of the brief do not lower the cost of a realistic new rule, so nothing was converted. The tree is on the main branch, unchanged apart from this report and decision D123. No theory changed, so no index regeneration.

## Survey (scripts in the scratchpad, not committed)

88 occurrences of `cases rule: system_step.cases` in 37 theories, 7183 lines of lemma text (24 rules).

| kind of proof | count | note |
|---|---|---|
| `by (cases rule: system_step.cases) (auto ...)` | 28 | one line, survive a new rule that is a no-op |
| structured `proof (cases ...)` with one `case (r ...)` per rule | 60 | in 31 theories; 443 `case` blocks written |

Of the 443 `case` blocks, 240 are at most 4 lines (the "does not touch it" kind: `simp add: <link>_def`, `by auto`, or `by blast+` to read `step`/`eq` and one `simp`). 193 (60 proofs) are real work. The cheap blocks are cheap because the rule's effect is irrelevant to the invariant, but they are written out once per proof.

Does the participants set explain it (mechanism (a), a frame by components)? For each structured proof I took S = the union of the participants of its non-trivial branches. A participant guard (`participants` disjoint from S, frame lemmas `system_step_frame_locals`/`_metadata` already exist) absorbs only 22 of 233 trivial blocks. Sip is read by almost every invariant (it is in S of 48 of 60 proofs).

## Measured cost of a new rule

Dummy rule (scratch, reverted): `dummy_rule: "sys' = sys ==> system_step {} sys sys'"` at the end of `system_step`.

- Before: the full chain fails first in `System_Writers` (`system_step_writer`, qed, confirmed by a run). With the 58 structured lemmas of 31 theories replaced by `sorry` (scratch run with quick_and_dirty=true, a measurement only, nothing committed) the whole chain to `System_Headline` checks, so no one-liner breaks: a new unclassified rule breaks **31 of 37 theories** (58 lemmas), even when it does nothing.
- After a participants-guard mechanism (a) (predicted from the table, by participants of the non-trivial branches): a no-op rule costs 0, but a rule with participants {Sip}, or {Sip, Shard} leaves 26 of 31 theories broken; {Sip, Removal} or {Sip, Delete} leave 29. A rule touching only {Removal} or {Removal, Restore} would break 14 to 15 of 31. Every plausible M10/M11 rule involves Sip (clone, cleanup, takeover are master events), so the realistic saving is about 5 theories of 31.

## Why it does not help (evidence)

- The cost of a rule that moves Sip is not boilerplate: each Sip-reading invariant needs a fact for the new rule's effect on the entries, and the proof has to say so in some form. A class premise (mechanism (b), one premise per rule class) would reduce a branch to one line but still one edit in 48 proofs. A zero-edit design would need every invariant stated over a component-level step lemma, which is a restructuring of 60 proofs and of the invariants, not a refactor that preserves proofs.
- Where a new rule is a new `sip_step` case (M9.2's `mark_shard_missing`: a sip_step with no event, no new `system_step` rule), `system_step.cases` proofs did not change; the ~10 repaired theories were the component-level sip proofs (D117). That cost is real and is not what this step targets.

## What would pay, if wanted later (proposal, not done)

1. A new rule that does not move Sip and does not write the store should be written as a sub-rule of an existing system rule (as D122 did), not as a new `system_step` rule.
2. For a rule with participants {Sip, X}: add it as one `case` in the 60 structured proofs only where S contains Sip or X; the table in the scratchpad survey (`survey2.py`) lists them (re-run it).
3. To get the real zero-edit property, first make Sip-reading invariants step-lemma based (e.g. every link has a `link_<c>_sip` lemma over `sip_step` and `system_step_sip_events`, as `link_store_step` already does through `system_step_sip_events`). Only then does a participants frame pay.

## Gates

No build was needed (no theory changed). Statement comparison not applicable. Decision D123 added in `doc/decisions.md`. The scratch branch `m10-0-wip` was deleted and `wip/rest/` was left untouched and uncommitted.
