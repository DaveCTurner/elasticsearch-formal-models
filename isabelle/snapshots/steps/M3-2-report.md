# M3.2 report: the contract framework

Done. Work commits 02c5f25 (Rely_Guarantee) and 1f53015 (Contract_Events); the report commit follows.

## Built

- `Rely_Guarantee.thy`: locale `rely_guarantee initial local_step rely` over `'local` and `'shared`.
  `composite_step` (local step, or rely step that keeps `local`), `sublocale system: transition_system` on the
  pair, `reachable_state local shared`. Obligations `guarantee_initial`, `guarantee_local_step`,
  `guarantee_environment_step` (each assumes reachability), theorem `guarantee_holds`. Frame lemmas:
  `environment_step_local_only`, `environment_step_shared_only`, `environment_step_local_and_shared`,
  `environment_step_with_mixed_part`, with `rely_preserves`.
- `Contract_Events.thy`: locale `labelled_rely_guarantee initial labelled_step rely` (`local_step` is the
  existential closure; it is a sublocale of `rely_guarantee`). Locale `contract_refinement` adds
  `contract_initial`, `contract_step`, `abstraction`, with obligations `refines_initial`, `refines_internal`,
  `refines_visible`, `refines_environment` and theorem `refinement_holds`. `joint_event_step` with
  `joint_event_step_first_side`, `_second_side` and `_intro` for shared events.
- `doc/contracts/framework.md` (guide), linked from `doc/contracts/README.md`; CONVENTIONS.md section 2 and ROOT list
  the theories.

## Decisions

- Events are `'event option`: `None` is an internal step, which stutters.
- The environment is one relation `rely` on the shared state, with the local state untouched. There is no
  environment-private state. The SIP machine (M3.4) has no shared blob state: take `'shared` as the cluster-state part
  it reads, or `unit` with `rely` the identity-or-anything relation, and use `rely_guarantee` without events.
- Refinement is a forward simulation. The refinement relation must survive rely steps (`refines_environment`), so the
  subsystem's `abstraction` should mention the shared state only through clauses that the rely preserves.
- The joint step is only the pair of sides with equal shared effect. Composing the two systems (interleaving their
  other steps) is left to the system layer.
- Obligations may assume reachability and the guarantee in the pre-state, so a guarantee need not be inductive on its
  own when reachability supplies the rest.

## Not done, on purpose

No instantiation, no toy example (M4.1 is the first use). Fault alphabets (M3.3), liveness, more than two sides of a
joint event, and multi-instance subsystems are left out. The review step can prune what M3.4 and M4.1 do not use,
likely `environment_step_with_mixed_part`.

## Open questions

None about the Java. Whether `rely` should be allowed to depend on the local state (some rely conditions mention
the subsystem's own markers, for instance SH-R1) is open: today such a condition has to be a clause of the
guarantee's mixed part instead.

## Build

`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` (after the formatter), final line:
`0:00:50 elapsed time, 0:00:47 cpu time, factor 0.94`.
