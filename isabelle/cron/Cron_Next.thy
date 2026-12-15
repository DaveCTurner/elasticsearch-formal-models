theory Cron_Next
  imports Cron
begin

section ‹What getNextValidTimeAfter guarantees: the seconds block›

text ‹
  Specification of the first block of the loop (Cron.java:323-335). With a finite set of seconds in
  @{text ‹0..59›}, a normal completion yields a value @{text ‹s›} of the set that has been written into
  the wrapper, and @{text ‹s›} is the least listed second not before the current one, when there is
  one. Otherwise the block takes the first listed second and carries into the next minute (the carry
  itself is done by @{term wrapper_set_minute} and is not specified here).
›

lemma next_second_spec:
  assumes fin: "finite (seconds c)" and rng: "seconds c ⊆ {0..59}"
    and run: "next_second c cl = Normal s cl'"
  shows "s ∈ seconds c" "ldt_second cl' = s"
    "(∃w ∈ seconds c. ldt_second cl ≤ w) ⟹
       cl' = cl⦇ldt_second := s⦈ ∧ ldt_second cl ≤ s ∧ (∀w ∈ seconds c. ldt_second cl ≤ w ⟶ s ≤ w)"
    "(∀w ∈ seconds c. w < ldt_second cl) ⟹ s = Min (seconds c)"
proof -
  have main: "s ∈ seconds c ∧ ldt_second cl' = s ∧
    ((∃w ∈ seconds c. ldt_second cl ≤ w) ⟶
       cl' = cl⦇ldt_second := s⦈ ∧ ldt_second cl ≤ s ∧ (∀w ∈ seconds c. ldt_second cl ≤ w ⟶ s ≤ w)) ∧
    ((∀w ∈ seconds c. w < ldt_second cl) ⟶ s = Min (seconds c))"
  proof (cases "tail_first (seconds c) (ldt_second cl)")
    case (Some v)
    from tail_first_Some[OF fin Some] have v: "v ∈ seconds c" "ldt_second cl ≤ v"
      "∀w ∈ seconds c. ldt_second cl ≤ w ⟶ v ≤ w" by auto
    with rng have "0 ≤ v" "v ≤ 59" by auto
    with run Some show ?thesis using v
      by (auto simp: next_second_def flow_bind_def flow_get_def flow_return_def flow_set_def
          wrapper_get_second_def wrapper_get_minute_def wrapper_set_second_def ldt_with_second_def Let_def
          split: option.splits if_splits)
  next
    case None
    from tail_first_None[OF None] have lt: "∀w ∈ seconds c. w < ldt_second cl" .
    show ?thesis
    proof (cases "seconds c = {}")
      case True
      with run None show ?thesis
        by (auto simp: next_second_def flow_bind_def flow_get_def flow_return_def flow_first_def
            wrapper_get_second_def wrapper_get_minute_def Let_def split: option.splits)
    next
      case False
      have m: "Min (seconds c) ∈ seconds c" using Min_in[OF fin False] .
      with rng have "0 ≤ Min (seconds c)" "Min (seconds c) ≤ 59" by auto
      with run None False lt m show ?thesis
        by (auto simp: next_second_def flow_bind_def flow_get_def flow_return_def flow_first_def flow_set_def
            wrapper_get_second_def wrapper_get_minute_def wrapper_set_second_def ldt_with_second_def Let_def
            split: option.splits if_splits)
    qed
  qed
  from main show "s ∈ seconds c" "ldt_second cl' = s"
    "(∃w ∈ seconds c. ldt_second cl ≤ w) ⟹
       cl' = cl⦇ldt_second := s⦈ ∧ ldt_second cl ≤ s ∧ (∀w ∈ seconds c. ldt_second cl ≤ w ⟶ s ≤ w)"
    "(∀w ∈ seconds c. w < ldt_second cl) ⟹ s = Min (seconds c)" by blast+
qed

end
