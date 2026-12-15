theory Cron_Parser
  imports Cron
begin

section ‹What the parser guarantees›

text ‹
  The Java parser has no declarative grammar, so "valid" is defined here as the invariant on the
  parsed state that the rest of the class relies on: each field set only holds values from the
  range of that field (day-of-month and day-of-week may also hold the marker @{term NO_SPEC_INT}).
  Years are bounded only by the type of the value: @{text ‹0 ≤ year ≤ 2^31 - 1›}, because the Java
  performs no range check on years.
›

definition year_max :: int where "year_max = 2 ^ 31 - 1"

definition set_inv :: "cron_state ⇒ bool" where
  "set_inv st ⟷
    seconds st ⊆ {0..59} ∧ minutes st ⊆ {0..59} ∧ hours st ⊆ {0..23} ∧
    days_of_month st ⊆ {1..31} ∪ {NO_SPEC_INT} ∧ months st ⊆ {1..12} ∧
    days_of_week st ⊆ {1..7} ∪ {NO_SPEC_INT} ∧ years st ⊆ {0..year_max}"

lemma set_inv_initial: "set_inv initial_state"
  by (simp add: set_inv_def initial_state_def)

context cron_env
begin

text ‹Preconditions on the arguments of @{const add_to_set} that every caller satisfies.›
definition add_args_ok :: "int ⇒ int ⇒ int ⇒ int ⇒ bool" where
  "add_args_ok val end incr type ⟷
    -1 ≤ incr ∧ incr ≤ year_max ∧
    ((val = ALL_SPEC_INT ∧ end = -1) ∨
     (val = NO_SPEC_INT ∧ end = -1 ∧ incr ≤ 0 ∧ (type = DAY_OF_MONTH ∨ type = DAY_OF_WEEK)) ∨
     (0 ≤ val ∧ val ≤ year_max ∧ -1 ≤ end ∧ end ≤ year_max))"

lemma fill_loop_Some:
  assumes "0 < incr"
  shows "∃acc'. fill_loop type wrap_max start_at stop_at incr acc = Some acc'"
proof -
  define b where "b = (λ(i :: int, _ :: int set). i ≤ stop_at)"
  define c where "c = (λ(i :: int, acc :: int set). (i + incr, insert (fill_value type wrap_max i) acc))"
  have key: "⋀n i acc. nat (stop_at + 1 - i) = n ⟹ ∃r. while_option b c (i, acc) = Some r"
  proof -
    fix n
    show "⋀i acc. nat (stop_at + 1 - i) = n ⟹ ∃r. while_option b c (i, acc) = Some r"
    proof (induction n rule: less_induct)
      case (less n)
      show ?case
      proof (cases "i ≤ stop_at")
        case True
        have "nat (stop_at + 1 - (i + incr)) < n" using True assms less.prems by simp
        from less.IH[OF this refl, of "insert (fill_value type wrap_max i) acc"]
        obtain r where "while_option b c (i + incr, insert (fill_value type wrap_max i) acc) = Some r" by auto
        moreover have "while_option b c (i, acc) = while_option b c (c (i, acc))"
          using True by (subst while_option_unfold) (simp add: b_def)
        ultimately show ?thesis by (auto simp: c_def)
      next
        case False
        then have "while_option b c (i, acc) = Some (i, acc)"
          by (subst while_option_unfold) (simp add: b_def)
        then show ?thesis by blast
      qed
    qed
  qed
  from key[OF refl, of start_at acc] show ?thesis
    unfolding fill_loop_def b_def c_def by (auto simp: map_option_eq_Some)
qed

definition allowed :: "int ⇒ int set" where
  "allowed type =
    (if type = SECOND ∨ type = MINUTE then {0..59}
     else if type = HOUR then {0..23}
     else if type = DAY_OF_MONTH then {1..31} ∪ {NO_SPEC_INT}
     else if type = MONTH then {1..12}
     else if type = DAY_OF_WEEK then {1..7} ∪ {NO_SPEC_INT}
     else if type = YEAR then {0..year_max}
     else {})"

definition is_type :: "int ⇒ bool" where "is_type type ⟷ 0 ≤ type ∧ type ≤ 6"

lemma is_type_cases:
  "is_type type ⟹ type = SECOND ∨ type = MINUTE ∨ type = HOUR ∨ type = DAY_OF_MONTH ∨ type = MONTH ∨
     type = DAY_OF_WEEK ∨ type = YEAR"
  unfolding is_type_def SECOND_def MINUTE_def HOUR_def DAY_OF_MONTH_def MONTH_def DAY_OF_WEEK_def YEAR_def
  by presburger

lemmas type_defs = SECOND_def MINUTE_def HOUR_def DAY_OF_MONTH_def MONTH_def DAY_OF_WEEK_def YEAR_def

lemma set_inv_allowed:
  assumes "set_inv st" "is_type type" "get_set type st = Some S"
  shows "S ⊆ allowed type"
  using is_type_cases[OF assms(2)] assms(1,3)
  by (elim disjE; hypsubst; simp add: set_inv_def get_set_def allowed_def type_defs)

lemma set_inv_put_set:
  assumes "set_inv st" "is_type type" "S' ⊆ allowed type"
  shows "set_inv (put_set type S' st)"
  using is_type_cases[OF assms(2)] assms(1,3)
  by (elim disjE; hypsubst; simp add: set_inv_def put_set_def allowed_def type_defs)

definition lo :: "int ⇒ int" where
  "lo type = (if type = DAY_OF_MONTH ∨ type = MONTH ∨ type = DAY_OF_WEEK then 1 else 0)"

definition hi :: "int ⇒ int" where
  "hi type =
    (if type = SECOND ∨ type = MINUTE then 59 else if type = HOUR then 23
     else if type = DAY_OF_MONTH then 31 else if type = MONTH then 12
     else if type = DAY_OF_WEEK then 7 else year_max)"

lemma interval_allowed:
  "is_type type ⟹ lo type ≤ i ⟹ i ≤ hi type ⟹ i ∈ allowed type"
  by (drule is_type_cases; elim disjE; hypsubst; simp add: lo_def hi_def allowed_def type_defs)

lemma java_rem_nonneg: "0 ≤ i ⟹ java_rem i m = i mod ¦m¦"
  unfolding java_rem_def by (cases "i = 0") simp_all

lemma wrap_value_allowed:
  assumes "is_type type" "type ≠ YEAR" "wrap_modulus type = Ok m" "0 ≤ i"
  shows "fill_value type m i ∈ allowed type"
  using is_type_cases[OF assms(1)] assms(2-)
  by (elim disjE; hypsubst; simp add: fill_value_def wrap_modulus_def java_rem_nonneg allowed_def Let_def NO_SPEC_INT_def type_defs) (presburger+)

lemma get_set_wildcard[simp]: "get_set type (st⦇wildcard_fields := w⦈) = get_set type st"
  by (simp add: get_set_def)

lemma set_inv_wildcard[simp]: "set_inv (st⦇wildcard_fields := w⦈) = set_inv st"
  by (simp add: set_inv_def)

lemma add_to_set_not_type:
  assumes "¬ is_type type"
  shows "case add_to_set val end incr type st of Thrown _ ⇒ True | _ ⇒ False"
proof -
  have gs: "get_set type st = None"
    using assms by (auto simp: get_set_def is_type_def SECOND_def MINUTE_def HOUR_def DAY_OF_MONTH_def
        MONTH_def DAY_OF_WEEK_def YEAR_def)
  have nt: "type ≠ SECOND" "type ≠ MINUTE" "type ≠ HOUR" "type ≠ DAY_OF_MONTH" "type ≠ MONTH"
    "type ≠ DAY_OF_WEEK" "type ≠ YEAR"
    using assms by (auto simp: is_type_def SECOND_def MINUTE_def HOUR_def DAY_OF_MONTH_def
        MONTH_def DAY_OF_WEEK_def YEAR_def)
  show ?thesis
    by (auto simp: add_to_set_def bind_m_def when_m_def return_def throw_def lift_def modify_def
        get_state_def set_add_def gs nt wrap_modulus_def Let_def split: outcome.splits if_splits prod.splits)
qed

lemma get_set_Some: "is_type type ⟹ ∃S. get_set type st = Some S"
  by (drule is_type_cases) (auto simp: get_set_def)

lemma set_add_ok:
  assumes "set_inv st" "is_type type" "v ∈ allowed type"
  shows "case set_add line type v st of Ok (_, st') ⇒ set_inv st' | Thrown _ ⇒ True | Diverges ⇒ False"
proof -
  from get_set_Some[OF assms(2)] obtain S where gs: "get_set type st = Some S" ..
  have "S ⊆ allowed type" using set_inv_allowed[OF assms(1,2) gs] .
  with assms(1,3) gs show ?thesis
    by (auto simp: set_add_def intro: set_inv_put_set[OF _ assms(2)])
qed

lemma loop_tail_ok:
  assumes "set_inv st" "is_type type" "get_set type st = Some S" "0 < incr"
    "⋀i. start_at ≤ i ⟹ i ≤ stop_at ⟹ fill_value type wm i ∈ allowed type"
  shows "case (case get_set type st of
                 None ⇒ throw 1333
               | Some tree_set ⇒
                   (case fill_loop type wm start_at stop_at incr tree_set of
                      None ⇒ (λst. Diverges)
                    | Some tree_set' ⇒ modify (put_set type tree_set'))) st of
           Ok (_, st') ⇒ set_inv st' | Thrown _ ⇒ True | Diverges ⇒ False"
proof -
  have SA: "S ⊆ allowed type" using set_inv_allowed[OF assms(1,2,3)] .
  obtain S' where S': "fill_loop type wm start_at stop_at incr S = Some S'"
    using fill_loop_Some[OF assms(4)] by blast
  from fill_loop_elements_bounded[OF S' assms(4)] SA assms(5) have "S' ⊆ allowed type" by blast
  with assms(1,2,3) S' show ?thesis by (simp add: modify_def set_inv_put_set)
qed


section ‹A minimal Hoare logic for the flow monad›

definition hoare :: "(cron_state ⇒ bool) ⇒ 'a cron_m ⇒ ('a ⇒ cron_state ⇒ bool) ⇒ bool" where
  "hoare P m Q ⟷ (∀st. P st ⟶ (case m st of Ok (a, st') ⇒ Q a st' | Thrown _ ⇒ True | Diverges ⇒ False))"

lemma hoare_bind: "hoare P m Q ⟹ (⋀a. hoare (Q a) (f a) R) ⟹ hoare P (bind_m m f) R"
  unfolding hoare_def bind_m_def
proof (intro allI impI)
  fix st
  assume h: "∀st. P st ⟶ (case m st of Ok (a, st') ⇒ Q a st' | Thrown _ ⇒ True | Diverges ⇒ False)"
    and g: "⋀a. ∀st. Q a st ⟶ (case f a st of Ok (a, st') ⇒ R a st' | Thrown _ ⇒ True | Diverges ⇒ False)"
    and p: "P st"
  show "case (case m st of Ok (a, st') ⇒ f a st' | Thrown line ⇒ Thrown line | Diverges ⇒ Diverges) of
          Ok (a, st') ⇒ R a st' | Thrown _ ⇒ True | Diverges ⇒ False"
  proof (cases "m st")
    case (Ok r)
    then obtain a st1 where r: "m st = Ok (a, st1)" by (cases r) auto
    from h p r have "Q a st1" by fastforce
    with g[of a] r show ?thesis by (auto split: outcome.splits)
  qed (use h p in auto)
qed

lemma hoare_return: "(⋀st. P st ⟹ Q a st) ⟹ hoare P (return a) Q"
  unfolding hoare_def return_def by simp

lemma hoare_throw: "hoare P (throw l) Q"
  unfolding hoare_def throw_def by simp

lemma hoare_modify: "(⋀st. P st ⟹ Q () (f st)) ⟹ hoare P (modify f) Q"
  unfolding hoare_def modify_def by simp

lemma hoare_get_state: "(⋀st. P st ⟹ Q st st) ⟹ hoare P get_state Q"
  unfolding hoare_def get_state_def by simp

lemma hoare_if: "(c ⟹ hoare P a Q) ⟹ (¬ c ⟹ hoare P b Q) ⟹ hoare P (if c then a else b) Q"
  by (cases c) simp_all

lemma hoare_pure: "(R ⟹ hoare P m Q) ⟹ hoare (λst. P st ∧ R) m Q"
  unfolding hoare_def by auto

lemma hoare_mono: "hoare P m Q ⟹ (⋀st. P' st ⟹ P st) ⟹ (⋀a st. Q a st ⟹ Q' a st) ⟹ hoare P' m Q'"
  unfolding hoare_def by (fastforce split: outcome.splits prod.splits)

lemma hoare_lift_ok: "r ≠ Diverges ⟹ (⋀a. r = Ok a ⟹ (∀st. P st ⟶ Q a st)) ⟹ hoare P (lift r) Q"
  unfolding hoare_def lift_def by (cases r) auto

lemma hoare_when_inv: "(¬ c ⟹ R) ⟹ hoare set_inv (when_m c (throw l)) (λ_ st. set_inv st ∧ R)"
  unfolding when_m_def by (rule hoare_if, rule hoare_throw, rule hoare_return, simp)

lemma hoare_return_inv: "R ⟹ hoare set_inv (return ()) (λ_ st. set_inv st ∧ R)"
  by (rule hoare_return) simp


definition range_ok :: "int ⇒ int ⇒ int ⇒ bool" where
  "range_ok val end type ⟷
    val = ALL_SPEC_INT ∨ val = NO_SPEC_INT ∨ (lo type ≤ val ∧ val ≤ hi type ∧ end ≤ hi type)"

text ‹The range checks at the start of @{const add_to_set} (Cron.java:1227-1248).›
definition range_check :: "int ⇒ int ⇒ int ⇒ unit cron_m" where
  "range_check val end type =
     (if type = SECOND ∨ type = MINUTE then
        when_m ((val < 0 ∨ val > 59 ∨ end > 59) ∧ val ≠ ALL_SPEC_INT) (throw 1230)
      else if type = HOUR then
        when_m ((val < 0 ∨ val > 23 ∨ end > 23) ∧ val ≠ ALL_SPEC_INT) (throw 1234)
      else if type = DAY_OF_MONTH then
        when_m ((val < 1 ∨ val > 31 ∨ end > 31) ∧ val ≠ ALL_SPEC_INT ∧ val ≠ NO_SPEC_INT) (throw 1238)
      else if type = MONTH then
        when_m ((val < 1 ∨ val > 12 ∨ end > 12) ∧ val ≠ ALL_SPEC_INT) (throw 1242)
      else if type = DAY_OF_WEEK then
        when_m ((val = 0 ∨ val > 7 ∨ end > 7) ∧ val ≠ ALL_SPEC_INT ∧ val ≠ NO_SPEC_INT) (throw 1246)
      else return ())"

lemma range_check_hoare:
  assumes "is_type type" "add_args_ok val end incr type"
  shows "hoare set_inv (range_check val end type) (λ_ st. set_inv st ∧ range_ok val end type)"
  unfolding range_check_def
  using is_type_cases[OF assms(1)] assms(2)
  apply (elim disjE; hypsubst; simp add: type_defs)
  apply (rule hoare_when_inv, simp add: add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def NO_SPEC_INT_def year_max_def, presburger)
  apply (rule hoare_when_inv, simp add: add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def NO_SPEC_INT_def year_max_def, presburger)
  apply (rule hoare_when_inv, simp add: add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def NO_SPEC_INT_def year_max_def, presburger)
  apply (rule hoare_when_inv, simp add: add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def NO_SPEC_INT_def year_max_def, presburger)
  apply (rule hoare_when_inv, simp add: add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def NO_SPEC_INT_def year_max_def, presburger)
  apply (rule hoare_when_inv, simp add: add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def NO_SPEC_INT_def year_max_def, presburger)
  apply (rule hoare_return_inv, simp add: add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def NO_SPEC_INT_def year_max_def, presburger)
  done

lemma hoare_set_add:
  assumes "is_type type" "v ∈ allowed type"
  shows "hoare set_inv (set_add line type v) (λ_. set_inv)"
  unfolding hoare_def using set_add_ok[OF _ assms] by blast

lemma no_spec_allowed:
  "type = DAY_OF_MONTH ∨ type = DAY_OF_WEEK ⟹ NO_SPEC_INT ∈ allowed type"
  by (elim disjE; hypsubst; simp add: allowed_def type_defs NO_SPEC_INT_def)

lemma single_branch:
  assumes "is_type type" "add_args_ok val end incr type" "range_ok val end type"
    "(incr = 0 ∨ incr = -1) ∧ val ≠ ALL_SPEC_INT"
  shows "hoare set_inv
           (if val ≠ -1 then set_add 1252 type val else set_add 1254 type NO_SPEC_INT) (λ_. set_inv)"
proof -
  have "val ≠ -1" using assms(2) by (auto simp: add_args_ok_def ALL_SPEC_INT_def NO_SPEC_INT_def)
  moreover have "val ∈ allowed type"
  proof (cases "val = NO_SPEC_INT")
    case True
    then show ?thesis using assms(2) no_spec_allowed by (auto simp: add_args_ok_def ALL_SPEC_INT_def NO_SPEC_INT_def)
  next
    case False
    then have "lo type ≤ val ∧ val ≤ hi type" using assms(3,4) by (auto simp: range_ok_def)
    then show ?thesis using interval_allowed[OF assms(1)] by blast
  qed
  ultimately show ?thesis by (simp add: hoare_set_add[OF assms(1)])
qed

lemma incr_block:
  assumes "add_args_ok val end incr type" "¬ ((incr = 0 ∨ incr = -1) ∧ val ≠ ALL_SPEC_INT)"
  shows "hoare set_inv
           (if val = ALL_SPEC_INT ∧ incr ≤ 0
            then modify (λst. st⦇wildcard_fields := insert type (wildcard_fields st)⦈) ⤜ (λ_. return (1 :: int))
            else return incr)
           (λi st. set_inv st ∧ 1 ≤ i)"
proof (rule hoare_if)
  assume "val = ALL_SPEC_INT ∧ incr ≤ 0"
  show "hoare set_inv (modify (λst. st⦇wildcard_fields := insert type (wildcard_fields st)⦈) ⤜ (λ_. return (1 :: int)))
          (λi st. set_inv st ∧ 1 ≤ i)"
    apply (rule hoare_bind[where Q = "λ_. set_inv"])
     apply (rule hoare_modify, simp)
    apply (rule hoare_return, simp)
    done
next
  assume "¬ (val = ALL_SPEC_INT ∧ incr ≤ 0)"
  with assms show "hoare set_inv (return incr) (λi st. set_inv st ∧ 1 ≤ i)"
    by (intro hoare_return) (auto simp: add_args_ok_def ALL_SPEC_INT_def NO_SPEC_INT_def)
qed

lemma bounds_ok:
  assumes "is_type type" "add_args_ok val end incr type" "range_ok val end type"
    "¬ ((incr = 0 ∨ incr = -1) ∧ val ≠ ALL_SPEC_INT)"
  shows "lo type ≤ fst (default_bounds type val end) ∧ snd (default_bounds type val end) ≤ hi type"
  using is_type_cases[OF assms(1)] assms(2-) max_year_range
  apply (elim disjE; hypsubst;
      simp add: default_bounds_def add_args_ok_def range_ok_def lo_def hi_def type_defs ALL_SPEC_INT_def
        NO_SPEC_INT_def year_max_def)
  apply (presburger+)
  done

lemma wrap_block:
  assumes "is_type type" "lo type ≤ s" "e ≤ hi type"
  shows "hoare set_inv
           ((if e < s then lift (wrap_modulus type) ⤜ (λm. return (m, e + m)) else return (-1, e)))
           (λr st. set_inv st ∧ (∀i. s ≤ i ⟶ i ≤ snd r ⟶ fill_value type (fst r) i ∈ allowed type))"
proof (rule hoare_if)
  assume lt: "e < s"
  have s0: "0 ≤ s" using assms(2) by (simp add: lo_def split: if_splits)
  have key: "⋀m i. wrap_modulus type = Ok m ⟹ s ≤ i ⟹ fill_value type m i ∈ allowed type"
  proof -
    fix m i assume wm: "wrap_modulus type = Ok m" and si: "s ≤ i"
    have "type ≠ YEAR" using wm by (auto simp: wrap_modulus_def type_defs split: if_splits)
    from wrap_value_allowed[OF assms(1) this wm] si s0 show "fill_value type m i ∈ allowed type" by simp
  qed
  have nd: "wrap_modulus type ≠ Diverges" by (simp add: wrap_modulus_def split: if_splits)
  show "hoare set_inv (lift (wrap_modulus type) ⤜ (λm. return (m, e + m)))
          (λr st. set_inv st ∧ (∀i. s ≤ i ⟶ i ≤ snd r ⟶ fill_value type (fst r) i ∈ allowed type))"
  proof (rule hoare_bind[where Q = "λm st. set_inv st ∧ wrap_modulus type = Ok m"])
    show "hoare set_inv (lift (wrap_modulus type)) (λm st. set_inv st ∧ wrap_modulus type = Ok m)"
      by (rule hoare_lift_ok[OF nd]) blast
  next
    fix m
    show "hoare (λst. set_inv st ∧ wrap_modulus type = Ok m) (return (m, e + m))
            (λr st. set_inv st ∧ (∀i. s ≤ i ⟶ i ≤ snd r ⟶ fill_value type (fst r) i ∈ allowed type))"
      by (rule hoare_return) (use key in simp)
  qed
next
  assume ge: "¬ e < s"
  show "hoare set_inv (return (-1, e))
          (λr st. set_inv st ∧ (∀i. s ≤ i ⟶ i ≤ snd r ⟶ fill_value type (fst r) i ∈ allowed type))"
    apply (rule hoare_return)
    using assms ge by (auto simp: fill_value_def intro: interval_allowed)
qed

lemma tail_hoare:
  assumes "is_type type" "0 < incr'"
    "⋀i. s ≤ i ⟹ i ≤ e ⟹ fill_value type wm i ∈ allowed type"
  shows "hoare set_inv
           (get_state ⤜
             (λst. case get_set type st of None ⇒ throw 1333
                   | Some tree_set ⇒
                       case fill_loop type wm s e incr' tree_set of None ⇒ (λst. Diverges)
                       | Some tree_set' ⇒ modify (put_set type tree_set')))
           (λ_. set_inv)"
proof (rule hoare_bind[where Q = "λa st. a = st ∧ set_inv st"])
  show "hoare set_inv get_state (λa st. a = st ∧ set_inv st)" by (rule hoare_get_state) simp
next
  fix a
  show "hoare (λst. a = st ∧ set_inv st) (case get_set type a of None ⇒ throw 1333
          | Some tree_set ⇒ case fill_loop type wm s e incr' tree_set of None ⇒ (λst. Diverges)
            | Some tree_set' ⇒ modify (put_set type tree_set')) (λ_. set_inv)"
    unfolding hoare_def
  proof (intro allI impI)
    fix st assume st: "a = st ∧ set_inv st"
    obtain S where S: "get_set type st = Some S" using get_set_Some[OF assms(1)] by blast
    from loop_tail_ok[OF _ assms(1) S assms(2)] st assms(3) show
      "case (case get_set type a of None ⇒ throw 1333
             | Some tree_set ⇒ case fill_loop type wm s e incr' tree_set of None ⇒ (λst. Diverges)
               | Some tree_set' ⇒ modify (put_set type tree_set')) st of
         Ok (_, st') ⇒ set_inv st' | Thrown _ ⇒ True | Diverges ⇒ False"
      by blast
  qed
qed

lemma add_to_set_inv:
  assumes "is_type type" "add_args_ok val end incr type"
  shows "hoare set_inv (add_to_set val end incr type) (λ_. set_inv)"
proof -
  obtain s e where db: "default_bounds type val end = (s, e)" by (cases "default_bounds type val end") auto
  show ?thesis
    unfolding add_to_set_def
    apply (rule hoare_bind[OF range_check_hoare[OF assms, unfolded range_check_def]])
    apply (rule hoare_pure)
    apply (rule hoare_if)
    subgoal premises p by (rule single_branch[OF assms(1,2) p(1) p(2)])
    subgoal premises p
      apply (rule hoare_bind[where Q = "λi st. set_inv st ∧ 1 ≤ i"])
       apply (rule incr_block[OF assms(2) p(2)])
      apply (rule hoare_pure)
      apply (simp only: db Let_def prod.case)
      apply (rule hoare_bind[OF wrap_block[OF assms(1)]])
        apply (use bounds_ok[OF assms(1,2) p(1) p(2)] db in simp)
       apply (use bounds_ok[OF assms(1,2) p(1) p(2)] db in simp)
      apply (case_tac aa)
      apply (simp only: prod.case)
      apply (rule hoare_pure)
      apply (rule tail_hoare[OF assms(1)])
       apply simp
      apply simp
      done
    done
qed


section ‹Bounds on the integers the parser reads›

lemma foldl_digits_nonneg:
  "0 ≤ a ⟹ list_all is_digit ds ⟹ 0 ≤ foldl (λacc c. 10 * acc + digit_value c) a ds"
  by (induction ds arbitrary: a) (simp_all add: digit_value_def is_digit_def)

lemma parse_int_digits:
  assumes "list_all is_digit s" "parse_int s = Some n"
  shows "0 ≤ n ∧ n ≤ year_max"
proof (cases s)
  case Nil
  with assms show ?thesis by (simp add: parse_int_def)
next
  case (Cons c cs)
  then have "c ≠ CHR ''-''" "c ≠ CHR ''+''" using assms(1) by (auto simp: is_digit_def)
  moreover have "0 ≤ digits_value s"
    using foldl_digits_nonneg[of 0 s] assms(1) by (simp add: digits_value_def)
  ultimately show ?thesis
    using Cons assms by (auto simp: parse_int_def Let_def year_max_def split: if_splits)
qed

lemma digit_char: "(k::nat) < 10 ⟹ is_digit (char_of (48 + k))"
proof -
  assume k: "k < 10"
  then have m: "(48 + k) mod 256 = 48 + k" by (intro mod_less) simp
  from k have "48 + k ≤ 57" by simp
  with m show ?thesis unfolding is_digit_def of_char_of by simp
qed

lemma nat_to_string_digits: "list_all is_digit (nat_to_string n)"
proof (induction n rule: nat_to_string.induct)
  case (1 n)
  show ?case
  proof (cases "n < 10")
    case True
    then show ?thesis by (simp add: digit_char)
  next
    case False
    with 1 show ?thesis by (simp add: digit_char)
  qed
qed

lemma int_to_string_digits: "0 ≤ v ⟹ list_all is_digit (int_to_string v)"
  by (simp add: int_to_string_def nat_to_string_digits del: nat_to_string.simps)

lemma get_value_scan_digits:
  "list_all is_digit digits ⟹ list_all is_digit (snd (get_value_scan s i digits))"
proof -
  have "⋀n i digits. nat (jlen s - i) = n ⟹ list_all is_digit digits ⟹
      list_all is_digit (snd (get_value_scan s i digits))"
  proof -
    fix n
    show "⋀i digits. nat (jlen s - i) = n ⟹ list_all is_digit digits ⟹
      list_all is_digit (snd (get_value_scan s i digits))"
    proof (induction n rule: less_induct)
      case (less n)
      show ?case
      proof (cases "is_digit (s ! nat i)")
        case dig: True
        show ?thesis
        proof (cases "jlen s ≤ i + 1")
          case True
          with dig less.prems(2) show ?thesis by (subst get_value_scan.simps) (simp add: Let_def)
        next
          case False
          then have lt: "nat (jlen s - (i + 1)) < n" using less.prems(1) by simp
          have "list_all is_digit (digits @ [s ! nat i])" using dig less.prems(2) by simp
          from less.IH[OF lt refl this] False dig show ?thesis
            by (subst get_value_scan.simps) (simp add: Let_def)
        qed
      next
        case False
        with less.prems(2) show ?thesis by (subst get_value_scan.simps) (simp add: Let_def)
      qed
    qed
  qed
  then show "list_all is_digit digits ⟹ ?thesis" by blast
qed

lemma parse_int_range: "parse_int s = Some n ⟹ - (2 ^ 31) ≤ n ∧ n < 2 ^ 31"
  by (auto simp: parse_int_def Let_def split: list.splits if_splits prod.splits)

lemma get_value_bounds:
  assumes "0 ≤ v" "get_value v s i = Ok vs"
  shows "0 ≤ vs_value vs ∧ vs_value vs ≤ year_max"
proof -
  obtain i' s1 where sc: "get_value_scan s i (int_to_string v) = (i', s1)"
    by (cases "get_value_scan s i (int_to_string v)")
  have dg: "list_all is_digit s1"
    using get_value_scan_digits[OF int_to_string_digits[OF assms(1)], of s i] sc by simp
  have nd: "char_at 1362 s i ≠ Diverges" by (simp add: char_at_def)
  obtain x where ok: "char_at 1362 s i = Ok x"
    using assms(2) nd by (cases "char_at 1362 s i") (simp_all add: get_value_def)
  have "(case parse_int s1 of None ⇒ Thrown 1375 | Some value ⇒ Ok ⦇vs_value = value, vs_pos = i'⦈) = Ok vs"
    using assms(2) ok sc by (simp add: get_value_def)
  then obtain m where "parse_int s1 = Some m" "vs_value vs = m"
    by (cases "parse_int s1") auto
  with dg show ?thesis using parse_int_digits by blast
qed

lemma parse_int_unsigned:
  assumes "c ≠ CHR ''-''" "c ≠ CHR ''+''"
  shows "parse_int (c # cs) =
    (if list_all is_digit (c # cs) ∧ digits_value (c # cs) < 2 ^ 31 then Some (digits_value (c # cs)) else None)"
proof (cases "list_all is_digit (c # cs)")
  case True
  then have "0 ≤ digits_value (c # cs)"
    using foldl_digits_nonneg[of 0 "c # cs"] by (simp add: digits_value_def)
  with True assms show ?thesis by (simp add: parse_int_def Let_def)
next
  case False
  with assms show ?thesis by (simp add: parse_int_def Let_def)
qed

lemma parse_char_int_bounds:
  assumes "parse_char_int l c = Ok n"
  shows "0 ≤ n ∧ n ≤ 9"
proof -
  from assms have p: "parse_int [c] = Some n" by (simp add: parse_char_int_def split: option.splits)
  show ?thesis
  proof (cases "c = CHR ''-'' ∨ c = CHR ''+''")
    case True
    with p show ?thesis by (auto simp: parse_int_def)
  next
    case False
    then have "c ≠ CHR ''-''" "c ≠ CHR ''+''" by simp_all
    from p parse_int_unsigned[OF this, of "[]"]
    have "is_digit c" "n = digit_value c" by (auto simp: digits_value_def split: if_splits)
    then show ?thesis by (simp add: is_digit_def digit_value_def)
  qed
qed

lemma get_numeric_value_bounds:
  assumes "get_numeric_value s i = Ok n"
  shows "n ≤ year_max"
proof -
  have nd: "substring 1381 s i (find_next_white_space i s) ≠ Diverges" by (simp add: substring_def del: find_next_white_space.simps)
  obtain v where v: "substring 1381 s i (find_next_white_space i s) = Ok v"
    using assms nd by (cases "substring 1381 s i (find_next_white_space i s)") (simp_all add: get_numeric_value_def Let_def substring_def del: find_next_white_space.simps split: if_splits)
  with assms have "parse_int v = Some n"
    by (cases "parse_int v") (simp_all add: get_numeric_value_def Let_def)
  then show ?thesis using parse_int_range[of v n] by (simp add: year_max_def)
qed

lemma parse_nth_bounds: "parse_nth l s i = Ok n ⟹ 1 ≤ n ∧ n ≤ 5"
  by (auto simp: parse_nth_def split: outcome.splits option.splits if_splits)


section ‹The parser preserves the invariant›

lemma hoare_when: "hoare P (when_m c (throw l)) (λ_ st. P st ∧ ¬ c)"
  unfolding when_m_def by (rule hoare_if, rule hoare_throw, rule hoare_return, simp)

lemma hoare_lift_inv:
  "r ≠ Diverges ⟹ (⋀a. r = Ok a ⟹ R a) ⟹ hoare P (lift r) (λa st. P st ∧ R a)"
  by (rule hoare_lift_ok) auto

lemma hoare_modify_inv: "(⋀st. P st ⟹ P (f st)) ⟹ hoare P (modify f) (λ_. P)"
  by (rule hoare_modify)

lemma hoare_bind_pair:
  assumes "hoare P m Q" "⋀a b. hoare (Q (a, b)) (f a b) R"
  shows "hoare P (bind_m m (λx. case x of (a, b) ⇒ f a b)) R"
  by (rule hoare_bind[OF assms(1)]) (case_tac a, simp add: assms(2))

lemma hoare_bind_pair2:
  assumes "hoare P m (λp. Q (fst p) (snd p))" "⋀a b. hoare (Q a b) (f a b) R"
  shows "hoare P (bind_m m (λx. case x of (a, b) ⇒ f a b)) R"
  by (rule hoare_bind_pair[where Q = "λp. Q (fst p) (snd p)"]) (rule assms(1), simp add: assms(2))

lemma set_inv_upd[simp]:
  "set_inv (st⦇lastday_of_week := b⦈) = set_inv st"
  "set_inv (st⦇nthday_of_week := n⦈) = set_inv st"
  "set_inv (st⦇lastday_of_month := b⦈) = set_inv st"
  "set_inv (st⦇nearest_weekday := b⦈) = set_inv st"
  "set_inv (st⦇lastday_offset := n⦈) = set_inv st"
  by (simp_all add: set_inv_def)

lemma hoare_set_add_call:
  assumes "is_type type" "v ∈ allowed type"
  shows "hoare set_inv (set_add l type v) (λ_. set_inv)"
  unfolding hoare_def using set_add_ok[OF _ assms] by simp

lemma lift_nd: "char_at l s i ≠ Diverges" by (simp add: char_at_def)

lemma check_next_L_inv: "hoare set_inv (check_next_L i val type) (λ_. set_inv)"
  unfolding check_next_L_def
  apply (rule hoare_bind[where Q = "λ_ st. set_inv st ∧ type = DAY_OF_WEEK ∧ 1 ≤ val ∧ val ≤ 7"])
   apply (rule hoare_if)
   subgoal premises p
     apply (rule hoare_bind[where Q = "λ_ st. set_inv st ∧ 1 ≤ val ∧ val ≤ 7"])
      apply (rule hoare_mono[OF hoare_when[where P = set_inv]], simp, simp)
     apply (rule hoare_modify)
     using p by simp
   apply (rule hoare_throw)
  apply (rule hoare_pure)
  apply (rule hoare_bind[OF hoare_set_add_call])
    apply (simp add: is_type_def type_defs)
   apply (simp add: allowed_def type_defs)
  apply (rule hoare_return)
  apply simp
  done

lemma parse_nth_nd: "parse_nth l s i ≠ Diverges"
  by (simp add: parse_nth_def substring_from_def substring_def split: outcome.splits option.splits if_splits)

lemma hoare_bind_lift:
  assumes "r ≠ Diverges" "⋀a. r = Ok a ⟹ R a" "⋀a. R a ⟹ hoare set_inv (f a) Q"
  shows "hoare set_inv (bind_m (lift r) f) Q"
proof -
  have h: "hoare set_inv (lift r) (λa st. set_inv st ∧ R a)" by (rule hoare_lift_inv[OF assms(1,2)])
  show ?thesis
  proof (rule hoare_bind[OF h])
    fix a
    show "hoare (λst. set_inv st ∧ R a) (f a) Q" by (rule hoare_pure) (rule assms(3))
  qed
qed

lemma hoare_bind_when:
  assumes "⋀a. ¬ c ⟹ hoare set_inv (f a) Q"
  shows "hoare set_inv (bind_m (when_m c (throw l)) f) Q"
proof (rule hoare_bind[OF hoare_when[where P = set_inv]])
  fix a
  show "hoare (λst. set_inv st ∧ ¬ c) (f a) Q" by (rule hoare_pure) (rule assms)
qed

lemma hoare_bind_add:
  assumes "is_type type" "add_args_ok val end incr type" "⋀a. hoare set_inv (f a) Q"
  shows "hoare set_inv (bind_m (add_to_set val end incr type) f) Q"
  by (rule hoare_bind[OF add_to_set_inv[OF assms(1,2)] assms(3)])

lemma hoare_bind_set_add:
  assumes "is_type type" "v ∈ allowed type" "⋀a. hoare set_inv (f a) Q"
  shows "hoare set_inv (bind_m (set_add l type v) f) Q"
  by (rule hoare_bind[OF hoare_set_add_call[OF assms(1,2)] assms(3)])

lemma hoare_bind_modify:
  assumes "⋀st. set_inv st ⟹ set_inv (g st)" "⋀a. hoare set_inv (f a) Q"
  shows "hoare set_inv (bind_m (modify g) f) Q"
  by (rule hoare_bind[OF hoare_modify_inv[where P = set_inv, OF assms(1)] assms(2)])

lemma check_next_W_inv: "hoare set_inv (check_next_W i val type) (λ_. set_inv)"
  unfolding check_next_W_def
  apply (rule hoare_bind[where Q = "λ_ st. set_inv st ∧ type = DAY_OF_MONTH"])
   apply (rule hoare_if)
   subgoal premises p
     apply (rule hoare_modify)
     using p by simp
   apply (rule hoare_throw)
  apply (rule hoare_pure)
  apply (rule hoare_bind_when)
  apply (rule hoare_bind_set_add)
    apply (simp add: is_type_def type_defs)
   apply (simp add: allowed_def type_defs)
  apply (rule hoare_return)
  apply simp
  done

lemma check_next_hash_inv: "hoare set_inv (check_next_hash i s val type) (λ_. set_inv)"
  unfolding check_next_hash_def Let_def
  apply (rule hoare_bind_when)
  apply (rule hoare_bind_when)
  apply (rule hoare_bind_lift)
    apply (rule parse_nth_nd)
   apply (rule TrueI)
  apply (rule hoare_bind_modify)
   apply simp
  apply (rule hoare_bind_set_add)
    apply (simp add: is_type_def type_defs)
   apply (simp add: allowed_def type_defs)
  apply (rule hoare_return)
  apply simp
  done

lemma pci_nd: "parse_char_int l c ≠ Diverges"
  by (simp add: parse_char_int_def split: option.splits)

lemma get_value_nd: "get_value v s i ≠ Diverges"
proof (cases "get_value_scan s i (int_to_string v)")
  case (Pair i' s1)
  then show ?thesis
    by (cases "parse_int s1") (simp_all add: get_value_def char_at_def Let_def split: if_splits)
qed

lemma add_ok_digit:
  assumes "is_type type" "0 ≤ val" "val ≤ year_max" "0 ≤ end" "end ≤ year_max" "0 ≤ incr" "incr ≤ year_max"
  shows "add_args_ok val end incr type"
  using assms by (simp add: add_args_ok_def)

lemma add_ok_end_m1:
  assumes "0 ≤ val" "val ≤ year_max" "0 ≤ incr" "incr ≤ year_max"
  shows "add_args_ok val (-1) incr type"
  using assms by (simp add: add_args_ok_def)

lemma add_ok_m1:
  assumes "0 ≤ val" "val ≤ year_max"
  shows "add_args_ok val (-1) (-1) type"
  using assms by (simp add: add_args_ok_def year_max_def)

lemma year_max_ge_9: "9 ≤ year_max" by (simp add: year_max_def)

definition small :: "int ⇒ bool" where "small x ⟷ 0 ≤ x ∧ x ≤ year_max"

lemma small_pci: "parse_char_int l c = Ok n ⟹ small n"
  using parse_char_int_bounds year_max_ge_9 by (fastforce simp: small_def)

lemma small_gv:
  assumes "get_value v s i = Ok vs" "small v"
  shows "small (vs_value vs)"
proof -
  from assms(2) have "0 ≤ v" by (simp add: small_def)
  from get_value_bounds[OF this assms(1)] show ?thesis by (simp add: small_def)
qed

lemma small_1: "small 1" by (simp add: small_def year_max_def)

lemma add_ok_small:
  assumes "is_type type" "small val" "small e" "small incr"
  shows "add_args_ok val e incr type"
  using assms by (simp add: add_args_ok_def small_def)

lemma add_ok_small_m1:
  assumes "small val" "small incr"
  shows "add_args_ok val (-1) incr type"
  using assms by (simp add: add_args_ok_def small_def)

lemma check_next_step_inv:
  assumes "is_type type" "small val"
  shows "hoare set_inv (check_next_step i s val type) (λ_. set_inv)"
  unfolding check_next_step_def Let_def
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_bind_lift[where R = small], rule pci_nd, erule small_pci)
  apply (rule hoare_if)
   apply (rule hoare_bind_add[OF assms(1)])
    apply (rule add_ok_small_m1[OF assms(2)], assumption)
   apply (rule hoare_return, simp)
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_if)
   apply (rule hoare_bind_lift[where R = "λvs. small (vs_value vs)"], rule get_value_nd)
    apply (erule small_gv, assumption)
   apply (rule hoare_bind_add[OF assms(1)])
    apply (rule add_ok_small_m1[OF assms(2)], assumption)
   apply (rule hoare_return, simp)
  apply (rule hoare_throw)
  done

lemma hoare_bind_if:
  assumes "c ⟹ hoare set_inv a Q" "¬ c ⟹ hoare set_inv b Q"
  shows "hoare set_inv (if c then a else b) Q"
  using assms by (rule hoare_if)

lemma check_next_range_inv:
  assumes "is_type type" "small val"
  shows "hoare set_inv (check_next_range i s val type) (λ_. set_inv)"
  unfolding check_next_range_def Let_def
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_bind_lift[where R = small], rule pci_nd, erule small_pci)
  apply (rule hoare_if)
   apply (rule hoare_bind_add[OF assms(1)])
    apply (rule add_ok_small[OF assms(1,2)], assumption, rule small_1)
   apply (rule hoare_return, simp)
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_bind_pair2[where Q = "λe i st. set_inv st ∧ small e"])
   apply (rule hoare_if)
    apply (rule hoare_bind_lift[where R = "λvs. small (vs_value vs)"], rule get_value_nd)
     apply (erule small_gv, assumption)
    apply (rule hoare_return, simp)
   apply (rule hoare_return, simp)
  apply (rule hoare_pure)
  apply (rule hoare_if)
   apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
   apply (rule hoare_bind_lift[where R = small], rule pci_nd, erule small_pci)
   apply (rule hoare_if)
    apply (rule hoare_bind_add[OF assms(1)])
     apply (rule add_ok_small[OF assms(1,2)], assumption+)
    apply (rule hoare_return, simp)
   apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
   apply (rule hoare_if)
    apply (rule hoare_bind_lift[where R = "λvs. small (vs_value vs)"], rule get_value_nd)
     apply (erule small_gv, assumption)
    apply (rule hoare_bind_add[OF assms(1)])
     apply (rule add_ok_small[OF assms(1,2)], assumption+)
    apply (rule hoare_return, simp)
   apply (rule hoare_bind_add[OF assms(1)])
    apply (rule add_ok_small[OF assms(1,2)], assumption+)
   apply (rule hoare_return, simp)
  apply (rule hoare_bind_add[OF assms(1)])
   apply (rule add_ok_small[OF assms(1,2)], assumption, rule small_1)
  apply (rule hoare_return, simp)
  done

lemma check_next_inv:
  assumes "is_type type" "small val"
  shows "hoare set_inv (check_next pos s val type) (λ_. set_inv)"
  unfolding check_next_def
  apply (rule hoare_if)
   apply (rule hoare_bind_add[OF assms(1)])
    apply (rule add_ok_m1)
     using assms(2) apply (simp_all add: small_def)
   apply (rule hoare_return, simp)
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_if, rule check_next_L_inv)
  apply (rule hoare_if, rule check_next_W_inv)
  apply (rule hoare_if, rule check_next_hash_inv)
  apply (rule hoare_if, rule check_next_range_inv[OF assms])
  apply (rule hoare_if, rule check_next_step_inv[OF assms])
  apply (rule hoare_throw)
  done

lemma store_digit_inv:
  assumes "is_type type"
  shows "hoare set_inv (store_digit i s c type) (λ_. set_inv)"
  unfolding store_digit_def Let_def
  apply (rule hoare_bind_lift[where R = small], rule pci_nd, erule small_pci)
  apply (rule hoare_if)
   apply (rule hoare_bind_add[OF assms])
    apply (rule add_ok_m1, simp add: small_def, simp add: small_def)
   apply (rule hoare_return, simp)
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_bind_pair2[where Q = "λv i st. set_inv st ∧ small v"])
   apply (rule hoare_if)
    apply (rule hoare_bind_lift[where R = "λvs. small (vs_value vs)"], rule get_value_nd)
     apply (erule small_gv, assumption)
    apply (rule hoare_return, simp)
   apply (rule hoare_return, simp)
  apply (rule hoare_pure)
  apply (rule check_next_inv[OF assms], assumption)
  done

lemma hoare_when_gen:
  assumes "c ⟹ hoare P m Q" "⋀st. P st ⟹ ¬ c ⟹ Q () st"
  shows "hoare P (when_m c m) Q"
  unfolding when_m_def by (rule hoare_if, rule assms(1), assumption, rule hoare_return, rule assms(2), assumption+)

lemma hoare_bind_when_modify:
  assumes "⋀st. set_inv st ⟹ set_inv (g st)" "⋀a. hoare set_inv (f a) Q"
  shows "hoare set_inv (bind_m (when_m c (modify g)) f) Q"
proof (rule hoare_bind[OF _ assms(2)])
  show "hoare set_inv (when_m c (modify g)) (λ_. set_inv)"
    by (rule hoare_when_gen[where P = set_inv], rule hoare_modify_inv[where P = set_inv, OF assms(1)], simp)
qed

lemma hoare_bind_when_add:
  assumes "c ⟹ is_type type ∧ add_args_ok v e inc type" "⋀a. hoare set_inv (f a) Q"
  shows "hoare set_inv (bind_m (when_m c (add_to_set v e inc type)) f) Q"
  by (rule hoare_bind[OF hoare_when_gen[where Q = "λ_. set_inv"] assms(2)])
     (use assms(1) add_to_set_inv in blast, simp)

lemma add_ok_all: "small incr ⟹ add_args_ok ALL_SPEC_INT (-1) incr type"
  by (simp add: add_args_ok_def small_def)

lemma store_last_inv:
  assumes "is_type type"
  shows "hoare set_inv (store_last i s type) (λ_. set_inv)"
  unfolding store_last_def Let_def
  apply (rule hoare_bind_when)
  apply (rule hoare_bind_when_modify, simp add: set_inv_def)
  apply (rule hoare_bind_when_add)
   apply (simp add: add_args_ok_def is_type_def type_defs year_max_def)
  apply (rule hoare_if)
   apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
   apply (rule hoare_bind[where Q = "λ_. set_inv"])
    apply (rule hoare_if)
     apply (rule hoare_bind_lift[where R = "λ_. True"], rule get_value_nd, rule TrueI)
     apply (rule hoare_bind_modify, simp)
     apply (rule hoare_bind_when)
     apply (rule hoare_return, simp)
    apply (rule hoare_return, simp)
   apply (rule hoare_if)
    apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
    apply (rule hoare_if)
     apply (rule hoare_bind_modify, simp)
     apply (rule hoare_return, simp)
    apply (rule hoare_return, simp)
   apply (rule hoare_return, simp)
  apply (rule hoare_return, simp)
  done

lemma store_star_inv:
  assumes "is_type type" "small ei"
  shows "hoare set_inv (store_star ei i s c type) (λ_. set_inv)"
  unfolding store_star_def Let_def
  apply (rule hoare_if)
   apply (rule hoare_bind_add[OF assms(1)])
    apply (rule add_ok_all, simp add: small_def year_max_def)
   apply (rule hoare_return, simp)
  apply (rule hoare_if, rule hoare_throw)
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_bind_pair2[where Q = "λincr i st. set_inv st ∧ small incr"])
   apply (rule hoare_if)
    apply (rule hoare_bind_when)
    apply (rule hoare_bind[where Q = "λ_. set_inv"])
     apply (rule hoare_if, rule hoare_throw)+
     apply (rule hoare_return, simp)
    apply (rule hoare_return, simp add: assms(2))
   apply (rule hoare_return, simp add: small_1)
  apply (rule hoare_pure)
  apply (rule hoare_bind_add[OF assms(1)])
   apply (rule add_ok_all, assumption)
  apply (rule hoare_return, simp)
  done

lemma store_question_inv:
  shows "hoare set_inv (store_question i s type) (λ_. set_inv)"
  unfolding store_question_def Let_def
  apply (rule hoare_bind_when)
  subgoal premises p
    apply (rule hoare_bind[where Q = "λst. set_inv"])
     apply (rule hoare_get_state, simp)
    apply (rule hoare_bind[where Q = "λ_. set_inv"])
     apply (rule hoare_when_gen)
      apply (rule hoare_if, rule hoare_throw)
      apply (rule hoare_when_gen, rule hoare_throw, simp)
     apply simp
    apply (rule hoare_bind_add)
      using p apply (auto simp: type_defs is_type_def)[1]
     using p apply (auto simp: add_args_ok_def type_defs year_max_def)[1]
    apply (rule hoare_return, simp)
    done
  done

lemma gmn_range: "-1 ≤ get_month_number s ∧ get_month_number s ≤ 11"
  by (auto simp: get_month_number_def month_map_def dest!: map_of_SomeD split: option.splits)

lemma gdn_range: "-1 ≤ get_day_of_week_number s ∧ get_day_of_week_number s ≤ 7"
  by (auto simp: get_day_of_week_number_def day_map_def dest!: map_of_SomeD split: option.splits)

lemma year_max_ge_12: "12 ≤ year_max" by (simp add: year_max_def)

lemma g1: "get_month_number s + 1 ≤ year_max" using gmn_range[of s] year_max_ge_12 by linarith
lemma g2: "-1 ≤ get_month_number s + 1" using gmn_range[of s] by linarith
lemma g3: "0 ≤ get_month_number s + 1" using gmn_range[of s] by linarith
lemma g4: "-1 ≤ get_day_of_week_number s" using gdn_range[of s] by linarith
lemma g5: "get_day_of_week_number s ≤ year_max" using gdn_range[of s] year_max_ge_12 by linarith

lemma store_name_finish_inv:
  assumes "is_type type" "0 ≤ sval" "sval ≤ year_max" "-1 ≤ eval" "eval ≤ year_max"
  shows "hoare set_inv (store_name_finish i sval eval type) (λ_. set_inv)"
  unfolding store_name_finish_def Let_def
  apply (rule hoare_bind_add[OF assms(1)])
   apply (insert assms(2-5))
   apply (cases "eval = -1"; simp add: add_args_ok_def year_max_def ALL_SPEC_INT_def NO_SPEC_INT_def; presburger)
  apply (rule hoare_return, simp)
  done

lemma substring_nd: "substring l s a b ≠ Diverges"
  by (simp add: substring_def del: find_next_white_space.simps)

lemma store_name_inv:
  assumes "is_type type"
  shows "hoare set_inv (store_name i s type) (λ_. set_inv)"
  unfolding store_name_def Let_def
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule substring_nd, rule TrueI)
  apply (rule hoare_if)
   apply (rule hoare_bind_when)
   apply (rule hoare_bind_pair2[where Q = "λi e st. set_inv st ∧ -1 ≤ e ∧ e ≤ year_max"])
    apply (rule hoare_if)
     apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
     apply (rule hoare_if)
      apply (rule hoare_bind_lift[where R = "λ_. True"], rule substring_nd, rule TrueI)
      apply (rule hoare_bind_when)
      apply (rule hoare_return, simp add: g1 g2)
     apply (rule hoare_return, simp add: year_max_def)
    apply (rule hoare_return, simp add: year_max_def)
   apply (rule hoare_pure)
   apply (rule store_name_finish_inv)
       apply (simp add: is_type_def type_defs)
      apply (simp add: g3)
     apply (simp add: g1)
    apply simp
   apply simp
  apply (rule hoare_if)
   apply (rule hoare_bind_when)
   apply (rule hoare_bind_pair2[where Q = "λi e st. set_inv st ∧ -1 ≤ e ∧ e ≤ year_max"])
    apply (rule hoare_if)
     apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
     apply (rule hoare_if)
      apply (rule hoare_bind_lift[where R = "λ_. True"], rule substring_nd, rule TrueI)
      apply (rule hoare_bind_when)
      apply (rule hoare_return, simp add: g4 g5)
     apply (rule hoare_if)
      apply (rule hoare_bind_lift[where R = "λ_. True"], rule parse_nth_nd, rule TrueI)
      apply (rule hoare_bind_modify, simp)
      apply (rule hoare_return, simp add: year_max_def)
     apply (rule hoare_if)
      apply (rule hoare_bind_modify, simp)
      apply (rule hoare_return, simp add: year_max_def)
     apply (rule hoare_return, simp add: year_max_def)
    apply (rule hoare_return, simp add: year_max_def)
   apply (rule hoare_pure)
   apply (rule store_name_finish_inv)
       apply (simp add: is_type_def type_defs)
      apply simp
     apply (simp add: g5)
    apply simp
   apply simp
  apply (rule hoare_throw)
  done

lemma gnv_nd: "get_numeric_value s i ≠ Diverges"
  by (simp add: get_numeric_value_def Let_def substring_def del: find_next_white_space.simps split: outcome.splits option.splits if_splits)

lemma store_expression_vals_inv:
  assumes "is_type type"
  shows "hoare set_inv (store_expression_vals pos s type) (λ_. set_inv)"
  unfolding store_expression_vals_def Let_def
  apply (rule hoare_bind[where Q = "λei st. set_inv st ∧ small ei"])
   apply (rule hoare_if)
    apply (rule hoare_bind_lift[where R = "λei. ei ≤ year_max"], rule gnv_nd)
     apply (erule get_numeric_value_bounds)
    apply (rule hoare_bind_when)
    apply (rule hoare_return, simp add: small_def)
   apply (rule hoare_return, simp add: small_def year_max_def)
  apply (rule hoare_pure)
  apply (rule hoare_if)
   apply (rule hoare_return, simp)
  apply (rule hoare_bind_lift[where R = "λ_. True"], rule lift_nd, rule TrueI)
  apply (rule hoare_if, rule store_name_inv[OF assms])
  apply (rule hoare_if, rule store_question_inv)
  apply (rule hoare_if, rule store_star_inv[OF assms], assumption)
  apply (rule hoare_if, rule store_last_inv[OF assms])
  apply (rule hoare_if, rule store_digit_inv[OF assms])
  apply (rule hoare_throw)
  done

lemma store_values_inv:
  assumes "is_type type"
  shows "hoare set_inv (store_values count vs type) (λ_. set_inv)"
proof (induction vs)
  case Nil
  show ?case by (simp add: hoare_return)
next
  case (Cons v vs)
  show ?case
    apply (simp only: store_values.simps)
    apply (rule hoare_bind_when)
    apply (rule hoare_bind_when)
    apply (rule hoare_bind[OF store_expression_vals_inv[OF assms]])
    apply (rule hoare_bind_when)
    apply (rule Cons.IH)
    done
qed

lemma build_fields_inv:
  shows "0 ≤ expr_on ⟹ hoare set_inv (build_fields tokens expr_on) (λ_. set_inv)"
proof (induction tokens arbitrary: expr_on)
  case Nil
  show ?case by (simp add: hoare_return)
next
  case (Cons token tokens)
  show ?case
    apply (simp only: build_fields.simps Let_def)
    apply (rule hoare_if, rule hoare_throw)
    apply (rule hoare_bind_when)+
    apply (rule hoare_bind[OF store_values_inv])
     apply (insert Cons.prems, simp add: is_type_def type_defs)
    apply (rule Cons.IH)
    using Cons.prems by simp
qed

lemma build_expression_inv: "hoare set_inv (build_expression e) (λ_. set_inv)"
  unfolding build_expression_def Let_def
  apply (rule hoare_bind[where Q = "λ_. set_inv"])
   apply (rule build_fields_inv, simp add: type_defs)
  apply (rule hoare_bind_when)
  apply (rule hoare_bind[where Q = "λ_. set_inv"])
   apply (rule hoare_when_gen)
    apply (rule hoare_bind[where Q = "λ_. set_inv"], rule store_expression_vals_inv)
     apply (simp add: is_type_def type_defs)
    apply (rule hoare_return, simp)
   apply simp
  apply (rule hoare_bind[where Q = "λst. set_inv"], rule hoare_get_state, simp)
  apply (rule hoare_when_gen)
   apply (rule hoare_when_gen, rule hoare_throw, simp)
  apply simp
  done

theorem parse_cron_set_inv:
  assumes "parse_cron e = Ok st"
  shows "set_inv st"
proof -
  have init: "set_inv initial_state" by (simp add: set_inv_def initial_state_def)
  from build_expression_inv init have h: "case build_expression (to_upper_case e) initial_state of
      Ok (_, st') ⇒ set_inv st' | Thrown _ ⇒ True | Diverges ⇒ False"
    unfolding hoare_def by blast
  with assms show ?thesis
    by (auto simp: parse_cron_def split: if_splits outcome.splits prod.splits)
qed

theorem parse_cron_terminates: "parse_cron e ≠ Diverges"
proof -
  have init: "set_inv initial_state" by (simp add: set_inv_def initial_state_def)
  from build_expression_inv init have h: "case build_expression (to_upper_case e) initial_state of
      Ok (_, st') ⇒ set_inv st' | Thrown _ ⇒ True | Diverges ⇒ False"
    unfolding hoare_def by blast
  then show ?thesis
    by (auto simp: parse_cron_def split: if_splits outcome.splits prod.splits)
qed

text ‹An accepted expression specifies exactly one of day-of-month and day-of-week (Cron.java:868-873): the
  other holds the @{text ‹?›} marker.›
lemma build_expression_xor:
  "hoare set_inv (build_expression e)
     (λ_ st. set_inv st ∧ ((NO_SPEC_INT ∈ days_of_month st) ≠ (NO_SPEC_INT ∈ days_of_week st)))"
  unfolding build_expression_def Let_def
  apply (rule hoare_bind[where Q = "λ_. set_inv"])
   apply (rule build_fields_inv, simp add: type_defs)
  apply (rule hoare_bind_when)
  apply (rule hoare_bind[where Q = "λ_. set_inv"])
   apply (rule hoare_when_gen)
    apply (rule hoare_bind[where Q = "λ_. set_inv"], rule store_expression_vals_inv)
     apply (simp add: is_type_def type_defs)
    apply (rule hoare_return, simp)
   apply simp
  apply (rule hoare_bind[where Q = "λs st. set_inv st ∧ st = s"], rule hoare_get_state, simp)
  apply (rule hoare_when_gen)
   apply (rule hoare_when_gen, rule hoare_throw, simp)
  apply simp
  done

theorem parse_cron_xor:
  assumes "parse_cron e = Ok st"
  shows "(NO_SPEC_INT ∈ days_of_month st) ≠ (NO_SPEC_INT ∈ days_of_week st)"
proof -
  have h: "case build_expression (to_upper_case e) initial_state of
      Ok (_, st') ⇒ set_inv st' ∧ ((NO_SPEC_INT ∈ days_of_month st') ≠ (NO_SPEC_INT ∈ days_of_week st'))
    | Thrown _ ⇒ True | Diverges ⇒ False"
    using build_expression_xor set_inv_initial unfolding hoare_def by blast
  with assms show ?thesis
    by (auto simp: parse_cron_def split: if_splits outcome.splits prod.splits)
qed

end

end
