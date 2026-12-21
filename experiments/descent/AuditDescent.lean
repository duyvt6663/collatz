import DRise

open Collatz Descent Cycles
#print Collatz.T
#print Collatz.T₁
#print Collatz.ReachesOne
#print Collatz.Cycles.oddCount
#print Descent.Eligible
#print Descent.UpgradeStart
#print Descent.Dip
#print Descent.SafeTest
#print Descent.Survives
#check Descent.drop_of_deficit
#check Descent.drop_by_count
#check Descent.hit_by_count
#check Descent.small_by_late
#check Descent.late_iff
#check Descent.hit_by_window
#check Descent.slope_escape
#check Descent.fast_tail
#check Descent.no_escape_iff
#check Descent.upgrade_obstruction
#check Descent.upgrade_iff
#check Descent.landing_iff
#check Descent.two_more
#check Descent.two_obstruction
#check Descent.two_iff
#check Descent.exact_delay
#check Descent.least_on_path
#check Descent.Least.survives
#check Descent.test_iff
#check Descent.residual_iff
#check Descent.odd_excess
#check Descent.hard_family
#check Descent.hard_safe
#check Descent.delayed_upgrade

example : Conjecture ↔ ∀ z : ℕ, UpgradeStart z → Dip z 0 → Dip z 2 := two_iff
example : UpgradeStart 55672482473 ∧ T₁^[2] 55672482473 = 41754361855 ∧
    5*oddCount 55672482473 2 + 1 = 6 ∧
    (∀ i : Fin 29, 3*i.val < 5*oddCount 55672482473 i.val + 2) ∧
    5*oddCount 55672482473 29 + 2 ≤ 3*29 := by
  unfold UpgradeStart
  decide +kernel

#print axioms Descent.drop_of_deficit
#print axioms Descent.drop_by_count
#print axioms Descent.hit_by_count
#print axioms Descent.small_by_late
#print axioms Descent.late_iff
#print axioms Descent.hit_by_window
#print axioms Descent.slope_escape
#print axioms Descent.fast_tail
#print axioms Descent.no_escape_iff
#print axioms Descent.upgrade_obstruction
#print axioms Descent.upgrade_iff
#print axioms Descent.landing_iff
#print axioms Descent.two_more
#print axioms Descent.two_obstruction
#print axioms Descent.two_iff
#print axioms Descent.exact_delay
#print axioms Descent.least_on_path
#print axioms Descent.Least.survives
#print axioms Descent.test_iff
#print axioms Descent.residual_iff
#print axioms Descent.odd_excess
#print axioms Descent.hard_family
#print axioms Descent.hard_safe
#print axioms Descent.delayed_upgrade

#print Descent.TopStart
#check Descent.first_two
#print axioms Descent.first_two
#check Descent.late_descent
#print axioms Descent.late_descent
#check Descent.single_descent
#print axioms Descent.single_descent
#check Descent.last_odd
#print axioms Descent.last_odd
#check Descent.early_only
#print axioms Descent.early_only
#check Descent.top_iff
#print axioms Descent.top_iff
#check Descent.top_delay
#print axioms Descent.top_delay
