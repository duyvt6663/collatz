import ManyTail

#print Collatz.T
#print Collatz.T₁
#print Collatz.IsMCycle
#print Collatz.NoMCyclesUpTo
#print Collatz.ReachesOne
#print ManyRise.Chain
#print ManyRise.Period
#print ManyRise.Constraints
#print ManyRise.Eligible
#print ManyRise.CyclicWitness
#print ManyRise.Escapes
#print ManyRise.candidate
#print ManyRise.passes
#check ManyRise.cycle_bounds
#check ManyRise.exact_test
#check ManyRise.through_iff
#check ManyRise.up_to_thirteen
#check ManyRise.miss_iff
#check ManyRise.bounded_returns
#check ManyRise.all_tests_iff
#check ManyRise.conjecture_iff
#check ManyRise.repeat_minima
#check ManyRise.fourteen_distinct
#check ManyRise.every_tail
#check ManyRise.descent_iff
#check ManyRise.obstruction
#check ManyRise.false_positives
#check ManyRise.prefix_obstruction

example : Collatz.NoMCyclesUpTo 13 := ManyRise.up_to_thirteen
example : ManyRise.H 13 = 682 ∧ ManyRise.oddCap 13 = 943206 := by decide +kernel
example : ManyRise.Period 1 1 2 ∧ ¬ ManyRise.Period 13 1 26 := by decide +kernel
example : ¬ ∃ x, 2 < x ∧ Collatz.IsMCycle 13 x := by
  rintro ⟨x,hx,hc⟩
  exact ManyRise.up_to_thirteen 13 le_rfl x hx hc
#print axioms ManyRise.near
#print axioms ManyRise.small_hit
#print axioms ManyRise.cycle_bounds
#print axioms ManyRise.exact_test
#print axioms ManyRise.through_iff
#print axioms ManyRise.up_to_thirteen
#print axioms ManyRise.miss_iff
#print axioms ManyRise.bounded_returns
#print axioms ManyRise.all_tests_iff
#print axioms ManyRise.conjecture_iff
#print axioms ManyRise.repeat_minima
#print axioms ManyRise.fourteen_distinct
#print axioms ManyRise.every_tail
#print axioms ManyRise.descent_iff
#print axioms ManyRise.obstruction
#print axioms ManyRise.false_positives
#print axioms ManyRise.prefix_obstruction
#check ManyRise.boundary_example
#print axioms ManyRise.boundary_example
