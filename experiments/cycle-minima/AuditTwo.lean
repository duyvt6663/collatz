import Counterexample
#print Collatz.T
#print Collatz.T₁
#print Collatz.IsMCycle
#print Collatz.NoMCyclesUpTo
#print Collatz.ReachesOne
#check TwoRise.two_legs
#check TwoRise.no_two
#check TwoRise.up_to_two
#check TwoRise.permanent
#check TwoRise.bounded_returns

example : Collatz.NoMCyclesUpTo 2 := TwoRise.up_to_two
example : ¬ ∃ x, Collatz.IsMCycle 2 x := fun ⟨x,hx⟩ => TwoRise.no_two x hx
example : Collatz.T₁^[2] 1 = 1 ∧ Collatz.T₁^[4] 1 = 1 := ⟨rfl, rfl⟩

#print axioms TwoRise.short
#print axioms TwoRise.small_return
#print axioms TwoRise.long_impossible
#print axioms TwoRise.two_legs
#print axioms TwoRise.no_two
#print axioms TwoRise.up_to_two
#print axioms TwoRise.permanent
#print axioms TwoRise.bounded_returns
