import Collatz.FourRise
import Collatz.MCycles.Certificate

/-!
# Compatibility with the cycle branch, tested against 430e090

This file is optional until Collatz.MCycles.Certificate lands in main.
The exact definitions from that branch, including its original 26-entry
list, occur in the theorem statements below.
-/
namespace Collatz.MCycles.FourRiseBridge

theorem bound74 : RiseCap.Valid ⟨4, 74, 89⟩ := FourRise.cap74
theorem bound78 : RiseCap.Valid ⟨4, 78, 91⟩ := FourRise.cap78
theorem bound125 : RiseCap.Valid ⟨4, 125, 144⟩ := FourRise.cap125

theorem attains74 : ∃ x : ℕ, x%2 = 1 ∧ x < 2^74 ∧ oddStepsInBlocks 4 x = 89 :=
  FourRise.attained74

theorem attains78 : ∃ x : ℕ, x%2 = 1 ∧ x < 2^78 ∧ oddStepsInBlocks 4 x = 91 :=
  FourRise.attained78

theorem attains125 : ∃ x : ℕ, x%2 = 1 ∧ x < 2^125 ∧ oddStepsInBlocks 4 x = 144 :=
  FourRise.attained125

theorem attains203 : ∃ x : ℕ, x%2 = 1 ∧ x < 2^203 ∧ oddStepsInBlocks 4 x = 223 :=
  FourRise.attained203

theorem attains333 : ∃ x : ℕ, x%2 = 1 ∧ x < 2^333 ∧ oddStepsInBlocks 4 x = 354 :=
  FourRise.attained333

theorem attains532 : ∃ x : ℕ, x%2 = 1 ∧ x < 2^532 ∧ oddStepsInBlocks 4 x = 554 :=
  FourRise.attained532

theorem attains852 : ∃ x : ℕ, x%2 = 1 ∧ x < 2^852 ∧ oddStepsInBlocks 4 x = 879 :=
  FourRise.attained852

/-- Remove precisely the four-rise entries proved in this package. -/
def discharged : List RiseCap :=
  [⟨4, 74, 89⟩, ⟨4, 78, 91⟩, ⟨4, 125, 144⟩]

def pending : List RiseCap :=
  extendedCaps26.filter (fun c => decide (c ∉ discharged))

theorem pending_length : pending.length = 23 := by decide +kernel

theorem pending_four_length : (pending.filter (·.r == 4)).length = 4 := by decide +kernel

theorem discharge (other : ∀ c ∈ pending, c.Valid) :
    ∀ c ∈ extendedCaps26, c.Valid := by
  intro c hc
  by_cases h : c ∈ discharged
  · simp only [discharged, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact bound74
    · exact bound78
    · exact bound125
  · exact other c (List.mem_filter.mpr ⟨hc, decide_eq_true h⟩)

/-- Each hypothesis remains explicit. -/
theorem noMCyclesUpTo_133_of_pending
    (hV : VerifiedBelow (2 ^ 71))
    (other : ∀ c ∈ pending, c.Valid) : NoMCyclesUpTo 133 :=
  noMCyclesUpTo_133_of_extendedCaps26 hV (discharge other)

#print axioms noMCyclesUpTo_133_of_pending

end Collatz.MCycles.FourRiseBridge
