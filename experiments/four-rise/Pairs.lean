import Gemini
import Collatz.RiseCaps

/-!
# Cycle consequences using ten previously proved pair bounds

The four-rise bridge imports the cycle package from 430e090. The second
import is the published RiseCaps.lean from 31987db. The equivalence of
the counting conventions below follows the approach of Linh's Gemini
agent. Only these two pinned sources and the PR library are required.
-/
namespace Collatz.MCycles.FourRiseBridge

private theorem countTwos (n : ℕ) : RiseCaps.ctz n = padicValNat 2 n := by
  by_cases hn : n = 0
  · subst n
    rw [RiseCaps.ctz]
    simp
  have hd := RiseCaps.two_pow_ctz_dvd n
  have ho := RiseCaps.div_two_pow_ctz_odd (Nat.pos_of_ne_zero hn)
  refine Nat.le_antisymm ((padicValNat_dvd_iff_le hn).mp hd) ?_
  by_contra! bad
  have h : 2^(RiseCaps.ctz n+1) ∣ n := (padicValNat_dvd_iff_le hn).mpr bad
  rw [pow_succ] at h
  have he : 2 ∣ n / 2 ^ RiseCaps.ctz n := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide) (n := RiseCaps.ctz n) (a := 2))
    rwa [Nat.mul_div_cancel' hd]
  have := Nat.mod_eq_zero_of_dvd he
  omega

private theorem sameCount (r n : ℕ) : oddStepsInBlocks r n = RiseCaps.riseSum r n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [oddStepsInBlocks, RiseCaps.riseSum, ih]
    simp only [RiseCaps.riseStep, countTwos, nextValley, riseLen]

private theorem fromPair {N B : ℕ} (h : RiseCaps.RiseCap.Valid 2 N B) :
    RiseCap.Valid ⟨2,N,B⟩ := by
  intro x ho hx
  change oddStepsInBlocks 2 x ≤ B
  rw [sameCount]
  exact h x ho hx

def pairs : List RiseCap :=
  [⟨2, 315, 322⟩,
   ⟨2, 504, 514⟩,
   ⟨2, 807, 819⟩,
   ⟨2, 1344, 1352⟩,
   ⟨2, 2164, 2174⟩,
   ⟨2, 3485, 3494⟩,
   ⟨2, 5613, 5626⟩,
   ⟨2, 9040, 9054⟩,
   ⟨2, 14558, 14573⟩,
   ⟨2, 24305, 24328⟩]

theorem pairs_valid : ∀ c ∈ pairs, c.Valid := by
  intro c hc
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fromPair RiseCaps.riseCap_2_315_322
  · exact fromPair RiseCaps.riseCap_2_504_514
  · exact fromPair RiseCaps.riseCap_2_807_819
  · exact fromPair RiseCaps.riseCap_2_1344_1352
  · exact fromPair RiseCaps.riseCap_2_2164_2174
  · exact fromPair RiseCaps.riseCap_2_3485_3494
  · exact fromPair RiseCaps.riseCap_2_5613_5626
  · exact fromPair RiseCaps.riseCap_2_9040_9054
  · exact fromPair RiseCaps.riseCap_2_14558_14573
  · exact fromPair RiseCaps.riseCap_2_24305_24328

private theorem combined {xs : List RiseCap} (h : ∀ c ∈ xs, c.Valid) :
    ∀ c ∈ pairs ++ xs, c.Valid := by
  intro c hc
  exact (List.mem_append.mp hc).elim (pairs_valid c) (h c)

set_option maxHeartbeats 0
set_option maxRecDepth 120000

/-- All range and rise hypotheses are discharged by the imported theorems. -/
theorem noMCyclesUpTo_43 : NoMCyclesUpTo 43 :=
  noMCyclesUpTo_of_verified_gen 26 14331887572 (10^16) 43 [28,35,60] fareyRows21
    (pairs ++ localCaps) (by decide) verifiedBelow_2pow26 height_slack_26_le
    (combined localCaps_valid) (by decide +kernel)

/-- Only verification below 2^71 is assumed. -/
theorem noMCyclesUpTo_106 (hV : VerifiedBelow (2^71)) : NoMCyclesUpTo 106 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10^32) 106 [74,75,81,190] fareyRows
    (pairs ++ discharged) (by decide) hV (by simpa using height_slack_71_le)
    (combined discharged_valid) (by decide +kernel)

#print axioms noMCyclesUpTo_43
#print axioms noMCyclesUpTo_106

end Collatz.MCycles.FourRiseBridge
