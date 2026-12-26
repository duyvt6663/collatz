import Collatz.FourRise.Size852.Prefix852
import Collatz.FourRise.PureBridge
import Collatz.FourRise.Size852.Pair858Cert
import Collatz.FourRise.Size852.Fall2Proof
import Collatz.FourRise.Size852.Fall9Proof
import Collatz.FourRise.Size852.Fall25Proof
import Collatz.FourRise.Size852.Fall58Proof
import Collatz.FourRise.Size852.Fall118Proof
import Collatz.FourRise.Size852.Fall212Proof
import Collatz.FourRise.Size852.Fall360Proof
import Collatz.FourRise.Size852.Fall585Proof

namespace Collatz.FourRise.Dyadic.Run852
open Collatz.FourRise.PureBridge

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

private theorem cap2_858_867 : Collatz.RiseCaps.RiseCap.Valid 2 858 867 :=
  Collatz.RiseCaps.validRange2_to_valid (Collatz.RiseCaps.CertLegacyR2.sound certPair858)

private theorem small_s_852 :
    ∀ s, 2 ≤ s → s < 13 →
      3 ^ s * 2 ^ (852 - 2 - s) ≤ 2 ^ 858 ∧ s + 867 ≤ 879 := by
  intro s hs_lo hs_hi
  rcases (show s = 2 ∨ 3 ≤ s by omega) with rfl | hs_2
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 3 ∨ 4 ≤ s by omega) with rfl | hs_3
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 4 ∨ 5 ≤ s by omega) with rfl | hs_4
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 5 ∨ 6 ≤ s by omega) with rfl | hs_5
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 6 ∨ 7 ≤ s by omega) with rfl | hs_6
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 7 ∨ 8 ≤ s by omega) with rfl | hs_7
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 8 ∨ 9 ≤ s by omega) with rfl | hs_8
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 9 ∨ 10 ≤ s by omega) with rfl | hs_9
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 10 ∨ 11 ≤ s by omega) with rfl | hs_10
  · exact ⟨by decide +kernel, by decide⟩
  rcases (show s = 11 ∨ 12 ≤ s by omega) with rfl | hs_11
  · exact ⟨by decide +kernel, by decide⟩
  obtain rfl : s = 12 := by omega
  exact ⟨by decide +kernel, by decide⟩

theorem complete : Cap 852 879 := by
  apply soundMin (sMin := 13) (N2 := 858) (B2 := 867)
    (P := 1733) (k := 881) (u := top.get 1733)
    (checkInv_sound inverse) (by decide) (by decide) (by decide) (by decide)
    cap2_858_867 small_s_852 (cutoffs.mono (by decide))
  intro f hf
  by_cases h9 : f < 9
  · exact ⟨2, 9, 6, 4, by omega, Or.inl h9, Fall2.limits, Fall2.checked⟩
  by_cases h25 : f < 25
  · exact ⟨9, 25, 9, 6, by omega, Or.inl h25, Fall9.limits, Fall9.checked⟩
  by_cases h58 : f < 58
  · exact ⟨25, 58, 18, 11, by omega, Or.inl h58, Fall25.limits, Fall25.checked⟩
  by_cases h118 : f < 118
  · exact ⟨58, 118, 37, 22, by omega, Or.inl h118, Fall58.limits, Fall58.checked⟩
  by_cases h212 : f < 212
  · exact ⟨118, 212, 74, 44, by omega, Or.inl h212, Fall118.limits, Fall118.checked⟩
  by_cases h360 : f < 360
  · exact ⟨212, 360, 133, 78, by omega, Or.inl h360, Fall212.limits, Fall212.checked⟩
  by_cases h585 : f < 585
  · exact ⟨360, 585, 226, 133, by omega, Or.inl h585, Fall360.limits, Fall360.checked⟩
  exact ⟨585, 1200, 368, 216, by omega, Or.inr (by decide), Fall585.limits, Fall585.checked⟩

end Collatz.FourRise.Dyadic.Run852
