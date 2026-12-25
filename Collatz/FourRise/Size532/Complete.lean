import Collatz.FourRise.Size532.Prefix532
import Collatz.FourRise.Size532.Fall2Proof
import Collatz.FourRise.Size532.Fall7Proof
import Collatz.FourRise.Size532.Fall23Proof
import Collatz.FourRise.Size532.Fall53Proof
import Collatz.FourRise.Size532.Fall107Proof
import Collatz.FourRise.Size532.Fall188Proof
import Collatz.FourRise.Size532.Fall320Proof

namespace Collatz.FourRise.Dyadic.Run532

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

theorem complete : Cap 532 554 := by
  apply Windows.sound (P := 1088) (k := 556) (u := top.get 1088)
    (checkInv_sound inverse) (by decide) (by decide) (by decide) (cutoffs.mono (by decide))
  intro f hf
  by_cases h7 : f < 7
  · exact ⟨2, 7, 1, 1, by omega, Or.inl h7, Fall2.limits, Fall2.checked⟩
  by_cases h23 : f < 23
  · exact ⟨7, 23, 5, 3, by omega, Or.inl h23, Fall7.limits, Fall7.checked⟩
  by_cases h53 : f < 53
  · exact ⟨23, 53, 15, 9, by omega, Or.inl h53, Fall23.limits, Fall23.checked⟩
  by_cases h107 : f < 107
  · exact ⟨53, 107, 34, 20, by omega, Or.inl h107, Fall53.limits, Fall53.checked⟩
  by_cases h188 : f < 188
  · exact ⟨107, 188, 68, 40, by omega, Or.inl h188, Fall107.limits, Fall107.checked⟩
  by_cases h320 : f < 320
  · exact ⟨188, 320, 119, 70, by omega, Or.inl h320, Fall188.limits, Fall188.checked⟩
  exact ⟨320, 999, 202, 119, by omega, Or.inr (by decide), Fall320.limits, Fall320.checked⟩

end Collatz.FourRise.Dyadic.Run532
