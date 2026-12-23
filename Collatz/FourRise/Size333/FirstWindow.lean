import Collatz.FourRise.Size333.Prefix333
import Collatz.FourRise.Size333.Scale1Proof

/-!
# The first window at 333 bits

Outside the long-prefix case, the first dyadic band rules out any
violation with at most three even steps in the first two falls, or at
least 330 odd steps in the first two rises. The statements below apply
to the actual odd-run lengths, independently of later bands.
-/

namespace Collatz.FourRise.Dyadic.Run333

set_option exponentiation.threshold 1024

private theorem visitOrRestore {P B N k Z S f C : ℕ}
    (ok : let x := candidate P k Z S f C
          x < 2^N → restore N B 0 x = true) :
    visit B (2^N) (2^k) Z (2^P-S) f C = true := by
  let x := candidate P k Z S f C
  change (Nat.ble (2^N) ((Z+((2^P-S+(2^k-C)) <<< f)) % (2^k <<< f)) ||
    replay 3 B ((Z+((2^P-S+(2^k-C)) <<< f)) % (2^k <<< f))) = true
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rcases Nat.lt_or_ge x (2^N) with hx | hx
  · exact ok hx
  · exact (Bool.or_eq_true _ _).mpr (Or.inl (Nat.ble_eq.mpr hx))

/-- The unshifted window, evaluated on the actual input. -/
private theorem firstWindow {x y z v w a c p q l d e h : ℕ}
    (hx : x < 2^333) (b₁ : Block x y a l) (b₂ : Block y z c d)
    (b₃ : Block z v p e) (b₄ : Block v w q h)
    (hl : a+c+l < 333) (many : 356 ≤ a+c+p+q+1)
    (small : l+d < 4 ∨ 329 < a+c) : steps 4 x ≤ 354 := by
  have tab := checkInv_sound inverse
  have hu := b₂.up
  have he := b₂.down
  have hl' := b₁.down
  have tests := Scale1.checked a (a+c) l b₁.up (Nat.mod_one _) (by omega) (by omega)
    hl' (by omega) hl
  by_cases edge : 333 ≤ a+c+(l+d)
  · have hstrip : strip 333 1 (a+c) := by unfold strip; omega
    have hw := tests.1 hstrip
    have eq := tab.endBase (by decide) (by decide : 333 ≤ 356) hx b₁ b₂ (by omega) edge
    change restore 333 354 0 (_ % 2^333) = true at hw
    rw [← eq] at hw
    exact restore_sound (z := x) (T := 0) (t := 0) hx (by simp [Moved]) (by decide) hw
  obtain ⟨C,hC,hj⟩ := tab.join (by decide) b₁ b₂ b₃ b₄ (by omega)
    (by omega : l+d < 333) many
  have ht := tests.2 (l+d) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) C hC
  exact visit_sound (visitOrRestore ht) hC.bound (by decide) hx hj

/-- A violation must have a short first prefix, two short rises in total
and at least four even steps between the first and third rises. -/
theorem required333 {x : ℕ} (ho : x%2 = 1) (hx : x < 2^333) (bad : 354 < steps 4 x) :
    ∃ l d, Block x (next x) (rise x) l ∧
      Block (next x) (next (next x)) (rise (next x)) d ∧
      rise x + l + rise (next x) ≤ 332 ∧ rise x + rise (next x) ≤ 329 ∧ 4 ≤ l+d := by
  obtain ⟨l,b₁,hy⟩ := block ho
  obtain ⟨d,b₂,hz⟩ := block hy
  obtain ⟨e,b₃,hv⟩ := block hz
  obtain ⟨h,b₄,_⟩ := block hv
  have short : rise x + l + rise (next x) < 333 := by
    by_contra! hlong
    have := sharpPrefix333.1 x ho hx ⟨l,b₁,hlong⟩
    omega
  have big := bad
  simp only [steps, Nat.add_zero] at big
  have necessary : ¬(l+d < 4 ∨ 329 < rise x + rise (next x)) := by
    intro small
    exact bad.not_ge (firstWindow hx b₁ b₂ b₃ b₄ (by omega) (by omega) small)
  exact ⟨l,d,b₁,b₂,by omega,by omega,by omega⟩

end Collatz.FourRise.Dyadic.Run333
