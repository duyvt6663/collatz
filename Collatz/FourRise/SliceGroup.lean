import Collatz.FourRise.SliceAlign

/-! # Extracting one fall length from the three overlapping tests -/
namespace Collatz.FourRise.Slice

variable {t : Data} {N B P r mask Z W D g H Q start f j n : ℕ}

private theorem scan_at (ok : scanFrom t N B P r mask Z W D start = true)
    (lo : start ≤ f) (hi : f < start+D) :
    probeCode t N B P r mask Z W f = true := by
  have h := every_at ok (i := f-start) (by omega)
  rw [valB_eq, show Nat.add start (f-start) = f from Nat.add_sub_of_le lo] at h
  exact h

private theorem back_at (need : ∀ u, 2 ≤ u → u ≤ f → f < u+3*D → noBit Z g H Q u = false)
    (lo : start ≤ f) (hi : f+j < start+3*D) :
    back Z g H Q start j = false := by
  rw [back, valB_eq]
  cases he : Nat.ble (Nat.add j 2) start
  · rfl
  have h : j+2 ≤ start := Nat.le_of_ble_eq_true he
  exact need (start-j) (by omega) (by omega) (by omega)

private theorem next_at (need : ∀ u, 2 ≤ u → u ≤ f → f < u+3*D → noBit Z g H Q u = false)
    (hs : 2 ≤ start) (lo : start+j ≤ f) (hi : f < start+3*D) :
    forward Z g H Q start j = false := by
  rw [forward, valB_eq]
  exact need (start+j) (by omega) lo (by omega)

theorem group_at (need : ∀ u, 2 ≤ u → u ≤ f → f < u+3*D → noBit Z g H Q u = false)
    (hs : 2 ≤ start) (lo : start ≤ f) (hi : f < start+3*D)
    (ok : atGroup t N B P r mask Z W D g H Q start = true) :
    probeCode t N B P r mask Z W f = true := by
  simp only [atGroup, need start hs lo hi, Bool.false_or, Bool.and_eq_true] at ok
  by_cases h₁ : f < start+D
  · have h := ok.1.1
    have hm := back_at (j := D) need lo (by omega)
    have hmm := back_at (j := D*2) need lo (by omega)
    rw [hm, show Nat.mul D 2 = D*2 from rfl, hmm, Bool.false_or, Bool.false_or] at h
    exact scan_at h lo h₁
  have hp := next_at (j := D) need hs (by omega) hi
  by_cases h₂ : f < start+D*2
  · have h := ok.1.2
    have hm := back_at (j := D) need lo (by omega)
    rw [hm, hp, Bool.false_or, Bool.false_or] at h
    exact scan_at (start := start+D) h (by omega) (by omega)
  have h := ok.2
  have hpp := next_at (j := D*2) need hs (by omega) hi
  rw [hp, show Nat.mul D 2 = D*2 from rfl, hpp, Bool.false_or, Bool.false_or] at h
  exact scan_at (start := start+D*2) h (by omega) (by omega)

theorem groups_at (hd : 0 < D) (hs : 2 ≤ start)
    (need : ∀ u, 2 ≤ u → u ≤ f → f < u+3*D → noBit Z g H Q u = false)
    (lo : start ≤ f) (hi : f < start+n)
    (ok : every (fun i => valB (Nat.add start (Nat.mul (Nat.mul 3 D) i))
      (atGroup t N B P r mask Z W D g H Q)) ((n+3*D-1)/(3*D)) = true) :
    probeCode t N B P r mask Z W f = true := by
  let i := (f-start)/(3*D)
  have hw : 0 < 3*D := by omega
  have hmod : (f-start)%(3*D) < 3*D := Nat.mod_lt _ hw
  have he : 3*D*i + (f-start)%(3*D) = f-start := Nat.div_add_mod _ _
  have hi' : i < (n+3*D-1)/(3*D) := by
    apply (Nat.le_div_iff_mul_le hw).mpr
    rw [Nat.succ_mul, Nat.mul_comm i]
    omega
  have h := every_at ok hi'
  rw [valB_eq] at h
  exact group_at (start := start+3*D*i) need (by omega) (by omega) (by omega) h

end Collatz.FourRise.Slice
