import Collatz.FourRise.SevenTables

/-!
# Seven rises below 2^30

Use the 38-bit four-rise bound after three short rises. In the
remaining cases, each extra known odd or even step determines one
more bit of the input. The proof covers both early cutoffs and
arbitrarily long falls.
-/
namespace Collatz.FourRise
namespace Seven

set_option maxHeartbeats 0

private theorem fromLifts {x m u : ℕ} (hx : x < 2^30) (hm : m ≤ 30)
    (he : x ≡ u [MOD 2^m]) (ok : lifts m u = true) : steps 7 x ≤ 73 := by
  have hj : x / 2^m < 2^(30-m) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
    rwa [← pow_add, Nat.sub_add_cancel hm]
  unfold lifts at ok
  have hh := every_at ok hj
  change x % 2^m = u % 2^m at he
  change replay 6 73 (u % 2^m + 2^m*(x/2^m)) = true at hh
  rw [← he, Nat.mod_add_div] at hh
  exact replay_sound hh

private theorem third_checked {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hs : a+c ≤ 18) : third a c = true := by
  have h := checkedThird ((a-1)*17+(c-1)) (Nat.zero_le _) (by omega)
  have q : ((a-1)*17+(c-1))/17+1 = a := by omega
  have r : ((a-1)*17+(c-1))%17+1 = c := by omega
  simpa only [cell, q, r, if_pos hs] using h

private theorem long {x y z w a l c d e h : ℕ} (hx : x < 2^30)
    (b : Block x y a l) (b' : Block y z c d) (b'' : Block z w e h)
    (hs : 14 + 2 * min (l+d) 4 < a+c+e) : steps 7 x ≤ 73 := by
  have ha := b.up
  have hl := b.down
  have hc := b'.up
  have hd := b'.down
  by_cases ha' : 19 ≤ a
  · obtain ⟨j,hj⟩ := dvd_trans (Nat.pow_dvd_pow 2 ha') b.div
    have hh := checkedFirst (j-1) (Nat.zero_le _) (by omega)
    change replay 6 73 (2^19 * (j-1+1) - 1) = true at hh
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega), ← hj, Nat.add_sub_cancel] at hh
    exact replay_sound hh
  have tab := checkInv_sound Size38.inv
  have hr := checkedSecond (a-1) (Nat.zero_le _) (by omega)
  simp only [second, Nat.sub_add_cancel ha, Bool.and_eq_true] at hr
  by_cases h₁ : 30 ≤ a+l
  · rw [tab.endOne (by decide) (by decide) hx b (by omega) h₁]
    exact replay_sound hr.1
  by_cases h₂ : min 30 (19+l) ≤ a+c+l
  · have hh := every_at hr.2 (i := l-1) (by omega)
    rw [Nat.sub_add_cancel hl] at hh
    let m := min 30 (19+l)
    have hm : m ≤ 30 := Nat.min_le_left _ _
    have hv : 2^l * (Size38.table.get 91 a * (y+1)) ≡ 0 [MOD 2^m] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      apply dvd_trans (Nat.pow_dvd_pow 2 (show m ≤ l+(a+c) by omega))
      rw [pow_add, pow_add]
      exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (tab.div (by decide) (by omega)) b'.div)
    have ht := ((tab.firstLow b (by omega)).of_dvd
      (Nat.pow_dvd_pow 2 (show m ≤ 91 by omega))).trans (hv.add_left _)
    rw [Nat.add_zero] at ht
    exact fromLifts hx hm ht hh
  have ht := third_checked ha hc (by omega)
  unfold third at ht
  have hh := every_at ht (i := l-1) (by omega)
  simp only [Nat.sub_add_cancel hl, Bool.and_eq_true] at hh
  by_cases h₃ : 30 ≤ a+c+(l+d)
  · rw [tab.endBase (by decide) (by decide) hx b b' (by omega) h₃]
    exact replay_sound hh.1
  have hu := every_at hh.2 (i := d-1) (by omega)
  rw [Nat.sub_add_cancel hd] at hu
  let m := bits (l+d)
  have hm : m ≤ 30 := Nat.min_le_left _ _
  have hv : 2^(l+d) * (Size38.table.get 91 (a+c) * (z+1)) ≡ 0 [MOD 2^m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_trans (Nat.pow_dvd_pow 2 (show m ≤ l+d+(a+c+e) by unfold m bits; omega))
    rw [pow_add, pow_add 2 (a+c) e]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul
      (tab.div (i := a+c) (by decide) (by omega)) b''.div)
  have he := ((tab.left b b' (by omega)).of_dvd
    (Nat.pow_dvd_pow 2 (show m ≤ 91 by omega))).trans (hv.add_left _)
  rw [Nat.add_zero] at he
  exact fromLifts hx hm he hu

theorem bound (x : ℕ) (ho : x%2 = 1) (hx : x < 2^30) : steps 7 x ≤ 73 := by
  obtain ⟨l,b,hy⟩ := block ho
  obtain ⟨d,b',hz⟩ := block hy
  obtain ⟨h,b'',hw⟩ := block hz
  by_cases hs : rise x + rise (next x) + rise (next (next x)) ≤ 14 + 2 * min (l+d) 4
  · have ht := cap38 _ hw (afterThree hx b b' b'' hs)
    rw [steps, steps, steps]
    omega
  exact long hx b b' b'' (by omega)

end Seven

theorem seven30 (x : ℕ) (ho : x%2 = 1) (hx : x < 2^30) : steps 7 x ≤ 73 :=
  Seven.bound x ho hx

end Collatz.FourRise
