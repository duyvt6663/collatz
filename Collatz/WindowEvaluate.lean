import Collatz.WindowDigits

namespace Collatz.Cycles.Window.Packed

variable (C : Scheme) (z w j : ℕ)

lemma branch_bounds (h : ℕ) : h + 1 ≤ Scheme.branches z j h ∧ Scheme.branches z j h ≤ h + 2 := by
  obtain ⟨he,hb⟩ := carry z j
  have hr : pos z (j+1) < Q := Nat.mod_lt _ (by decide)
  unfold Scheme.branches
  unfold Q P at he
  unfold Q at hr
  omega

lemma branch_succ (h : ℕ) :
    Scheme.branches z j (h+1) = Scheme.branches z j h + 1 := by
  have := (branch_bounds z j h).1
  unfold Scheme.branches at *
  omega

lemma fee_step (h H : ℕ) (hh : H < Scheme.branches z j h)
    (hn : ¬ (h = 0 ∧ (j = 0 ∨ j = 40))) :
    C.fee z w j (h+1) H = C.fee z w j h H + (C.phi (h+1) - C.phi h) := by
  have hb := (branch_bounds z j h).2
  have a := (C.increase h H (by omega)).trans
    (Nat.add_le_add_right (C.base_price (pos z (j+1)+(w-z)) H) _)
  have hm : C.phi h ≤ C.phi (h+1) := C.phi_mono (Nat.le_succ h)
  have e : C.extra j (h+1) H = C.extra j h H := by
    by_cases hh : h = 0
    · simp [Scheme.extra,show j ≠ 0 by omega,show j ≠ 40 by omega]
    simp [Scheme.extra,Scheme.bonus,Nat.pos_of_ne_zero hh]
  unfold Scheme.fee
  rw [e,add_right_comm _ (C.extra j h H)]
  have a' : C.phi H ≤ price C.S (pos z (j+1)+(w-z)) H + C.phi (h+1) :=
    a.trans (Nat.add_le_add_left hm _)
  rw [show price C.S (pos z (j+1)+(w-z)) H + C.phi (h+1) - C.phi H =
      price C.S (pos z (j+1)+(w-z)) H + C.phi h - C.phi H + (C.phi (h+1)-C.phi h) from
    Nat.add_right_cancel (m := C.phi H) (by
      rw [Nat.sub_add_cancel a',add_right_comm _ _ (C.phi H),Nat.sub_add_cancel a,
        add_assoc, Nat.add_sub_of_le hm])]

lemma shift_mod (a e : ℕ) : shift C a e ≡ a * D^e [MOD D^C.top] := by
  unfold shift D
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, pow_mul, pow_mul]
  exact Nat.mod_modEq _ _

lemma sigma_mod {a b : ℕ → ℕ} {n m : ℕ} (h : ∀ i < n, a i ≡ b i [MOD m]) :
    sigma a n ≡ sigma b n [MOD m] := by
  induction n with
  | zero => exact Nat.ModEq.refl 0
  | succ n ih => exact (ih fun i hi => h i (by omega)).add (h n (by omega))

/-- Sharing the prefix in the backward transfer is valid modulo the truncation
power. Only the initial and final rows depend on the source being zero. -/
lemma row_mod (prev : ℕ → ℕ) (h : ℕ) :
    row C z w j prev h ≡
    sigma (fun H => prev H * D^(C.fee z w j h H)) (Scheme.branches z j h) [MOD D^C.top] := by
  induction h with
  | zero =>
    rw [row]
    exact sigma_mod fun H _ => shift_mod C _ _
  | succ h ih =>
    rw [row]
    split
    · rename_i he
      simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      rw [he.1]
      exact sigma_mod fun H _ => shift_mod C _ _
    · rename_i he
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
      rw [branch_succ, sigma]
      apply Nat.ModEq.add _ (shift_mod C _ _)
      refine ((shift_mod C _ _).trans (ih.mul_right _)).trans ?_
      rw [sigma_eq, Finset.sum_mul, ← sigma_eq]
      apply sigma_mod
      intro H hH
      rw [fee_step C z w j h H hH he,pow_add,mul_assoc]

lemma geometric (e n : ℕ) : sigma (fun h => 2^(h+e)) n ≤ 2^(n+e) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [sigma,show n+1+e = n+e+1 by omega,pow_succ]
    omega

def small (B z w : ℕ) : Prop := width B z w + 1 ≤ 128 * 2^(turns z 41 + 1)

lemma cap_bound {B z w : ℕ} (hs : small B z w) (h : ℕ) :
    cap B z w (turns z 41) h ≤ 256 * 2^h := by
  have he := Nat.mul_le_mul_right (2^h) hs
  rw [mul_right_comm 128] at he
  have h' : (width B z w + 1)*2^h / 2^(turns z 41 + 1) ≤ 128 * 2^h := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^(turns z 41 + 1) by positivity)
    exact (Nat.div_mul_le_self _ _).trans he
  have hp : 0 < 2^h := by positivity
  exact (Nat.sub_le ((width B z w + 1)*2^h / 2^(turns z 41 + 1) + 1) _).trans (by omega)

variable {C z w} {B : ℕ}

/-- A radix bound for every subtree. The sum of 2^H over successors
H ≤ h+1 is at most 4 times 2^h. -/
lemma holds_pk (hs : small B z w) (ht : C.top < 8192) (k : ℕ) (hk : k ≤ 41)
    (h b : ℕ) (hb : b ≤ C.top) :
    Holds b (pk C B z w k h) (C.walk B z w k h b) (2^(h+(2*k+22))) := by
  induction k generalizing h b with
  | zero =>
    rw [pk, Scheme.walk]
    let a := cap B z w (turns z 41) h
    obtain ⟨l,u⟩ := ramp_bounds b ((hb.trans_lt ht).trans (by decide +kernel))
    refine ⟨a*ramp b, Nat.ModEq.refl _, ?_, ?_⟩
    · change b*a*D^b ≤ _
      rw [mul_comm b, mul_assoc, mul_left_comm D]
      exact Nat.mul_le_mul_left _ l
    rw [mul_left_comm D]
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul (cap_bound hs h) (show b+1 ≤ 8192 by omega)).trans ?_
    rw [pow_add]
    norm_num
    omega
  | succ k ih =>
    let j := 40-k
    let prev := pk C B z w k
    let fee := C.fee z w j h
    let N := Scheme.branches z j h
    have he := Holds.sum N (fun H => prev H * D^(fee H))
      (fun H => C.walk B z w k H (b-fee H)) (fun H => 2^(H+(2*k+22)))
      (b := b) (fun H _ => Holds.delay (ih (by omega) H _ (by omega)))
    have hm : sigma (fun H => 2^(H+(2*k+22))) N ≤ 2^(h+(2*(k+1)+22)) := by
      refine (geometric _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
      have : N ≤ h + 2 := (branch_bounds z j h).2
      omega
    have hr := (row_mod C z w j prev h).symm.of_dvd (pow_dvd_pow D hb)
    rw [pk, Scheme.walk]
    split
    · rename_i e
      subst b
      exact ⟨0,by simp [Nat.ModEq,ramp]⟩
    · exact (he.weaken hm).changePoly hr

lemma short_correct (hs : small B z w) (ht : C.top < 8192) (hc : C.cut ≤ 12)
    (t : ℕ) (hb : t+C.tip ≤ C.top) :
    C.deficit B z w t ≤ short C B z w t := by
  have he := Holds.sum C.cut (pk C B z w 41)
    (fun h => C.walk B z w 41 h (t+C.tip)) (fun h => 2^(h+(2*41+22)))
    (fun h _ => holds_pk hs ht 41 le_rfl h _ hb)
  apply he.extract
  refine lt_of_le_of_lt (geometric _ _) ?_
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show C.cut+(2*41+22) ≤ 116 by omega))
    (by decide +kernel : 2^116 < D)

end Collatz.Cycles.Window.Packed
