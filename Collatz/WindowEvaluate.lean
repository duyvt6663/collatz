import Collatz.WindowDigits

namespace Collatz.Cycles.Window.Packed

variable (C : Scheme) (z w j : ℕ)

lemma branch_bounds (h : ℕ) : h + 1 ≤ C.branches z j h ∧ C.branches z j h ≤ h + 2 := by
  obtain ⟨he,hb⟩ := carry C.grid z j
  have hr : pos C.grid z (j+1) < C.grid.den := Nat.mod_lt _ (den_pos _)
  unfold Scheme.branches
  rcases C with ⟨_,_,_,_,G,_,_⟩
  cases G <;> simp only [Row.den,Row.num,Window.P,Window.Q] at he hr hb ⊢ <;> omega

lemma branch_succ (h : ℕ) :
    C.branches z j (h+1) = C.branches z j h + 1 := by
  have := (branch_bounds C z j h).1
  unfold Scheme.branches at *
  omega

lemma fee_step (h H : ℕ) (hh : H < C.branches z j h)
    (hn : 2 ≤ h ∧ (C.whole = true → j ≠ 0 ∧ j ≠ C.last)) :
    C.fee z w j (h+1) H = C.fee z w j h H + (C.phi (h+1) - C.phi h) := by
  have hb := (branch_bounds C z j h).2
  have a := (C.increase h H (by omega)).trans
    (Nat.add_le_add_right (C.base_price (pos C.grid z (j+1)+(w-z)) H) _)
  have hm : C.phi h ≤ C.phi (h+1) := C.phi_mono (Nat.le_succ h)
  let r := pos C.grid z j
  let r' := pos C.grid z (j+1)
  have e : C.extra j (h+1) H r r' (price C.grid C.S w (h+1)) =
      C.extra j h H r r' (price C.grid C.S w h) := by
    by_cases hw : C.whole = true
    · simp [Scheme.extra,(hn.2 hw).1,(hn.2 hw).2]
    simp [Scheme.extra,Scheme.bonus,hw,show 0 < h by omega]
  unfold Scheme.fee
  rw [e,add_right_comm _ (C.extra j h H r r' (price C.grid C.S w h))]
  have a' : C.phi H ≤ price C.grid C.S (pos C.grid z (j+1)+(w-z)) H + C.phi (h+1) :=
    a.trans (Nat.add_le_add_left hm _)
  rw [show price C.grid C.S (pos C.grid z (j+1)+(w-z)) H + C.phi (h+1) - C.phi H =
      price C.grid C.S (pos C.grid z (j+1)+(w-z)) H + C.phi h - C.phi H + (C.phi (h+1)-C.phi h) from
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

def term (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) (H : ℕ) : ℕ :=
  let n := C.branches z j h
  if C.allowed m h n H then prev H (C.mark m h n H) * D^(C.fee z w j h H) else 0

lemma direct_mod (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) :
    direct C z w j prev h m ≡ sigma (term C z w j prev h m) (C.branches z j h)
      [MOD D^C.top] := by
  apply sigma_mod
  intro H _
  unfold term
  dsimp only
  split
  · cases he : C.mark m h (C.branches z j h) H <;>
      simp only [Bool.false_eq_true, if_false, if_true] <;> exact shift_mod C _ _
  exact Nat.ModEq.refl _

lemma unmarked (prev : ℕ → Bool → ℕ) {h : ℕ} (hh : 2 ≤ h) (hx : C.whole = true → 6 ≤ h) :
    term C z w j prev h false = fun H => prev H false * D^(C.fee z w j h H) := by
  funext H
  by_cases hw : C.whole = true
  · have := hx hw
    simp [term,Scheme.allowed,Scheme.mark,show ¬ h ≤ 1 by omega,show h ≠ 0 by omega,
      show h ≠ 2 by omega,show h ≠ 3 by omega,show h ≠ 4 by omega,show h ≠ 5 by omega]
  simp [term,Scheme.allowed,Scheme.mark,hw,show ¬ h ≤ 1 by omega,show h ≠ 0 by omega]

/-- All unmarked sources of height at least six have the same successor
rule. Sharing their prefix works modulo the truncation power. -/
lemma row_mod (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) :
    row C z w j prev h m ≡ sigma (term C z w j prev h m) (C.branches z j h)
      [MOD D^C.top] := by
  induction h generalizing m with
  | zero => rw [row]; exact direct_mod C z w j prev 0 m
  | succ h ih =>
    rw [row]
    split
    · exact direct_mod C z w j prev _ _
    · rename_i he
      simp at he
      obtain ⟨⟨rfl,hh⟩,he⟩ := he
      have high : C.whole = true → 6 ≤ h := by
        intro hw
        simp [hw] at he
        omega
      specialize ih false
      rw [unmarked C z w j prev hh high] at ih
      rw [unmarked C z w j prev (by omega) (fun hw => (high hw).trans (by omega)),branch_succ, sigma]
      apply Nat.ModEq.add _ (shift_mod C _ _)
      refine ((shift_mod C _ _).trans (ih.mul_right _)).trans ?_
      rw [sigma_eq, Finset.sum_mul, ← sigma_eq]
      apply sigma_mod
      intro H hH
      rw [fee_step C z w j h H hH ⟨hh,by intro hw; simp [hw] at he; exact ⟨he.1.2, he.2⟩⟩,pow_add,mul_assoc]

lemma geometric (e n : ℕ) : sigma (fun h => 2^(h+e)) n ≤ 2^(n+e) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [sigma,show n+1+e = n+e+1 by omega,pow_succ]
    omega

def small (B z w : ℕ) : Prop := width C.grid B z w + 1 ≤ 128 * 2^(turns C.grid z C.len + 1)

lemma cap_bound {B z w : ℕ} (hs : small C B z w) (h : ℕ) :
    cap C.grid B z w (turns C.grid z C.len) h ≤ 256 * 2^h := by
  have he := Nat.mul_le_mul_right (2^h) hs
  rw [mul_right_comm 128] at he
  have h' : (width C.grid B z w + 1)*2^h / 2^(turns C.grid z C.len + 1) ≤ 128 * 2^h := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^(turns C.grid z C.len + 1) by positivity)
    exact (Nat.div_mul_le_self _ _).trans he
  have hp : 0 < 2^h := by positivity
  exact (Nat.sub_le ((width C.grid B z w + 1)*2^h / 2^(turns C.grid z C.len + 1) + 1) _).trans (by omega)

variable {C z w} {B : ℕ}

/-- A radix bound for every subtree. The sum of 2^H over successors
H ≤ h+1 is at most 4 times 2^h. -/
lemma holds_pk (hs : small C B z w) (ht : C.top < 8192) (k : ℕ) (hk : k ≤ C.len)
    (h b : ℕ) (m : Bool) (hb : b ≤ C.top) :
    Holds b (pk C B z w k h m) (C.walk B z w k h m b) (2^(h+(2*k+22))) := by
  induction k generalizing h b m with
  | zero =>
    rw [pk, Scheme.walk]
    let a := cap C.grid B z w (turns C.grid z C.len) h
    obtain ⟨l,u⟩ := ramp_bounds b ((hb.trans_lt ht).trans (by decide +kernel))
    refine ⟨a*ramp b, Nat.ModEq.refl _, ?_, ?_⟩
    · change b*a*D^b ≤ _
      rw [mul_comm b, mul_assoc, mul_left_comm D]
      exact Nat.mul_le_mul_left _ l
    rw [mul_left_comm D]
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul (cap_bound C hs h) (show b+1 ≤ 8192 by omega)).trans ?_
    rw [pow_add]
    norm_num
    omega
  | succ k ih =>
    let j := C.last-k
    let prev := pk C B z w k
    let fee := C.fee z w j h
    let N := C.branches z j h
    have he := Holds.sum N (term C z w j prev h m)
      (fun H => if C.allowed m h N H then
        C.walk B z w k H (C.mark m h N H) (b-fee H) else 0) (fun H => 2^(H+(2*k+22)))
      (b := b) (by
        intro H _
        unfold term
        dsimp only [N]
        split
        · exact Holds.delay (ih (by omega) H _ _ (by omega))
        exact ⟨0,by simp [Nat.ModEq]⟩)
    have hm : sigma (fun H => 2^(H+(2*k+22))) N ≤ 2^(h+(2*(k+1)+22)) := by
      refine (geometric _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
      have : N ≤ h + 2 := (branch_bounds C z j h).2
      omega
    have hr := (row_mod C z w j prev h m).symm.of_dvd (pow_dvd_pow D hb)
    rw [pk, Scheme.walk]
    split
    · rename_i e
      subst b
      exact ⟨0,by simp [Nat.ModEq,ramp]⟩
    · exact (he.weaken hm).changePoly hr

lemma short_correct (hs : small C B z w) (ht : C.top < 8192) (hc : C.cut ≤ 20)
    (t : ℕ) (hb : t+C.tip ≤ C.top) :
    C.deficit B z w t ≤ short C B z w t := by
  have he := Holds.sum C.cut (fun h => pk C B z w C.len h false)
    (fun h => C.walk B z w C.len h false (t+C.tip)) (fun h => 2^(h+(2*C.len+22)))
    (fun h _ => holds_pk hs ht C.len le_rfl h _ false hb)
  apply he.extract
  refine lt_of_le_of_lt (geometric _ _) ?_
  have := C.len_le
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show C.cut+(2*C.len+22) ≤ 130 by omega))
    (by decide +kernel : 2^130 < D)

end Collatz.Cycles.Window.Packed
