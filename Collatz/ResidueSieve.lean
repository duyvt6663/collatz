import Collatz.Cycles

/-!
# Unconditional `VerifiedBelow` via an In-Kernel 2-Adic Residue-Class Sieve

This module proves `Collatz.VerifiedBelow B` unconditionally in Lean's kernel (`decide +kernel`)
without external axioms, `sorry`, or `native_decide`.
-/

namespace Collatz.ResidueSieve

open Collatz Collatz.Cycles

/-- `n` joins the `T₁`-orbit of some strictly smaller positive integer `m < n`. -/
def HasSmallerJoin (n : ℕ) : Prop :=
  ∃ m j k : ℕ, 0 < m ∧ m < n ∧ T₁^[j] m = T₁^[k] n

/-- Determinism of `T`: if `m` reaches `1` and `m`, `n` coalesce under `T₁`, then `n` reaches `1`. -/
theorem reachesOne_of_join {m n j k : ℕ} (hm : ReachesOne m) (hjoin : T₁^[j] m = T₁^[k] n) :
    ReachesOne n := by
  obtain ⟨b, _, hb⟩ := exists_iterate_T_eq_iterate_T₁ j m
  obtain ⟨c, _, hc⟩ := exists_iterate_T_eq_iterate_T₁ k n
  have hbc : T^[b] m = T^[c] n := hb.trans (hjoin.trans hc.symm)
  obtain ⟨a, ha⟩ := hm
  by_cases hba : b ≤ a
  · refine ⟨(a - b) + c, ?_⟩
    rw [Function.iterate_add_apply, ← hbc, ← Function.iterate_add_apply, Nat.sub_add_cancel hba, ha]
  · have hab : a ≤ b := by omega
    have hsplit : T^[b] m = T^[b - a] (T^[a] m) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
    have h1 : T^[c] n = T^[b - a] 1 := by
      rw [← hbc, hsplit, ha]
    rcases iterate_T_one (b - a) with h | h | h
    · exact ⟨c, h1.trans h⟩
    · refine ⟨2 + c, ?_⟩
      rw [Function.iterate_add_apply, h1, h]
      decide
    · refine ⟨1 + c, ?_⟩
      rw [Function.iterate_add_apply, h1, h]
      decide

/-- Strong induction: if every `1 < n < B` joins a smaller positive integer, `VerifiedBelow B` holds. -/
theorem verifiedBelow_of_joins {B : ℕ} (h : ∀ n : ℕ, 1 < n → n < B → HasSmallerJoin n) :
    VerifiedBelow B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0 hnB
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨0, rfl⟩
    · have hgt : 1 < n := by omega
      obtain ⟨m, j, k, hm0, hmn, hjoin⟩ := h n hgt hnB
      exact reachesOne_of_join (ih m hmn hm0 (Nat.lt_trans hmn hnB)) hjoin

/-! ## Coalescing Rules -/

lemma join_of_lt {n k : ℕ} (hn : 0 < n) (hlt : T₁^[k] n < n) : HasSmallerJoin n :=
  ⟨T₁^[k] n, 0, k, iterate_T₁_pos hn k, hlt, rfl⟩

lemma join_of_mod3_eq2 {n k : ℕ} (hmod : (T₁^[k] n) % 3 = 2) (hle : 2 * T₁^[k] n ≤ 3 * n) :
    HasSmallerJoin n := by
  set y := T₁^[k] n
  refine ⟨2 * (y / 3) + 1, 1, k, by omega, by omega, ?_⟩
  rw [Function.iterate_one, T₁_odd (by omega)]
  omega

lemma join_of_mod9_eq8 {n k : ℕ} (hmod : (T₁^[k] n) % 9 = 8) (hle : 4 * T₁^[k] n ≤ 9 * n + 4) :
    HasSmallerJoin n := by
  set y := T₁^[k] n
  refine ⟨4 * (y / 9) + 3, 2, k, by omega, by omega, ?_⟩
  change T₁ (T₁ (4 * (y / 9) + 3)) = y
  have h1 : T₁ (4 * (y / 9) + 3) = 6 * (y / 9) + 5 := by
    rw [T₁_odd (by omega)]; omega
  rw [h1, T₁_odd (by omega)]
  omega

lemma join_of_mod9_eq4 {n k : ℕ} (hmod : (T₁^[k] n) % 9 = 4) (hle : 8 * T₁^[k] n ≤ 9 * n + 4) :
    HasSmallerJoin n := by
  set y := T₁^[k] n
  refine ⟨8 * (y / 9) + 3, 3, k, by omega, by omega, ?_⟩
  change T₁ (T₁ (T₁ (8 * (y / 9) + 3))) = y
  have h1 : T₁ (8 * (y / 9) + 3) = 12 * (y / 9) + 5 := by
    rw [T₁_odd (by omega)]; omega
  have h2 : T₁ (12 * (y / 9) + 5) = 18 * (y / 9) + 8 := by
    rw [T₁_odd (by omega)]; omega
  rw [h1, h2, T₁_even (by omega)]
  omega

lemma join_of_mod9_eq2 {n k : ℕ} (hmod : (T₁^[k] n) % 9 = 2) (hle : 8 * T₁^[k] n ≤ 9 * n + 6) :
    HasSmallerJoin n := by
  set y := T₁^[k] n
  refine ⟨8 * (y / 9) + 1, 3, k, by omega, by omega, ?_⟩
  change T₁ (T₁ (T₁ (8 * (y / 9) + 1))) = y
  have h1 : T₁ (8 * (y / 9) + 1) = 12 * (y / 9) + 2 := by
    rw [T₁_odd (by omega)]; omega
  have h2 : T₁ (12 * (y / 9) + 2) = 6 * (y / 9) + 1 := by
    rw [T₁_even (by omega)]; omega
  rw [h1, h2, T₁_odd (by omega)]
  omega

/-! ## Dictionary-Free First-Order Strict Kernel Evaluators -/

private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 := by
  change x &&& 1 = x % 2
  have : 1 = 2 ^ 1 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod x 1]

private lemma beq_zero_iff (a : ℕ) : Nat.beq a 0 = true ↔ a = 0 := by
  cases a with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩

private lemma beq_zero_false_iff (a : ℕ) : Nat.beq a 0 = false ↔ a ≠ 0 := by
  cases a with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩
  | succ _ => exact ⟨fun _ h => Nat.noConfusion h, fun _ => rfl⟩

private lemma ite_cond_false {α : Sort*} [Decidable (false = true)] (a b : α) :
    (if false = true then a else b) = b := if_neg Bool.noConfusion

private lemma ite_cond_true {α : Sort*} [Decidable (true = true)] (a b : α) :
    (if true = true then a else b) = a := if_pos rfl

private lemma beq_land_one_true (xp : ℕ) (h : Nat.beq (Nat.land xp 1) 1 = true) :
    xp % 2 = 1 := by
  rw [land_one_eq_mod_two] at h
  exact Nat.eq_of_beq_eq_true h

private lemma beq_land_one_false (xp : ℕ) (h : Nat.beq (Nat.land xp 1) 1 = false) :
    xp % 2 = 0 := by
  rw [land_one_eq_mod_two] at h
  have hne : xp % 2 ≠ 1 := fun heq => by rw [heq] at h; cases h
  omega

/-- Dictionary-free `T₁` step operating directly on the predecessor `nat_lit` `xp`. -/
def fastT₁ : ℕ → ℕ
  | 0 => 0
  | xp + 1 =>
    if Nat.beq (Nat.land xp 1) 1 then Nat.add (Nat.shiftRight xp 1) 1
    else Nat.add (Nat.mul 3 (Nat.shiftRight xp 1)) 2

lemma fastT₁_eq (x : ℕ) : fastT₁ x = T₁ x := by
  cases x with
  | zero => decide
  | succ xp =>
    unfold fastT₁
    dsimp only
    cases h : Nat.beq (Nat.land xp 1) 1
    · rw [ite_cond_false]
      have h0 : xp % 2 = 0 := beq_land_one_false xp h
      rw [T₁_odd (by omega)]
      simp only [nat_add_eq, nat_mul_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
      omega
    · rw [ite_cond_true]
      have h1 : xp % 2 = 1 := beq_land_one_true xp h
      rw [T₁_even (by omega)]
      simp only [nat_add_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
      omega

/-- One strict trajectory step returning `0` once `n` drops or mod-3 coalesces.
All bound variables (`n`, `n3p = 3*n - 1`, `xp = x - 1`) are raw kernel `nat_lit`s with
zero `let` duplication. -/
def step1 (n n3p : ℕ) : ℕ → ℕ
  | 0 => 0
  | xp + 1 =>
    if Nat.ble (Nat.add xp 2) n then 0
    else if Nat.ble (Nat.add (Nat.shiftLeft xp 1) 1) n3p && Nat.beq (Nat.mod xp 3) 1 then 0
    else if Nat.beq (Nat.land xp 1) 1 then Nat.add (Nat.shiftRight xp 1) 1
    else fastT₁ (Nat.add (Nat.mul 3 (Nat.shiftRight xp 1)) 2)

lemma step1_sound {n n3p : ℕ} (x : ℕ) (hn : 0 < n) (hn3 : n3p + 1 = 3 * n)
    (hx : HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x) :
    HasSmallerJoin n ∨ ∃ k', T₁^[k'] n = step1 n n3p x := by
  rcases hx with hj | ⟨k, hkx⟩
  · exact Or.inl hj
  rcases x with _ | xp
  · exact Or.inl (join_of_lt (k := k) hn (by omega))
  unfold step1
  dsimp only
  cases h1 : Nat.ble (Nat.add xp 2) n
  · rw [ite_cond_false]
    cases h2 : (Nat.ble (Nat.add (Nat.shiftLeft xp 1) 1) n3p && Nat.beq (Nat.mod xp 3) 1)
    · rw [ite_cond_false]
      cases h3 : Nat.beq (Nat.land xp 1) 1
      · rw [ite_cond_false]
        have h0 : xp % 2 = 0 := beq_land_one_false xp h3
        refine Or.inr ⟨k + 2, ?_⟩
        have hs1 : T₁^[k + 1] n = Nat.add (Nat.mul 3 (Nat.shiftRight xp 1)) 2 := by
          rw [Function.iterate_succ_apply', hkx, T₁_odd (by omega)]
          simp only [nat_add_eq, nat_mul_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
          omega
        rw [Function.iterate_succ_apply', hs1, fastT₁_eq]
      · rw [ite_cond_true]
        have h1' : xp % 2 = 1 := beq_land_one_true xp h3
        refine Or.inr ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply', hkx, T₁_even (by omega)]
        simp only [nat_add_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
        omega
    · obtain ⟨hle, hm⟩ := Bool.and_eq_true_iff.mp h2
      have hle' : xp * 2 + 1 ≤ n3p := by
        have := Nat.le_of_ble_eq_true hle
        simpa [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq] using this
      have hm' : xp % 3 = 1 := Nat.eq_of_beq_eq_true hm
      refine Or.inl (join_of_mod3_eq2 (k := k) ?_ ?_)
      · rw [hkx]; omega
      · rw [hkx]; omega
  · refine Or.inl (join_of_lt (k := k) hn ?_)
    have := Nat.le_of_ble_eq_true h1
    simp only [nat_add_eq] at this
    omega

/-- Eight unrolled strict steps (`~12` `T₁` steps per `fuel` tick). -/
def step8 (n n3p x : ℕ) : ℕ :=
  step1 n n3p (step1 n n3p (step1 n n3p (step1 n n3p
    (step1 n n3p (step1 n n3p (step1 n n3p (step1 n n3p x)))))))

lemma step8_sound {n n3p : ℕ} (x : ℕ) (hn : 0 < n) (hn3 : n3p + 1 = 3 * n)
    (hx : HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x) :
    HasSmallerJoin n ∨ ∃ k', T₁^[k'] n = step8 n n3p x := by
  have h1 := step1_sound x hn hn3 hx
  have h2 := step1_sound _ hn hn3 h1
  have h3 := step1_sound _ hn hn3 h2
  have h4 := step1_sound _ hn hn3 h3
  have h5 := step1_sound _ hn hn3 h4
  have h6 := step1_sound _ hn hn3 h5
  have h7 := step1_sound _ hn hn3 h6
  exact step1_sound _ hn hn3 h7

def dropFromAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, n, n3p, x =>
    match step8 n n3p x with
    | 0 => true
    | yp + 1 => dropFromAux fuel n n3p (Nat.add yp 1)

def dropFrom (fuel n x : ℕ) : Bool :=
  match Nat.mul 3 n with
  | 0 => false
  | n3p + 1 => dropFromAux fuel n n3p x

lemma dropFromAux_sound : ∀ (fuel n n3p x : ℕ), 0 < n → n3p + 1 = 3 * n →
    (HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x) →
    dropFromAux fuel n n3p x = true → HasSmallerJoin n
  | 0, _, _, _, _, _, _, h => by simp [dropFromAux] at h
  | fuel + 1, n, n3p, x, hn, hn3, hx, h => by
    unfold dropFromAux at h
    have hs := step8_sound x hn hn3 hx
    rcases heq : step8 n n3p x with _ | yp
    · rcases hs with hj | ⟨k', hk'⟩
      · exact hj
      · rw [heq] at hk'
        exact join_of_lt (k := k') hn (by omega)
    · rw [heq] at h hs
      exact dropFromAux_sound fuel n n3p (Nat.add yp 1) hn hn3 hs h

lemma dropFrom_sound (fuel n x : ℕ) (hn : 0 < n) (hx : HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x)
    (h : dropFrom fuel n x = true) : HasSmallerJoin n := by
  unfold dropFrom at h
  rcases heq : Nat.mul 3 n with _ | n3p
  · rw [heq] at h; cases h
  · rw [heq] at h
    have hn3 : n3p + 1 = 3 * n := by rw [← nat_mul_eq]; exact heq.symm
    exact dropFromAux_sound fuel n n3p x hn hn3 hx h

/-- State `(r, two_d, tr, p3)` of a 2-adic residue class `r + two_d * ℕ`. -/
structure Node where
  r : ℕ
  two_d : ℕ
  tr : ℕ
  p3 : ℕ

/-- Invariant of a 2-adic residue node at some depth `d`. -/
def Node.Valid (s : Node) : Prop :=
  0 < s.r ∧ 9 ∣ s.p3 ∧ ∃ d : ℕ, ∀ q : ℕ, T₁^[d] (s.r + s.two_d * q) = s.tr + s.p3 * q

def Node.child0 (s : Node) : Node :=
  if Nat.beq (Nat.land s.tr 1) 0 then
    ⟨s.r, Nat.shiftLeft s.two_d 1, Nat.shiftRight s.tr 1, s.p3⟩
  else
    ⟨s.r, Nat.shiftLeft s.two_d 1, Nat.shiftRight (Nat.add (Nat.mul 3 s.tr) 1) 1, Nat.mul 3 s.p3⟩

def Node.child1 (s : Node) : Node :=
  let tr1 := Nat.add s.tr s.p3
  if Nat.beq (Nat.land tr1 1) 0 then
    ⟨Nat.add s.r s.two_d, Nat.shiftLeft s.two_d 1, Nat.shiftRight tr1 1, s.p3⟩
  else
    ⟨Nat.add s.r s.two_d, Nat.shiftLeft s.two_d 1,
      Nat.shiftRight (Nat.add (Nat.mul 3 tr1) 1) 1, Nat.mul 3 s.p3⟩

lemma Node.child0_valid {s : Node} (hv : s.Valid) : s.child0.Valid := by
  obtain ⟨hr, hp9, d, hd⟩ := hv
  unfold Node.child0
  cases hbeq : Nat.beq (Nat.land s.tr 1) 0
  · rw [ite_cond_false]
    dsimp only [Node.Valid]
    have hpar : s.tr % 2 ≠ 0 := by
      rw [land_one_eq_mod_two] at hbeq
      exact (beq_zero_false_iff _).mp hbeq
    refine ⟨hr, dvd_mul_of_dvd_right hp9 3, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d * 2 * q = s.r + s.two_d * (2 * q) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q)]
    have h2 : s.p3 * (2 * q) = 2 * (s.p3 * q) := by ring
    have h3 : 3 * s.p3 * q = 3 * (s.p3 * q) := by ring
    rw [h2, h3]
    generalize s.p3 * q = k
    rw [T₁_odd (by omega)]
    omega
  · rw [ite_cond_true]
    dsimp only [Node.Valid]
    have hpar : s.tr % 2 = 0 := by
      rw [land_one_eq_mod_two] at hbeq
      exact (beq_zero_iff _).mp hbeq
    refine ⟨hr, hp9, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d * 2 * q = s.r + s.two_d * (2 * q) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q)]
    have h2 : s.p3 * (2 * q) = 2 * (s.p3 * q) := by ring
    rw [h2]
    generalize s.p3 * q = k
    rw [T₁_even (by omega)]
    omega

lemma Node.child1_valid {s : Node} (hv : s.Valid) : s.child1.Valid := by
  obtain ⟨hr, hp9, d, hd⟩ := hv
  unfold Node.child1
  dsimp only
  cases hbeq : Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0
  · rw [ite_cond_false]
    dsimp only [Node.Valid]
    have hpar : (s.tr + s.p3) % 2 ≠ 0 := by
      rw [land_one_eq_mod_two, nat_add_eq] at hbeq
      exact (beq_zero_false_iff _).mp hbeq
    refine ⟨Nat.add_pos_left hr s.two_d, dvd_mul_of_dvd_right hp9 3, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d + s.two_d * 2 * q = s.r + s.two_d * (2 * q + 1) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q + 1)]
    have h2 : s.tr + s.p3 * (2 * q + 1) = (s.tr + s.p3) + 2 * (s.p3 * q) := by ring
    have h3 : 3 * s.p3 * q = 3 * (s.p3 * q) := by ring
    rw [h2, h3]
    generalize s.p3 * q = k
    rw [T₁_odd (by omega)]
    omega
  · rw [ite_cond_true]
    dsimp only [Node.Valid]
    have hpar : (s.tr + s.p3) % 2 = 0 := by
      rw [land_one_eq_mod_two, nat_add_eq] at hbeq
      exact (beq_zero_iff _).mp hbeq
    refine ⟨Nat.add_pos_left hr s.two_d, hp9, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, nat_add_eq, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d + s.two_d * 2 * q = s.r + s.two_d * (2 * q + 1) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q + 1)]
    have h2 : s.tr + s.p3 * (2 * q + 1) = (s.tr + s.p3) + 2 * (s.p3 * q) := by ring
    rw [h2]
    generalize s.p3 * q = k
    rw [T₁_even (by omega)]
    omega

/-- Dictionary-free body of the 2-adic residue-class sieve.
Slope inequalities (`Nat.ble`) are placed before `Nat.mod` so division only occurs when
the slope bound holds. -/
def sieveBody (B singleFuel r two_d tr p3 : ℕ) (go : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  if Nat.ble B r then true
  else if Nat.ble p3 two_d && Nat.ble (Nat.add tr 1) r then true
  else if Nat.ble (Nat.mul 2 p3) (Nat.mul 3 two_d) &&
      Nat.ble (Nat.mul 2 tr) (Nat.mul 3 r) && Nat.beq (Nat.mod tr 3) 2 then true
  else if Nat.ble (Nat.mul 4 p3) (Nat.mul 9 two_d) &&
      Nat.ble (Nat.mul 4 tr) (Nat.add (Nat.mul 9 r) 4) && Nat.beq (Nat.mod tr 9) 8 then true
  else if Nat.ble (Nat.mul 8 p3) (Nat.mul 9 two_d) &&
      Nat.ble (Nat.mul 8 tr) (Nat.add (Nat.mul 9 r) 4) && Nat.beq (Nat.mod tr 9) 4 then true
  else if Nat.ble (Nat.mul 8 p3) (Nat.mul 9 two_d) &&
      Nat.ble (Nat.mul 8 tr) (Nat.add (Nat.mul 9 r) 6) && Nat.beq (Nat.mod tr 9) 2 then true
  else if Nat.ble B (Nat.add r (Nat.shiftLeft two_d 1)) then
    dropFrom singleFuel r tr &&
      (Nat.ble B (Nat.add r two_d) || dropFrom singleFuel (Nat.add r two_d) (Nat.add tr p3))
  else if Nat.ble (Nat.mul 2 p3) (Nat.mul 3 two_d) &&
      Nat.ble (Nat.mul 2 (Nat.add tr (Nat.shiftLeft p3 1)))
              (Nat.mul 3 (Nat.add r (Nat.shiftLeft two_d 1))) &&
      Nat.beq (Nat.mod tr 3) 2 then
    dropFrom singleFuel r tr && dropFrom singleFuel (Nat.add r two_d) (Nat.add tr p3)
  else if Nat.ble p3 two_d &&
      Nat.ble (Nat.add (Nat.add tr (Nat.shiftLeft p3 1)) 1)
              (Nat.add r (Nat.shiftLeft two_d 1)) then
    dropFrom singleFuel r tr && dropFrom singleFuel (Nat.add r two_d) (Nat.add tr p3)
  else
    (if Nat.beq (Nat.land tr 1) 0 then
      go r (Nat.shiftLeft two_d 1) (Nat.shiftRight tr 1) p3
    else
      go r (Nat.shiftLeft two_d 1) (Nat.shiftRight (Nat.add (Nat.mul 3 tr) 1) 1)
        (Nat.mul 3 p3)) &&
    (if Nat.beq (Nat.land (Nat.add tr p3) 1) 0 then
      go (Nat.add r two_d) (Nat.shiftLeft two_d 1) (Nat.shiftRight (Nat.add tr p3) 1) p3
    else
      go (Nat.add r two_d) (Nat.shiftLeft two_d 1)
        (Nat.shiftRight (Nat.add (Nat.mul 3 (Nat.add tr p3)) 1) 1) (Nat.mul 3 p3))

def sieveAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | _ + 1, _, _, 0, _, _, _ => false
  | _ + 1, _, _, _ + 1, 0, _, _ => false
  | _ + 1, _, _, _ + 1, _ + 1, _, 0 => false
  | fuel + 1, B, singleFuel, rp + 1, dp + 1, 0, p3p + 1 =>
    sieveBody B singleFuel (Nat.add rp 1) (Nat.add dp 1) 0 (Nat.add p3p 1)
      (sieveAux fuel B singleFuel)
  | fuel + 1, B, singleFuel, rp + 1, dp + 1, trp + 1, p3p + 1 =>
    sieveBody B singleFuel (Nat.add rp 1) (Nat.add dp 1) (Nat.add trp 1) (Nat.add p3p 1)
      (sieveAux fuel B singleFuel)

def sieve (fuel B singleFuel : ℕ) (s : Node) : Bool :=
  sieveAux fuel B singleFuel s.r s.two_d s.tr s.p3

private lemma mod3_preserved {tr p3 : ℕ} (hp9 : 9 ∣ p3)
    (h : Nat.beq (Nat.mod tr 3) 2 = true) (q : ℕ) : (tr + p3 * q) % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hp9
  have htr : tr % 3 = 2 := Nat.eq_of_beq_eq_true h
  have hmul : 9 * m * q = 9 * (m * q) := Nat.mul_assoc 9 m q
  rw [hmul]
  generalize m * q = k
  omega

private lemma mod9_preserved {tr p3 c : ℕ} (hp9 : 9 ∣ p3) (h : Nat.beq (Nat.mod tr 9) c = true)
    (q : ℕ) : (tr + p3 * q) % 9 = c := by
  obtain ⟨m, rfl⟩ := hp9
  have hc : tr % 9 = c := Nat.eq_of_beq_eq_true h
  have hmul : 9 * m * q = 9 * (m * q) := Nat.mul_assoc 9 m q
  rw [hmul]
  generalize m * q = k
  omega

private lemma sieveAux_unfold {fuel B singleFuel r two_d tr p3 : ℕ}
    (h : sieveAux (fuel + 1) B singleFuel r two_d tr p3 = true) :
    sieveBody B singleFuel r two_d tr p3 (sieveAux fuel B singleFuel) = true := by
  rcases r with _ | rp
  · simp [sieveAux] at h
  rcases two_d with _ | dp
  · simp [sieveAux] at h
  rcases p3 with _ | p3p
  · cases tr <;> simp [sieveAux] at h
  rcases tr with _ | trp
  · exact h
  · exact h

theorem sieveAux_sound : ∀ (fuel B singleFuel : ℕ) (s : Node),
    s.Valid → sieveAux fuel B singleFuel s.r s.two_d s.tr s.p3 = true →
    ∀ q : ℕ, s.r + s.two_d * q < B → HasSmallerJoin (s.r + s.two_d * q)
  | 0, _, _, _, _, h, _, _ => by simp [sieveAux] at h
  | fuel + 1, B, singleFuel, s, hv, h, q, hqB => by
    replace h := sieveAux_unfold h
    unfold sieveBody at h
    -- Branch 1: B <= s.r
    cases b1 : Nat.ble B s.r
    · rw [b1, ite_cond_false] at h
      -- Branch 2: p3 <= two_d and tr + 1 <= r
      cases b2 : (Nat.ble s.p3 s.two_d && Nat.ble (Nat.add s.tr 1) s.r)
      · rw [b2, ite_cond_false] at h
        -- Branch 3: mod 3 == 2
        cases b3 : (Nat.ble (Nat.mul 2 s.p3) (Nat.mul 3 s.two_d) &&
            Nat.ble (Nat.mul 2 s.tr) (Nat.mul 3 s.r) && Nat.beq (Nat.mod s.tr 3) 2)
        · rw [b3, ite_cond_false] at h
          -- Branch 4: mod 9 == 8
          cases b4 : (Nat.ble (Nat.mul 4 s.p3) (Nat.mul 9 s.two_d) &&
              Nat.ble (Nat.mul 4 s.tr) (Nat.add (Nat.mul 9 s.r) 4) &&
              Nat.beq (Nat.mod s.tr 9) 8)
          · rw [b4, ite_cond_false] at h
            -- Branch 5: mod 9 == 4
            cases b5 : (Nat.ble (Nat.mul 8 s.p3) (Nat.mul 9 s.two_d) &&
                Nat.ble (Nat.mul 8 s.tr) (Nat.add (Nat.mul 9 s.r) 4) &&
                Nat.beq (Nat.mod s.tr 9) 4)
            · rw [b5, ite_cond_false] at h
              -- Branch 6: mod 9 == 2
              cases b6 : (Nat.ble (Nat.mul 8 s.p3) (Nat.mul 9 s.two_d) &&
                  Nat.ble (Nat.mul 8 s.tr) (Nat.add (Nat.mul 9 s.r) 6) &&
                  Nat.beq (Nat.mod s.tr 9) 2)
              · rw [b6, ite_cond_false] at h
                -- Branch 7: B <= r + 2 * two_d
                cases b7 : Nat.ble B (Nat.add s.r (Nat.shiftLeft s.two_d 1))
                · rw [b7, ite_cond_false] at h
                  -- Branch 8: Tail-q mod 3
                  cases b8 : (Nat.ble (Nat.mul 2 s.p3) (Nat.mul 3 s.two_d) &&
                      Nat.ble (Nat.mul 2 (Nat.add s.tr (Nat.shiftLeft s.p3 1)))
                              (Nat.mul 3 (Nat.add s.r (Nat.shiftLeft s.two_d 1))) &&
                      Nat.beq (Nat.mod s.tr 3) 2)
                  · rw [b8, ite_cond_false] at h
                    -- Branch 9: Tail-q direct
                    cases b9 : (Nat.ble s.p3 s.two_d &&
                        Nat.ble (Nat.add (Nat.add s.tr (Nat.shiftLeft s.p3 1)) 1)
                                (Nat.add s.r (Nat.shiftLeft s.two_d 1)))
                    · rw [b9, ite_cond_false] at h
                      obtain ⟨hc0, hc1⟩ := Bool.and_eq_true_iff.mp h
                      have hc0' : sieveAux fuel B singleFuel
                          s.child0.r s.child0.two_d s.child0.tr s.child0.p3 = true := by
                        unfold Node.child0
                        cases h0 : Nat.beq (Nat.land s.tr 1) 0 <;>
                          simp only [h0, Bool.false_eq_true, ite_false, ite_true] at hc0 ⊢ <;>
                          exact hc0
                      have hc1' : sieveAux fuel B singleFuel
                          s.child1.r s.child1.two_d s.child1.tr s.child1.p3 = true := by
                        unfold Node.child1
                        dsimp only
                        cases h1 : Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0 <;>
                          simp only [h1, Bool.false_eq_true, ite_false, ite_true] at hc1 ⊢ <;>
                          exact hc1
                      rcases Nat.even_or_odd' q with ⟨q', rfl | rfl⟩
                      · have heq : s.r + s.two_d * (2 * q') =
                            s.child0.r + s.child0.two_d * q' := by
                          unfold Node.child0
                          cases Nat.beq (Nat.land s.tr 1) 0 <;>
                            simp only [Bool.false_eq_true, ite_false, ite_true,
                              nat_shl_eq, Nat.shiftLeft_eq, pow_one] <;> ring
                        rw [heq] at hqB ⊢
                        exact sieveAux_sound fuel B singleFuel s.child0
                          (s.child0_valid hv) hc0' q' hqB
                      · have heq : s.r + s.two_d * (2 * q' + 1) =
                            s.child1.r + s.child1.two_d * q' := by
                          unfold Node.child1; dsimp only
                          cases Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0 <;>
                            simp only [Bool.false_eq_true, ite_false, ite_true,
                              nat_shl_eq, nat_add_eq, Nat.shiftLeft_eq, pow_one] <;> ring
                        rw [heq] at hqB ⊢
                        exact sieveAux_sound fuel B singleFuel s.child1
                          (s.child1_valid hv) hc1' q' hqB
                    · rw [b9, ite_cond_true] at h
                      obtain ⟨hd0, hd1⟩ := Bool.and_eq_true_iff.mp h
                      obtain ⟨hp, ht2⟩ := Bool.and_eq_true_iff.mp b9
                      obtain ⟨hr, _, d, hd⟩ := hv
                      rcases q with _ | _ | q'
                      · simpa using dropFrom_sound singleFuel s.r s.tr hr
                          (Or.inr ⟨d, by simpa using hd 0⟩) hd0
                      · simpa [nat_add_eq] using dropFrom_sound singleFuel
                          (Nat.add s.r s.two_d) (Nat.add s.tr s.p3)
                          (Nat.add_pos_left hr s.two_d)
                          (Or.inr ⟨d, by simpa [nat_add_eq] using hd 1⟩) hd1
                      · have hp' := Nat.le_of_ble_eq_true hp
                        have ht2' : s.tr + s.p3 * 2 + 1 ≤ s.r + s.two_d * 2 := by
                          have := Nat.le_of_ble_eq_true ht2
                          simpa [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq] using this
                        refine join_of_lt (k := d) (by omega) ?_
                        rw [hd (q' + 2)]
                        have hmul : s.p3 * q' ≤ s.two_d * q' := Nat.mul_le_mul_right q' hp'
                        linarith
                  · rw [b8, ite_cond_true] at h
                    obtain ⟨hd0, hd1⟩ := Bool.and_eq_true_iff.mp h
                    obtain ⟨h12, hm⟩ := Bool.and_eq_true_iff.mp b8
                    obtain ⟨hp, ht2⟩ := Bool.and_eq_true_iff.mp h12
                    obtain ⟨hr, hp9, d, hd⟩ := hv
                    rcases q with _ | _ | q'
                    · simpa using dropFrom_sound singleFuel s.r s.tr hr
                        (Or.inr ⟨d, by simpa using hd 0⟩) hd0
                    · simpa [nat_add_eq] using dropFrom_sound singleFuel
                        (Nat.add s.r s.two_d) (Nat.add s.tr s.p3)
                        (Nat.add_pos_left hr s.two_d)
                        (Or.inr ⟨d, by simpa [nat_add_eq] using hd 1⟩) hd1
                    · have hp' : 2 * s.p3 ≤ 3 * s.two_d := Nat.le_of_ble_eq_true hp
                      have ht2' : 2 * (s.tr + s.p3 * 2) ≤ 3 * (s.r + s.two_d * 2) := by
                        have := Nat.le_of_ble_eq_true ht2
                        simpa [nat_mul_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq] using this
                      refine join_of_mod3_eq2 (k := d) ?_ ?_
                      · rw [hd (q' + 2)]; exact mod3_preserved hp9 hm (q' + 2)
                      · rw [hd (q' + 2)]
                        have hmul : (2 * s.p3) * q' ≤ (3 * s.two_d) * q' :=
                          Nat.mul_le_mul_right q' hp'
                        linarith
                · rw [b7, ite_cond_true] at h
                  obtain ⟨hd0, hd1⟩ := Bool.and_eq_true_iff.mp h
                  have hB2 : B ≤ s.r + s.two_d * 2 := by
                    have := Nat.le_of_ble_eq_true b7
                    simpa [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq] using this
                  obtain ⟨hr, _, d, hd⟩ := hv
                  rcases q with _ | _ | q'
                  · simpa using dropFrom_sound singleFuel s.r s.tr hr
                      (Or.inr ⟨d, by simpa using hd 0⟩) hd0
                  · rcases Bool.or_eq_true_iff.mp hd1 with hB1 | hd1'
                    · have : B ≤ s.r + s.two_d := Nat.le_of_ble_eq_true hB1; omega
                    · simpa [nat_add_eq] using dropFrom_sound singleFuel
                        (Nat.add s.r s.two_d) (Nat.add s.tr s.p3)
                        (Nat.add_pos_left hr s.two_d)
                        (Or.inr ⟨d, by simpa [nat_add_eq] using hd 1⟩) hd1'
                  · exfalso; nlinarith
              · obtain ⟨h12, hm⟩ := Bool.and_eq_true_iff.mp b6
                obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h12
                have hp' : 8 * s.p3 ≤ 9 * s.two_d := Nat.le_of_ble_eq_true hp
                have ht' : 8 * s.tr ≤ 9 * s.r + 6 := Nat.le_of_ble_eq_true ht
                obtain ⟨_, hp9, d, hd⟩ := hv
                refine join_of_mod9_eq2 (k := d) ?_ ?_
                · rw [hd q]; exact mod9_preserved hp9 hm q
                · rw [hd q]
                  have hmul : (8 * s.p3) * q ≤ (9 * s.two_d) * q := Nat.mul_le_mul_right q hp'
                  linarith
            · obtain ⟨h12, hm⟩ := Bool.and_eq_true_iff.mp b5
              obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h12
              have hp' : 8 * s.p3 ≤ 9 * s.two_d := Nat.le_of_ble_eq_true hp
              have ht' : 8 * s.tr ≤ 9 * s.r + 4 := Nat.le_of_ble_eq_true ht
              obtain ⟨_, hp9, d, hd⟩ := hv
              refine join_of_mod9_eq4 (k := d) ?_ ?_
              · rw [hd q]; exact mod9_preserved hp9 hm q
              · rw [hd q]
                have hmul : (8 * s.p3) * q ≤ (9 * s.two_d) * q := Nat.mul_le_mul_right q hp'
                linarith
          · obtain ⟨h12, hm⟩ := Bool.and_eq_true_iff.mp b4
            obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h12
            have hp' : 4 * s.p3 ≤ 9 * s.two_d := Nat.le_of_ble_eq_true hp
            have ht' : 4 * s.tr ≤ 9 * s.r + 4 := Nat.le_of_ble_eq_true ht
            obtain ⟨_, hp9, d, hd⟩ := hv
            refine join_of_mod9_eq8 (k := d) ?_ ?_
            · rw [hd q]; exact mod9_preserved hp9 hm q
            · rw [hd q]
              have hmul : (4 * s.p3) * q ≤ (9 * s.two_d) * q := Nat.mul_le_mul_right q hp'
              linarith
        · obtain ⟨h12, hm⟩ := Bool.and_eq_true_iff.mp b3
          obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h12
          have hp' : 2 * s.p3 ≤ 3 * s.two_d := Nat.le_of_ble_eq_true hp
          have ht' : 2 * s.tr ≤ 3 * s.r := Nat.le_of_ble_eq_true ht
          obtain ⟨_, hp9, d, hd⟩ := hv
          refine join_of_mod3_eq2 (k := d) ?_ ?_
          · rw [hd q]; exact mod3_preserved hp9 hm q
          · rw [hd q]
            have hmul : (2 * s.p3) * q ≤ (3 * s.two_d) * q := Nat.mul_le_mul_right q hp'
            linarith
      · obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp b2
        have hp' := Nat.le_of_ble_eq_true hp
        have ht' : s.tr + 1 ≤ s.r := Nat.le_of_ble_eq_true ht
        obtain ⟨hr, _, d, hd⟩ := hv
        refine join_of_lt (k := d) (by omega) ?_
        rw [hd q]
        have hmul : s.p3 * q ≤ s.two_d * q := Nat.mul_le_mul_right q hp'
        linarith
    · have := Nat.le_of_ble_eq_true b1; omega

theorem sieve_sound (fuel B singleFuel : ℕ) (s : Node) (hv : s.Valid)
    (h : sieve fuel B singleFuel s = true) :
    ∀ q : ℕ, s.r + s.two_d * q < B → HasSmallerJoin (s.r + s.two_d * q) :=
  sieveAux_sound fuel B singleFuel s hv h

/-! ## Root Node (`n ≡ 3 mod 4`) and 16-Way Tree Split -/

def rootNode : Node := ⟨3, 4, 8, 9⟩

lemma rootNode_valid : rootNode.Valid := by
  refine ⟨by decide, ⟨1, rfl⟩, 2, fun q => ?_⟩
  change T₁ (T₁ (3 + 4 * q)) = 8 + 9 * q
  have h1 : T₁ (3 + 4 * q) = 5 + 6 * q := by
    rw [T₁_odd (by omega)]; omega
  rw [h1, T₁_odd (by omega)]
  omega

def Node.step (s : Node) (b : Bool) : Node :=
  if b then s.child1 else s.child0

lemma Node.step_valid {s : Node} (hv : s.Valid) (b : Bool) : (s.step b).Valid := by
  cases b
  · exact s.child0_valid hv
  · exact s.child1_valid hv

lemma sieve_of_split {B : ℕ} {s : Node}
    (h0 : ∀ q, (s.step false).r + (s.step false).two_d * q < B →
      HasSmallerJoin ((s.step false).r + (s.step false).two_d * q))
    (h1 : ∀ q, (s.step true).r + (s.step true).two_d * q < B →
      HasSmallerJoin ((s.step true).r + (s.step true).two_d * q)) :
    ∀ q, s.r + s.two_d * q < B → HasSmallerJoin (s.r + s.two_d * q) := by
  intro q hqB
  rcases Nat.even_or_odd' q with ⟨q', rfl | rfl⟩
  · have heq : s.r + s.two_d * (2 * q') = (s.step false).r + (s.step false).two_d * q' := by
      unfold Node.step Node.child0
      cases Nat.beq (Nat.land s.tr 1) 0 <;>
        simp only [Bool.false_eq_true, ite_false, ite_true,
          nat_shl_eq, Nat.shiftLeft_eq, pow_one] <;> ring
    rw [heq] at hqB ⊢
    exact h0 q' hqB
  · have heq : s.r + s.two_d * (2 * q' + 1) = (s.step true).r + (s.step true).two_d * q' := by
      unfold Node.step Node.child1
      dsimp only
      cases Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0 <;>
        simp only [Bool.false_eq_true, ite_false, ite_true,
          nat_shl_eq, nat_add_eq, Nat.shiftLeft_eq, pow_one] <;> ring
    rw [heq] at hqB ⊢
    exact h1 q' hqB

def SubtreeCovered (B : ℕ) (s : Node) : Prop :=
  ∀ q : ℕ, s.r + s.two_d * q < B → HasSmallerJoin (s.r + s.two_d * q)

lemma covered_of_sieve {fuel B singleFuel : ℕ} {s : Node} (hv : s.Valid)
    (h : sieve fuel B singleFuel s = true) : SubtreeCovered B s :=
  sieve_sound fuel B singleFuel s hv h

lemma covered_of_split {B : ℕ} {s : Node}
    (h0 : SubtreeCovered B (s.step false)) (h1 : SubtreeCovered B (s.step true)) :
    SubtreeCovered B s :=
  sieve_of_split h0 h1

def subNode4 (b0 b1 b2 b3 : Bool) : Node :=
  (((rootNode.step b0).step b1).step b2).step b3

lemma subNode4_valid (b0 b1 b2 b3 : Bool) : (subNode4 b0 b1 b2 b3).Valid :=
  Node.step_valid (Node.step_valid (Node.step_valid (Node.step_valid rootNode_valid b0) b1) b2) b3

def subNode5 (b0 b1 b2 b3 b4 : Bool) : Node :=
  (subNode4 b0 b1 b2 b3).step b4

lemma subNode5_valid (b0 b1 b2 b3 b4 : Bool) : (subNode5 b0 b1 b2 b3 b4).Valid :=
  Node.step_valid (subNode4_valid b0 b1 b2 b3) b4

def subNode6 (b0 b1 b2 b3 b4 b5 : Bool) : Node :=
  (subNode5 b0 b1 b2 b3 b4).step b5

lemma subNode6_valid (b0 b1 b2 b3 b4 b5 : Bool) : (subNode6 b0 b1 b2 b3 b4 b5).Valid :=
  Node.step_valid (subNode5_valid b0 b1 b2 b3 b4) b5

/-- Master assembly from 16 depth-6 subtrees to `VerifiedBelow B`. -/
theorem verifiedBelow_of_16_subtrees {B : ℕ}
    (h0000 : SubtreeCovered B (subNode4 false false false false))
    (h0001 : SubtreeCovered B (subNode4 false false false true))
    (h0010 : SubtreeCovered B (subNode4 false false true false))
    (h0011 : SubtreeCovered B (subNode4 false false true true))
    (h0100 : SubtreeCovered B (subNode4 false true false false))
    (h0101 : SubtreeCovered B (subNode4 false true false true))
    (h0110 : SubtreeCovered B (subNode4 false true true false))
    (h0111 : SubtreeCovered B (subNode4 false true true true))
    (h1000 : SubtreeCovered B (subNode4 true false false false))
    (h1001 : SubtreeCovered B (subNode4 true false false true))
    (h1010 : SubtreeCovered B (subNode4 true false true false))
    (h1011 : SubtreeCovered B (subNode4 true false true true))
    (h1100 : SubtreeCovered B (subNode4 true true false false))
    (h1101 : SubtreeCovered B (subNode4 true true false true))
    (h1110 : SubtreeCovered B (subNode4 true true true false))
    (h1111 : SubtreeCovered B (subNode4 true true true true)) :
    VerifiedBelow B := by
  have s4 : ∀ b0 b1 b2 b3, SubtreeCovered B (subNode4 b0 b1 b2 b3) := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · exact h0000
    · exact h0001
    · exact h0010
    · exact h0011
    · exact h0100
    · exact h0101
    · exact h0110
    · exact h0111
    · exact h1000
    · exact h1001
    · exact h1010
    · exact h1011
    · exact h1100
    · exact h1101
    · exact h1110
    · exact h1111
  have s3 : ∀ b0 b1 b2, SubtreeCovered B (((rootNode.step b0).step b1).step b2) :=
    fun b0 b1 b2 => covered_of_split (s4 b0 b1 b2 false) (s4 b0 b1 b2 true)
  have s2 : ∀ b0 b1, SubtreeCovered B ((rootNode.step b0).step b1) :=
    fun b0 b1 => covered_of_split (s3 b0 b1 false) (s3 b0 b1 true)
  have s1 : ∀ b0, SubtreeCovered B (rootNode.step b0) :=
    fun b0 => covered_of_split (s2 b0 false) (s2 b0 true)
  have s0 : SubtreeCovered B rootNode :=
    covered_of_split (s1 false) (s1 true)
  refine verifiedBelow_of_joins fun n hn1 hnB => ?_
  by_cases heven : n % 2 = 0
  · refine join_of_lt (k := 1) (by omega) ?_
    rw [Function.iterate_one, T₁_even heven]
    omega
  · by_cases hmod4 : n % 4 = 1
    · refine join_of_lt (k := 2) (by omega) ?_
      change T₁ (T₁ n) < n
      have h1 : T₁ n = 6 * (n / 4) + 2 := by
        rw [T₁_odd (by omega)]; omega
      rw [h1, T₁_even (by omega)]
      omega
    · have h3 : n = 3 + 4 * (n / 4) := by omega
      rw [h3] at hnB ⊢
      exact s0 (n / 4) hnB

theorem verifiedBelow_mono {B₁ B₂ : ℕ} (h : VerifiedBelow B₂) (hle : B₁ ≤ B₂) :
    VerifiedBelow B₁ :=
  fun n hn0 hnB => h n hn0 (Nat.lt_of_lt_of_le hnB hle)

/-! ## Unconditional In-Kernel Certificate for `B = 10,000,000`
(Implies `VerifiedBelow 4,638,827` for `NoMCyclesUpTo 17` and `VerifiedBelow 769,460` for `NoMCyclesUpTo 14`.) -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private abbrev B10M : ℕ := 10000000
private abbrev F10M : ℕ := 22
private abbrev SF10M : ℕ := 22

-- Immediate-prune depth-6 subtrees (0 ms each)
private theorem c_0000 : sieve F10M B10M SF10M (subNode4 false false false false) = true := by decide +kernel
private theorem c_0001 : sieve F10M B10M SF10M (subNode4 false false false true) = true := by decide +kernel
private theorem c_0010 : sieve F10M B10M SF10M (subNode4 false false true false) = true := by decide +kernel
private theorem c_0011 : sieve F10M B10M SF10M (subNode4 false false true true) = true := by decide +kernel
private theorem c_0100 : sieve F10M B10M SF10M (subNode4 false true false false) = true := by decide +kernel
private theorem c_0101 : sieve F10M B10M SF10M (subNode4 false true false true) = true := by decide +kernel
private theorem c_1010 : sieve F10M B10M SF10M (subNode4 true false true false) = true := by decide +kernel
private theorem c_1011 : sieve F10M B10M SF10M (subNode4 true false true true) = true := by decide +kernel
private theorem c_1100 : sieve F10M B10M SF10M (subNode4 true true false false) = true := by decide +kernel

-- Light depth-6 subtrees (~8.4k nodes each)
private theorem c_0111 : sieve F10M B10M SF10M (subNode4 false true true true) = true := by decide +kernel
private theorem c_1000 : sieve F10M B10M SF10M (subNode4 true false false false) = true := by decide +kernel

-- Medium depth-7 subtrees (~17k nodes each)
private theorem c_0110_0 : sieve F10M B10M SF10M (subNode5 false true true false false) = true := by decide +kernel
private theorem c_0110_1 : sieve F10M B10M SF10M (subNode5 false true true false true) = true := by decide +kernel
private theorem c_1001_0 : sieve F10M B10M SF10M (subNode5 true false false true false) = true := by decide +kernel
private theorem c_1001_1 : sieve F10M B10M SF10M (subNode5 true false false true true) = true := by decide +kernel
private theorem c_1101_0 : sieve F10M B10M SF10M (subNode5 true true false true false) = true := by decide +kernel
private theorem c_1101_1 : sieve F10M B10M SF10M (subNode5 true true false true true) = true := by decide +kernel
private theorem c_1110_0 : sieve F10M B10M SF10M (subNode5 true true true false false) = true := by decide +kernel
private theorem c_1110_1 : sieve F10M B10M SF10M (subNode5 true true true false true) = true := by decide +kernel

-- Depth-8 subtrees of `1111` (~19k nodes each)
private theorem c_1111_00 : sieve F10M B10M SF10M (subNode6 true true true true false false) = true := by decide +kernel
private theorem c_1111_01 : sieve F10M B10M SF10M (subNode6 true true true true false true) = true := by decide +kernel
private theorem c_1111_10 : sieve F10M B10M SF10M (subNode6 true true true true true false) = true := by decide +kernel
private theorem c_1111_11 : sieve F10M B10M SF10M (subNode6 true true true true true true) = true := by decide +kernel

/-- Unconditional verification of the Collatz conjecture below `10,000,000`. -/
theorem verifiedBelow_10000000 : VerifiedBelow 10000000 :=
  verifiedBelow_of_16_subtrees
    (covered_of_sieve (subNode4_valid _ _ _ _) c_0000)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_0001)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_0010)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_0011)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_0100)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_0101)
    (covered_of_split
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_0110_0)
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_0110_1))
    (covered_of_sieve (subNode4_valid _ _ _ _) c_0111)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_1000)
    (covered_of_split
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_1001_0)
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_1001_1))
    (covered_of_sieve (subNode4_valid _ _ _ _) c_1010)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_1011)
    (covered_of_sieve (subNode4_valid _ _ _ _) c_1100)
    (covered_of_split
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_1101_0)
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_1101_1))
    (covered_of_split
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_1110_0)
      (covered_of_sieve (subNode5_valid _ _ _ _ _) c_1110_1))
    (covered_of_split
      (covered_of_split
        (covered_of_sieve (subNode6_valid _ _ _ _ _ _) c_1111_00)
        (covered_of_sieve (subNode6_valid _ _ _ _ _ _) c_1111_01))
      (covered_of_split
        (covered_of_sieve (subNode6_valid _ _ _ _ _ _) c_1111_10)
        (covered_of_sieve (subNode6_valid _ _ _ _ _ _) c_1111_11)))

/-- Unconditional verification of the Collatz conjecture below `4,638,827` (for `NoMCyclesUpTo 17`). -/
theorem verifiedBelow_4638827 : VerifiedBelow 4638827 :=
  verifiedBelow_mono verifiedBelow_10000000 (by decide)

/-- Unconditional verification of the Collatz conjecture below `769,460` (for `NoMCyclesUpTo 14`). -/
theorem verifiedBelow_769460 : VerifiedBelow 769460 :=
  verifiedBelow_mono verifiedBelow_10000000 (by decide)

end Collatz.ResidueSieve
