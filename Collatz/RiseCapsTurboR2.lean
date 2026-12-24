import Collatz.RiseCapsFastR2
import Collatz.RiseCapsTurboKernel

/-!
# Soundness of the 30-Bit Flat-SWAR High-Bit 2-Rise Range Checker (`Collatz.RiseCapsTurboR2`)

Establishes `checkR2Turbo30Range_sound` and `CertTurboRange2.sound`, linking the zero-Mathlib
evaluator `Collatz.RiseCapsTurboKernel.checkR2Turbo30Range` to `Collatz.RiseCaps.ValidRange2`.
-/

namespace Collatz.RiseCapsTurboR2

open Collatz Collatz.Cycles Collatz.RiseCaps Collatz.RiseCapsKernel
open Collatz.RiseCapsFastR2 Collatz.RiseCapsTurboKernel

export Collatz.RiseCapsTurboKernel (checkR2Turbo30Range CertTurboRange2)

private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private lemma ite_cond_false {α : Sort*} [Decidable (false = true)] (a b : α) :
    (if false = true then a else b) = b := if_neg Bool.noConfusion

private lemma ite_cond_true {α : Sort*} [Decidable (true = true)] (a b : α) :
    (if true = true then a else b) = a := if_pos rfl

@[simp] private lemma bindB_eq (x : ℕ) (f : ℕ → Bool) : bindB x f = f x := by
  unfold bindB; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

private lemma bindB_true_iff {x : ℕ} {f : ℕ → Bool} :
    bindB x f = true ↔ ∃ y, y = x ∧ f y = true :=
  ⟨fun h => ⟨x, rfl, by rwa [bindB_eq] at h⟩, fun ⟨_, hy, hf⟩ => by rw [bindB_eq, ← hy]; exact hf⟩

private lemma land_mask_eq_mod (x w : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1) = x % 2 ^ w := by
  change x &&& (1 <<< w - 1) = x % 2 ^ w
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 :=
  land_mask_eq_mod x 1

private lemma land_m64_eq_mod (x : ℕ) : Nat.land x 18446744073709551615 = x % 2 ^ 64 := by
  have : (18446744073709551615 : ℕ) = Nat.sub (Nat.shiftLeft 1 64) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_m36_eq_mod (x : ℕ) : Nat.land x 68719476735 = x % 2 ^ 36 := by
  have : (68719476735 : ℕ) = Nat.sub (Nat.shiftLeft 1 36) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_m32_eq_mod (x : ℕ) : Nat.land x 4294967295 = x % 2 ^ 32 := by
  have : (4294967295 : ℕ) = Nat.sub (Nat.shiftLeft 1 32) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_m14_eq_mod (x : ℕ) : Nat.land x 16383 = x % 2 ^ 14 := by
  have : (16383 : ℕ) = Nat.sub (Nat.shiftLeft 1 14) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_63_eq_mod (x : ℕ) : Nat.land x 63 = x % 64 := by
  have : (63 : ℕ) = Nat.sub (Nat.shiftLeft 1 6) 1 := by decide
  rw [this, land_mask_eq_mod]; rfl

private lemma land_15_eq_mod (x : ℕ) : Nat.land x 15 = x % 16 := by
  have : (15 : ℕ) = Nat.sub (Nat.shiftLeft 1 4) 1 := by decide
  rw [this, land_mask_eq_mod]; rfl

private lemma testBit_eq_shr_land_one (z b : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight z b) 1) 1 = Nat.testBit z b := by
  rw [land_one_eq_mod_two, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ b) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private lemma scanTurboHitsAux_sound (ctzFuel : ℕ) :
    ∀ (fuel z : ℕ) (checkBit : ℕ → Bool) (idx : ℕ),
      scanTurboHitsAux ctzFuel fuel z checkBit = true →
      Nat.testBit z idx = true →
      checkBit idx = true
  | 0, z, _, idx, h, htb => by
    have hz : z = 0 := Nat.eq_of_beq_eq_true h
    subst hz; simp at htb
  | fuel + 1, z, checkBit, idx, h, htb => by
    dsimp only [scanTurboHitsAux] at h
    cases hbeq : Nat.beq z 0
    · rw [hbeq, ite_cond_false] at h
      simp only [bindB_eq, Bool.and_eq_true] at h
      rcases h with ⟨⟨_, hcb⟩, hrec⟩
      set b := turboCtz ctzFuel z
      by_cases heq : idx = b
      · rw [heq]; exact hcb
      · apply scanTurboHitsAux_sound ctzFuel fuel (Nat.xor z (Nat.shiftLeft 1 b)) checkBit idx hrec
        change Nat.testBit (z ^^^ (1 <<< b)) idx = true
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_two_pow]
        have hne : decide (b = idx) = false := decide_eq_false (Ne.symm heq)
        rw [htb, hne]; rfl
    · have hz : z = 0 := Nat.eq_of_beq_eq_true hbeq
      subst hz; simp at htb

private lemma scanTurboHits_sound (ctzFuel fuel z : ℕ) (checkBit : ℕ → Bool) (idx : ℕ)
    (h : scanTurboHits ctzFuel fuel z checkBit = true) (htb : Nat.testBit z idx = true) :
    checkBit idx = true := by
  unfold scanTurboHits at h
  cases hbeq : Nat.beq z 0
  · rw [hbeq, ite_cond_false] at h
    exact scanTurboHitsAux_sound ctzFuel fuel z checkBit idx h htb
  · have hz : z = 0 := Nat.eq_of_beq_eq_true hbeq
    subst hz; simp at htb

private lemma testBit_choice_gen {c nc P p q sh k : ℕ} (hqk : q + sh + k < P)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hp : Nat.testBit c (q + sh + k) = Nat.testBit p k) :
    Nat.testBit (if Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1 then c else nc)
      (q + sh + k) = true := by
  have hnc_tb : Nat.testBit nc (q + sh + k) = !Nat.testBit c (q + sh + k) := by
    rw [hnc, nat_xor_eq, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hqk, Bool.xor_true]
  rw [← testBit_eq_shr_land_one p k] at hp
  cases hb : Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1
  · rw [ite_cond_false, hnc_tb, hp, hb]; rfl
  · rw [ite_cond_true, hp, hb]

private lemma sa_step_gen {s c nc P p q sh W k : ℕ} (hqP : q + sh + W ≤ P) (hk : k + 1 < W)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hs : Nat.testBit s (q + sh + (k + 1)) = true)
    (hp : Nat.testBit c (q + sh + k) = Nat.testBit p k) :
    Nat.testBit (Nat.land (Nat.shiftRight s 1)
      (if Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1 then c else nc)) (q + sh + k) = true := by
  change Nat.testBit ((s >>> 1) &&& _) (q + sh + k) = true
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show 1 + (q + sh + k) = q + sh + (k + 1) by omega,
    hs, testBit_choice_gen (by omega) hnc hp]
  rfl

private lemma shiftAnd10Tiny_spec {c nc P p q : ℕ} (hqP : q + 14 ≤ P)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hm : ∀ k < 10, Nat.testBit c (q + 4 + k) = Nat.testBit p k) :
    Nat.testBit (shiftAnd10Tiny c nc p) q = true := by
  unfold shiftAnd10Tiny
  dsimp only
  have hqP' : q + 4 + 10 ≤ P := by omega
  rw [nat_shr_eq, Nat.testBit_shiftRight, Nat.add_comm 4 q,
    show Nat.land p 1 = Nat.land (Nat.shiftRight p 0) 1 from rfl,
    show q + 4 = q + 4 + 0 from (Nat.add_zero _).symm]
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 0 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 1 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 2 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 3 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 4 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 5 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 6 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 7 (by decide))
  refine sa_step_gen hqP' (W := 10) (by decide) hnc ?_ (hm 8 (by decide))
  exact testBit_choice_gen (by omega) hnc (hm 9 (by decide))

private lemma shiftAnd30Flat_spec {c nc P p q : ℕ} (hqP : q + 36 ≤ P)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hm : ∀ k < 30, Nat.testBit c (q + 6 + k) = Nat.testBit p k) :
    Nat.testBit (shiftAnd30Flat c nc p) q = true := by
  unfold shiftAnd30Flat
  dsimp only
  have hqP' : q + 6 + 30 ≤ P := by omega
  rw [nat_shr_eq, Nat.testBit_shiftRight, Nat.add_comm 6 q,
    show Nat.land p 1 = Nat.land (Nat.shiftRight p 0) 1 from rfl,
    show q + 6 = q + 6 + 0 from (Nat.add_zero _).symm]
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 0 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 1 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 2 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 3 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 4 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 5 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 6 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 7 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 8 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 9 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 10 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 11 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 12 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 13 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 14 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 15 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 16 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 17 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 18 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 19 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 20 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 21 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 22 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 23 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 24 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 25 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 26 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 27 (by decide))
  refine sa_step_gen hqP' (W := 30) (by decide) hnc ?_ (hm 28 (by decide))
  exact testBit_choice_gen (by omega) hnc (hm 29 (by decide))

private lemma borrow_le_one_gen {X Y K W : ℕ} (hK1 : 1 ≤ K) (hKW : K ≤ W)
    (hbor : ((X % 2 ^ W + 2 ^ W - Y % 2 ^ W) % 2 ^ W) ≤ 1) :
    let hK := X % 2 ^ K
    let hmK := (hK + (2 ^ K - 1)) % 2 ^ K
    Y % 2 ^ K = hK ∨ Y % 2 ^ K = hmK := by
  dsimp only
  set xw := X % 2 ^ W
  set yw := Y % 2 ^ W
  have h2K : 2 ≤ 2 ^ K := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hK1
  have hxw : xw < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hyw : yw < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hdvd : 2 ^ K ∣ 2 ^ W := Nat.pow_dvd_pow 2 hKW
  have hxK : xw % 2 ^ K = X % 2 ^ K := Nat.mod_mod_of_dvd X hdvd
  have hyK : yw % 2 ^ K = Y % 2 ^ K := Nat.mod_mod_of_dvd Y hdvd
  have hcases : xw = yw ∨ (yw + 1) % 2 ^ W = xw := by
    by_cases hyx : yw ≤ xw
    · rw [show xw + 2 ^ W - yw = (xw - yw) + 2 ^ W * 1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hbor
      rcases (by omega : xw = yw ∨ xw = yw + 1) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by rw [← h1, Nat.mod_eq_of_lt hxw])
    · rw [Nat.mod_eq_of_lt (by omega)] at hbor
      have : xw = 0 ∧ yw + 1 = 2 ^ W := by omega
      exact Or.inr (by rw [this.1, this.2, Nat.mod_self])
  rcases hcases with heq | h1
  · exact Or.inl (by rw [← hxK, ← hyK, heq])
  · refine Or.inr ?_
    have hmodK : (yw + 1) % 2 ^ K = X % 2 ^ K := by
      rw [← hxK, ← h1, Nat.mod_mod_of_dvd _ hdvd]
    rw [← hmodK, Nat.mod_add_mod, show yw + 1 + (2 ^ K - 1) = yw + 2 ^ K * 1 by omega,
      Nat.add_mul_mod_self_left, hyK]

private lemma testBit_match_of_mod_gen {C q sh W val : ℕ}
    (hm : (C / 2 ^ q) % 2 ^ (sh + W) = val) :
    ∀ k < W, Nat.testBit C (q + sh + k) = Nat.testBit (Nat.shiftRight val sh) k := by
  intro k hk
  rw [nat_shr_eq, Nat.testBit_shiftRight, ← hm, Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : sh + k < sh + W), Bool.true_and, Nat.testBit_div_two_pow]
  congr 1; omega

private lemma pred_shr_eq_of_low_ne_zero {x sh K : ℕ}
    (hx : x < 2 ^ K) (hlow : x % 2 ^ sh ≠ 0) :
    Nat.shiftRight ((x + (2 ^ K - 1)) % 2 ^ K) sh = Nat.shiftRight x sh := by
  have hpos_x : 1 ≤ x := Nat.pos_of_ne_zero fun h0 => hlow (by simp [h0])
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  have hm_eq : (x + (2 ^ K - 1)) % 2 ^ K = x - 1 := by
    rw [show x + (2 ^ K - 1) = (x - 1) + 2 ^ K * 1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hm_eq, nat_shr_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hsplit := (Nat.div_add_mod x (2 ^ sh)).symm
  have hrem_pos : 1 ≤ x % 2 ^ sh := Nat.pos_of_ne_zero hlow
  have hrem_lt : x % 2 ^ sh - 1 < 2 ^ sh := by
    have := Nat.mod_lt x (show 0 < 2 ^ sh by positivity); omega
  have hx1 : x - 1 = (x % 2 ^ sh - 1) + 2 ^ sh * (x / 2 ^ sh) := by omega
  rw [hx1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt),
    zero_add]

private lemma checkSmallL_R2_mem' {ctzFuel B t a A c lim0 c_win h : ℕ}
    (hlim0_63 : lim0 ≤ 63) (hlim0_A : lim0 ≤ A)
    (hc_win : c_win = (c / 2 ^ (A - lim0)) % 2 ^ 128) :
    ∀ (lim l : ℕ), 1 ≤ l → l ≤ lim → lim ≤ lim0 →
    checkSmallL_R2 ctzFuel B t a A c lim0 c_win h lim = true →
    let w := min 64 (t + l)
    ((h % 2 ^ w + 2 ^ w - ((c / 2 ^ (A - l)) % 2 ^ w)) % 2 ^ w) ≤ 1 →
    testCandR2 ctzFuel B a A c l = true
  | 0, _, hl1, hle, _, _, _ => by omega
  | lim + 1, l, hl1, hle, hlim_le, hchk, hbor => by
    unfold checkSmallL_R2 at hchk
    obtain ⟨hok, hrec⟩ := Bool.and_eq_true_iff.mp hchk
    rcases (by omega : l ≤ lim ∨ l = lim + 1) with hle' | rfl
    · exact checkSmallL_R2_mem' hlim0_63 hlim0_A hc_win lim l hl1 hle' (by omega) hrec hbor
    · set w := if Nat.ble 64 (Nat.add t (Nat.add lim 1)) then 64 else Nat.add t (Nat.add lim 1)
      have hw_eq : w = min 64 (t + (lim + 1)) := by
        change (if Nat.ble 64 (t + (lim + 1)) then 64 else t + (lim + 1)) = min 64 (t + (lim + 1))
        cases hble : Nat.ble 64 (t + (lim + 1))
        · rw [ite_cond_false]
          have : ¬ 64 ≤ t + (lim + 1) := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
          omega
        · rw [ite_cond_true]; have := Nat.le_of_ble_eq_true hble; omega
      have hw_le64 : w ≤ 64 := by rw [hw_eq]; exact Nat.min_le_left 64 _
      have hc_win_mod : (c_win / 2 ^ (lim0 - (lim + 1))) % 2 ^ w =
          (c / 2 ^ (A - (lim + 1))) % 2 ^ w := by
        obtain ⟨d, hd_def⟩ : ∃ d, d = lim0 - (lim + 1) := ⟨_, rfl⟩
        have hdvd128 : 2 ^ d * 2 ^ w ∣ 2 ^ 128 := by
          rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
        rw [hc_win, ← hd_def, div_mod_eq_mod_mul_div _ _ _ (by positivity) (by positivity),
          Nat.mod_mod_of_dvd _ hdvd128,
          ← div_mod_eq_mod_mul_div _ _ _ (by positivity) (by positivity),
          Nat.div_div_eq_div_mul, ← pow_add, show A - lim0 + d = A - (lim + 1) by omega]
      have hcond : Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w))
          (Nat.land (Nat.shiftRight c_win (Nat.sub lim0 (Nat.add lim 1)))
            (Nat.sub (Nat.shiftLeft 1 w) 1))) (Nat.sub (Nat.shiftLeft 1 w) 1)) 1 = true := by
        rw [land_mask_eq_mod, land_mask_eq_mod]
        simp only [nat_shr_eq, nat_sub_eq, nat_add_eq, nat_shl_eq, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq, one_mul, hc_win_mod]
        rw [← hw_eq] at hbor
        set g := (c / 2 ^ (A - (lim + 1))) % 2 ^ w
        have hg_lt : g < 2 ^ w := Nat.mod_lt _ (by positivity)
        have hmod_eq : (h + 2 ^ w - g) % 2 ^ w = (h % 2 ^ w + 2 ^ w - g) % 2 ^ w := by
          conv_lhs => rw [← Nat.div_add_mod h (2 ^ w)]
          rw [show 2 ^ w * (h / 2 ^ w) + h % 2 ^ w + 2 ^ w - g =
            (h % 2 ^ w + 2 ^ w - g) + 2 ^ w * (h / 2 ^ w) by omega, Nat.add_mul_mod_self_left]
        rw [hmod_eq]; exact Nat.ble_eq_true_of_le hbor
      rw [hcond, ite_cond_true] at hok; exact hok

private lemma checkMidL_R2_mem' {ctzFuel B t a A c c_lo h : ℕ} :
    ∀ (lim j : ℕ), 1 ≤ j → j ≤ lim →
    checkMidL_R2 ctzFuel B t a A c c_lo h lim = true →
    let w := min 64 (t + (A + j))
    ((h % 2 ^ w + 2 ^ w - ((c_lo * 2 ^ j) % 2 ^ w)) % 2 ^ w) ≤ 1 →
    testCandR2 ctzFuel B a A c 0 = true
  | 0, _, hj1, hle, _, _ => by omega
  | lim + 1, j, hj1, hle, hchk, hbor => by
    unfold checkMidL_R2 at hchk; dsimp only at hchk
    set w := if Nat.ble 64 (Nat.add t (Nat.add A (Nat.add lim 1))) then 64
             else Nat.add t (Nat.add A (Nat.add lim 1))
    by_cases hhit : Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w))
        (Nat.land (Nat.shiftLeft c_lo (Nat.add lim 1)) (Nat.sub (Nat.shiftLeft 1 w) 1)))
        (Nat.sub (Nat.shiftLeft 1 w) 1)) 1 = true
    · rw [hhit, ite_cond_true] at hchk; exact hchk
    · rw [Bool.eq_false_iff.mpr hhit, ite_cond_false] at hchk
      rcases (by omega : j ≤ lim ∨ j = lim + 1) with hle' | rfl
      · exact checkMidL_R2_mem' lim j hj1 hle' hchk hbor
      · exfalso; apply hhit
        have hw_eq : w = min 64 (t + (A + (lim + 1))) := by
          change (if Nat.ble 64 (t + (A + (lim + 1))) then 64 else t + (A + (lim + 1))) =
            min 64 (t + (A + (lim + 1)))
          cases hble : Nat.ble 64 (t + (A + (lim + 1)))
          · rw [ite_cond_false]
            have : ¬ 64 ≤ t + (A + (lim + 1)) := fun hh => by
              rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
            omega
          · rw [ite_cond_true]; have := Nat.le_of_ble_eq_true hble; omega
        rw [land_mask_eq_mod, land_mask_eq_mod]
        simp only [nat_sub_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
        rw [← hw_eq] at hbor
        set g := (c_lo * 2 ^ (lim + 1)) % 2 ^ w
        have hg_lt : g < 2 ^ w := Nat.mod_lt _ (by positivity)
        have hmod_eq : (h + 2 ^ w - g) % 2 ^ w = (h % 2 ^ w + 2 ^ w - g) % 2 ^ w := by
          conv_lhs => rw [← Nat.div_add_mod h (2 ^ w)]
          rw [show 2 ^ w * (h / 2 ^ w) + h % 2 ^ w + 2 ^ w - g =
            (h % 2 ^ w + 2 ^ w - g) + 2 ^ w * (h / 2 ^ w) by omega, Nat.add_mul_mod_self_left]
        rw [hmod_eq]; exact Nat.ble_eq_true_of_le hbor

private lemma testCandR2_sound' {ctzFuel B a A c l m₁ n : ℕ}
    (hn_eq : n + 1 = 2 ^ a * m₁)
    (hu_eq : if A = 0 then m₁ = 1
             else if l = 0 then m₁ = c % 2 ^ A
             else m₁ = (c % 2 ^ A + 2 ^ A - (2 ^ l * c) % 2 ^ A) % 2 ^ A)
    (htest : testCandR2 ctzFuel B a A c l = true) :
    riseSum 2 n ≤ B := by
  unfold testCandR2 at htest
  by_cases hA0 : A = 0
  · subst hA0; simp only [↓reduceIte] at hu_eq; subst hu_eq
    simp only [Nat.beq_refl, ↓reduceIte] at htest
    have hn : n = Nat.sub (Nat.shiftLeft 1 a) 1 := by
      simp only [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]; omega
    rw [← hn] at htest; exact fastReplay_sound ctzFuel 2 B n htest
  · have hA_beq : Nat.beq A 0 = false := Bool.eq_false_iff.mpr fun h => hA0 (Nat.eq_of_beq_eq_true h)
    rw [hA_beq, ite_cond_false] at htest
    simp only [bindB_eq, if_neg hA0] at htest hu_eq
    by_cases hl0 : l = 0
    · subst hl0; simp only [↓reduceIte] at hu_eq
      simp only [Nat.beq_refl, ↓reduceIte, land_mask_eq_mod] at htest
      have hn : n = Nat.sub (Nat.shiftLeft (c % 2 ^ A) a) 1 := by
        simp only [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, ← hu_eq, mul_comm m₁]; omega
      rw [← hn] at htest; exact fastReplay_sound ctzFuel 2 B n htest
    · have hl_beq : Nat.beq l 0 = false := Bool.eq_false_iff.mpr fun h => hl0 (Nat.eq_of_beq_eq_true h)
      rw [hl_beq, ite_cond_false] at htest; simp only [if_neg hl0] at hu_eq
      rw [land_mask_eq_mod, land_mask_eq_mod, land_mask_eq_mod] at htest
      simp only [show Nat.shiftLeft c l = 2 ^ l * c by rw [nat_shl_eq, Nat.shiftLeft_eq, mul_comm],
        show Nat.shiftLeft 1 A = 2 ^ A by rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul],
        nat_add_eq, nat_sub_eq, ← hu_eq] at htest
      have hn : n = m₁ <<< a - 1 := by simp only [Nat.shiftLeft_eq, mul_comm m₁]; omega
      rw [nat_shl_eq, ← hn] at htest; exact fastReplay_sound ctzFuel 2 B n htest

private lemma checkR2_extract_cong_P {N B t P a A c n : ℕ}
    (hNB : N ≤ B) (ht : t = B + 1 - N) (hAP : A + 64 ≤ P)
    (ha1 : 1 ≤ a) (ha_ltN : a < N) (hA : A = N - a)
    (hinv : (3 ^ a * c) % 2 ^ P = 1)
    (hn_lt : n < 2 ^ N) (ha_eq : (riseStep n).1 = a) (hgeB1 : B + 1 ≤ riseSum 2 n) :
    ∃ m₁ l, 1 ≤ l ∧ m₁ % 2 = 1 ∧ m₁ < 2 ^ A ∧ n + 1 = 2 ^ a * m₁ ∧
      (m₁ + 2 ^ l * c) % 2 ^ (A + min 64 (t + l)) = c % 2 ^ (A + min 64 (t + l)) := by
  dsimp only [riseSum] at hgeB1; rw [ha_eq] at hgeB1
  have hctz_a : ctz (n + 1) = a := ha_eq
  set m₁ := (n + 1) / 2 ^ a
  have hm_odd : m₁ % 2 = 1 := by dsimp only [m₁]; rw [← hctz_a]; exact div_two_pow_ctz_odd (by omega)
  have hm_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_odd
  have hn_eq : n + 1 = 2 ^ a * m₁ := by
    dsimp only [m₁]; rw [← hctz_a]; exact (Nat.mul_div_cancel' (two_pow_ctz_dvd (n + 1))).symm
  have hm_lt : m₁ < 2 ^ A := by
    have hN_split : 2 ^ N = 2 ^ a * 2 ^ A := by rw [← pow_add]; congr 1; omega
    by_contra hm_ge
    have hge_N : 2 ^ N ≤ n + 1 := by
      rw [hn_eq, hN_split]; exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt hm_ge)
    have heq_N : n + 1 = 2 ^ N := by omega
    have hctz_N : ctz (2 ^ N) = N := (ctz_unique (q := 1) (by decide) (by simp)).1
    rw [heq_N, hctz_N] at hctz_a; omega
  have h3m_odd : (3 ^ a * m₁) % 2 = 1 := by rw [Nat.mul_mod, three_pow_odd a, hm_odd]
  have h3m_ge : 3 ≤ 3 ^ a * m₁ := by
    have : 3 ^ 1 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha1; nlinarith
  set peak := 3 ^ a * m₁ - 1
  set l := ctz peak
  have hl1 : 1 ≤ l := le_ctz_of_two_pow_dvd (by omega) ⟨peak / 2, by omega⟩
  have hn1_eq : 2 ^ l * (riseStep n).2 = peak := by
    have : (riseStep n).2 = peak / 2 ^ l := by dsimp only [riseStep, peak, l, m₁]; rw [hctz_a]
    rw [this]; exact Nat.mul_div_cancel' (two_pow_ctz_dvd peak)
  have hb_ge : A + t ≤ (riseStep (riseStep n).2).1 := by
    change a + ((riseStep (riseStep n).2).1 + 0) ≥ B + 1 at hgeB1; omega
  have hdvd_b : 2 ^ (A + t) ∣ ((riseStep n).2 + 1) :=
    dvd_trans (Nat.pow_dvd_pow 2 hb_ge) (two_pow_ctz_dvd ((riseStep n).2 + 1))
  have hdvd_full : 2 ^ (A + t + l) ∣ (3 ^ a * m₁ + 2 ^ l - 1) := by
    obtain ⟨q₂, hq₂⟩ := hdvd_b
    refine ⟨q₂, ?_⟩
    have h1 : 3 ^ a * m₁ + 2 ^ l - 1 = peak + 2 ^ l :=
      Nat.sub_add_comm (le_trans (by decide : 1 ≤ 3) h3m_ge)
    have h2 : peak + 2 ^ l = 2 ^ l * ((riseStep n).2 + 1) := by rw [← hn1_eq]; ring
    rw [h1, h2, hq₂, pow_add]; ring
  set W := min 64 (t + l)
  have hAW_le_atl : A + W ≤ A + t + l := by
    have : W ≤ t + l := Nat.min_le_right 64 _; omega
  have hAW_le_P : A + W ≤ P := by
    have : W ≤ 64 := Nat.min_le_left 64 _; omega
  have hcong_raw : (3 ^ a * m₁ + 2 ^ l) % 2 ^ (A + W) = 1 % 2 ^ (A + W) := by
    obtain ⟨q₃, hq₃⟩ := dvd_trans (Nat.pow_dvd_pow 2 hAW_le_atl) hdvd_full
    have hsum : 3 ^ a * m₁ + 2 ^ l = 1 + 2 ^ (A + W) * q₃ :=
      (Nat.sub_eq_iff_eq_add (le_trans (by decide) (Nat.le_add_right_of_le h3m_ge))).mp hq₃
        |>.trans (Nat.add_comm _ 1)
    rw [hsum, Nat.add_mul_mod_self_left]
  exact ⟨m₁, l, hl1, hm_odd, hm_lt, hn_eq,
    mul_inv_mod_cancel (Nat.pow_dvd_pow 2 hAW_le_P) hinv hcong_raw⟩

private lemma mod64_borrow_check {h64 c_lo j W : ℕ} (h6W : 6 ≤ W)
    (hbor : ((h64 % 2 ^ W + 2 ^ W - ((c_lo * 2 ^ j) % 2 ^ W)) % 2 ^ W) ≤ 1) :
    Nat.ble (Nat.land (Nat.sub (Nat.add h64 64)
      (Nat.land (Nat.shiftLeft c_lo j) 63)) 63) 1 = true := by
  have hcases := borrow_le_one_gen (K := 6) (by decide) h6W hbor
  dsimp only at hcases
  have h64_pow : (2 ^ 6 : ℕ) = 64 := by decide
  rw [h64_pow] at hcases
  rw [land_63_eq_mod, land_63_eq_mod, nat_sub_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]
  set y6 := (c_lo * 2 ^ j) % 64
  have hy6_lt : y6 < 64 := Nat.mod_lt _ (by decide)
  have hmod_eq : (h64 + 64 - y6) % 64 = (h64 % 64 + 64 - y6) % 64 := by
    conv_lhs => rw [← Nat.div_add_mod h64 64]
    rw [show 64 * (h64 / 64) + h64 % 64 + 64 - y6 =
      (h64 % 64 + 64 - y6) + 64 * (h64 / 64) by omega, Nat.add_mul_mod_self_left]
  rw [hmod_eq]
  apply Nat.ble_eq_true_of_le
  rcases hcases with heq | hm1
  · rw [heq, show h64 % 64 + 64 - h64 % 64 = 64 by omega]; decide
  · set x6 := h64 % 64
    have hx6_lt : x6 < 64 := Nat.mod_lt _ (by decide)
    rw [hm1]
    by_cases hx0 : x6 = 0
    · rw [hx0]
    · have h1 : (x6 + (64 - 1)) % 64 = x6 - 1 := by
        rw [show x6 + (64 - 1) = (x6 - 1) + 64 * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show x6 + 64 - (x6 - 1) = 1 + 64 * 1 by omega, Nat.add_mul_mod_self_left]

private lemma turboR2_dispatch
    {ctzFuel B t P maskP a A c lim18 c_win c_lo h64 maskLim m₁ l n : ℕ}
    (ht17 : 17 ≤ t) (hAP : A + 64 ≤ P)
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hmaskLim : maskLim = 2 ^ (A - 18) - 1)
    (hA0 : A ≠ 0) (hlim18 : lim18 = min 18 A)
    (hc_win : c_win = (c / 2 ^ (A - lim18)) % 2 ^ 128)
    (hc_lo : c_lo = Nat.land c 18446744073709551615)
    (hh_eq : h64 = (c / 2 ^ A) % 2 ^ 64)
    (hl1 : 1 ≤ l) (hm_lt : m₁ < 2 ^ A) (hn_eq : n + 1 = 2 ^ a * m₁)
    (hcong : (m₁ + 2 ^ l * c) % 2 ^ (A + min 64 (t + l)) = c % 2 ^ (A + min 64 (t + l)))
    (hbranch0 : (if Nat.beq A 0 || Nat.ble h64 1 then testCandR2 ctzFuel B a A c 0 else true) = true)
    (hsmall : (let m32 := 4294967295
               bindB (Nat.land c_win m32) fun cw32 =>
               bindB (Nat.xor cw32 m32) fun ncw32 =>
               bindB (Nat.land h64 16383) fun h14 =>
               bindB (Nat.shiftRight h14 4) fun ps0 =>
               if Nat.beq (Nat.land (shiftAnd10Tiny cw32 ncw32 ps0) 262143) 0 &&
                  (!Nat.beq (Nat.land h14 15) 0 ||
                   Nat.beq (Nat.land (shiftAnd10Tiny cw32 ncw32
                     (Nat.shiftRight (Nat.land (Nat.add h14 16383) 16383) 4)) 262143) 0) then
                 true
               else
                 checkSmallL_R2 ctzFuel B t a A c lim18 c_win h64 lim18) = true)
    (hmid : (if Nat.ble (Nat.land h64 15) 1 then checkMidL_R2 ctzFuel B t a A c c_lo h64 63
             else if Nat.ble (Nat.land (Nat.sub (Nat.add h64 64) (Nat.land (Nat.shiftLeft c_lo 1) 63)) 63) 1 ||
                     Nat.ble (Nat.land (Nat.sub (Nat.add h64 64) (Nat.land (Nat.shiftLeft c_lo 2) 63)) 63) 1 ||
                     Nat.ble (Nat.land (Nat.sub (Nat.add h64 64) (Nat.land (Nat.shiftLeft c_lo 3) 63)) 63) 1 then
               checkMidL_R2 ctzFuel B t a A c c_lo h64 3
             else true) = true)
    (hswar : (if Nat.ble 19 A then
                let m36 := 68719476735
                bindB (Nat.xor c maskP) fun nc =>
                bindB (Nat.land h64 m36) fun h36 =>
                bindB (Nat.shiftRight h36 6) fun p0 =>
                bindB (Nat.land (shiftAnd30Flat c nc p0) maskLim) fun z0 =>
                scanTurboHits ctzFuel 256 z0 (checkHitFast28 ctzFuel B t a A c h64) &&
                (if Nat.beq (Nat.land h36 63) 0 then
                   bindB (Nat.shiftRight (Nat.land (Nat.add h36 m36) m36) 6) fun p1 =>
                   bindB (Nat.land (shiftAnd30Flat c nc p1) maskLim) fun z1 =>
                   scanTurboHits ctzFuel 256 z1 (checkHitFast28 ctzFuel B t a A c h64)
                 else true)
              else true) = true) :
    riseSum 2 n ≤ B := by
  have hh_lt : h64 < 2 ^ 64 := by rw [hh_eq]; exact Nat.mod_lt _ (by positivity)
  set W := min 64 (t + l)
  have hW_le64 : W ≤ 64 := Nat.min_le_left 64 _
  obtain ⟨hm1_val, hborW⟩ := window_borrow_r2 hm_lt hcong
  by_cases hl_small : l ≤ min 18 A
  · have hdiv_eq : (2 ^ l * c) / 2 ^ A = c / 2 ^ (A - l) := by
      rw [show 2 ^ A = 2 ^ l * 2 ^ (A - l) by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_left _ _ (by positivity)]
    have hh_modW : h64 % 2 ^ W = (c / 2 ^ A) % 2 ^ W := by
      rw [hh_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW_le64)]
    have hbor' : ((h64 % 2 ^ W + 2 ^ W - ((c / 2 ^ (A - l)) % 2 ^ W)) % 2 ^ W) ≤ 1 := by
      rw [hh_modW, ← hdiv_eq]; exact hborW
    have hsmall_run : checkSmallL_R2 ctzFuel B t a A c lim18 c_win h64 lim18 = true := by
      dsimp only at hsmall
      simp only [bindB_eq] at hsmall
      set cw32 := Nat.land c_win 4294967295
      set ncw32 := Nat.xor cw32 4294967295
      set h14 := Nat.land h64 16383
      set ps0 := Nat.shiftRight h14 4
      set ps1 := Nat.shiftRight (Nat.land (Nat.add h14 16383) 16383) 4
      set condSmall := Nat.beq (Nat.land (shiftAnd10Tiny cw32 ncw32 ps0) 262143) 0 &&
        (!Nat.beq (Nat.land h14 15) 0 ||
          Nat.beq (Nat.land (shiftAnd10Tiny cw32 ncw32 ps1) 262143) 0)
      suffices hcf : condSmall = false by
        rw [hcf, ite_cond_false] at hsmall; exact hsmall
      rw [Bool.eq_false_iff]; intro hct
      obtain ⟨hz0_eq, hz1_or⟩ := Bool.and_eq_true_iff.mp hct
      set qs := lim18 - l
      have hqs_lt18 : qs < 18 := by dsimp only [qs]; omega
      have hqsP : qs + 14 ≤ 32 := by omega
      have hW14 : 14 ≤ W := by dsimp only [W]; omega
      have hcw_mod : (cw32 / 2 ^ qs) % 2 ^ 14 = (c / 2 ^ (A - l)) % 2 ^ 14 := by
        have hdvd32 : 2 ^ qs * 2 ^ 14 ∣ 2 ^ 32 := by
          rw [← pow_add]; exact Nat.pow_dvd_pow 2 hqsP
        have hdvd128 : 2 ^ 32 ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 (by decide)
        have hcw_eq : cw32 = (c / 2 ^ (A - lim18)) % 2 ^ 32 := by
          dsimp only [cw32]; rw [land_m32_eq_mod, hc_win, Nat.mod_mod_of_dvd _ hdvd128]
        rw [hcw_eq, div_mod_eq_mod_mul_div _ _ _ (by positivity) (by positivity),
          Nat.mod_mod_of_dvd _ hdvd32,
          ← div_mod_eq_mod_mul_div _ _ _ (by positivity) (by positivity),
          Nat.div_div_eq_div_mul, ← pow_add, show A - lim18 + qs = A - l by rw [hlim18]; omega]
      have hcases14 := borrow_le_one_gen (K := 14) (by decide) hW14 hbor'
      dsimp only at hcases14
      rw [← hcw_mod] at hcases14
      have hh14_eq : h14 = h64 % 2 ^ 14 := land_m14_eq_mod h64
      have hhm14_eq : Nat.land (Nat.add h14 16383) 16383 = (h14 + (2 ^ 14 - 1)) % 2 ^ 14 := by
        rw [land_m14_eq_mod, nat_add_eq]; rfl
      rw [← hh14_eq] at hcases14
      have hncw : ncw32 = Nat.xor cw32 (Nat.sub (Nat.shiftLeft 1 32) 1) := rfl
      have htb18 : Nat.testBit 262143 qs = true := by
        have : (262143 : ℕ) = 2 ^ 18 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hqs_lt18
      rcases hcases14 with hm0 | hm1
      · have htb : Nat.testBit (Nat.land (shiftAnd10Tiny cw32 ncw32 ps0) 262143) qs = true := by
          rw [nat_land_eq, Nat.testBit_and, htb18, Bool.and_true]
          exact shiftAnd10Tiny_spec hqsP hncw
            (testBit_match_of_mod_gen (sh := 4) (W := 10) hm0)
        rw [Nat.eq_of_beq_eq_true hz0_eq] at htb; simp at htb
      · by_cases hlow0 : Nat.beq (Nat.land h14 15) 0 = true
        · rw [hlow0] at hz1_or; simp only [Bool.not_true, Bool.false_or] at hz1_or
          rw [← hhm14_eq] at hm1
          have htb : Nat.testBit (Nat.land (shiftAnd10Tiny cw32 ncw32 ps1) 262143) qs = true := by
            rw [nat_land_eq, Nat.testBit_and, htb18, Bool.and_true]
            exact shiftAnd10Tiny_spec hqsP hncw
              (testBit_match_of_mod_gen (sh := 4) (W := 10) hm1)
          rw [Nat.eq_of_beq_eq_true hz1_or] at htb; simp at htb
        · have hne0 : h14 % 2 ^ 4 ≠ 0 := by
            intro h0
            apply hlow0
            rw [land_15_eq_mod, show (16 : ℕ) = 2 ^ 4 from rfl, h0]; rfl
          have hps_eq : Nat.shiftRight ((h14 + (2 ^ 14 - 1)) % 2 ^ 14) 4 = ps0 :=
            pred_shr_eq_of_low_ne_zero
              (by rw [hh14_eq]; exact Nat.mod_lt _ (by decide)) hne0
          have htb : Nat.testBit (Nat.land (shiftAnd10Tiny cw32 ncw32 ps0) 262143) qs = true := by
            rw [nat_land_eq, Nat.testBit_and, htb18, Bool.and_true, ← hps_eq]
            exact shiftAnd10Tiny_spec hqsP hncw
              (testBit_match_of_mod_gen (sh := 4) (W := 10) hm1)
          rw [Nat.eq_of_beq_eq_true hz0_eq] at htb; simp at htb
    have htest := checkSmallL_R2_mem' (by rw [hlim18]; omega) (by rw [hlim18]; omega)
      hc_win lim18 l hl1 (by rwa [hlim18]) (le_refl _) hsmall_run hbor'
    exact testCandR2_sound' hn_eq (by simp [hA0, show l ≠ 0 by omega, hm1_val]) htest
  · by_cases hl_leA : l ≤ A
    · have hl19 : 19 ≤ l := by omega
      have hA19 : 19 ≤ A := by omega
      have hW36 : 36 ≤ W := by dsimp only [W]; omega
      rw [Nat.ble_eq_true_of_le hA19, ite_cond_true] at hswar
      dsimp only at hswar
      simp only [bindB_eq, Bool.and_eq_true] at hswar
      rcases hswar with ⟨hscan0, hscan1⟩
      set q := A - l
      have hq_lt : q < A - 18 := by omega
      have hqP : q + 36 ≤ P := by omega
      have hdiv_eq : (2 ^ l * c) / 2 ^ A = c / 2 ^ q := by
        rw [show 2 ^ A = 2 ^ l * 2 ^ q by rw [← pow_add]; congr 1; omega,
          Nat.mul_div_mul_left _ _ (by positivity)]
      have hh_modW : h64 % 2 ^ W = (c / 2 ^ A) % 2 ^ W := by
        rw [hh_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW_le64)]
      have hbor_q : ((h64 % 2 ^ W + 2 ^ W - (c / 2 ^ q) % 2 ^ W) % 2 ^ W) ≤ 1 := by
        rw [hh_modW, ← hdiv_eq]; exact hborW
      have hcases36 := borrow_le_one_gen (K := 36) (by decide) hW36 hbor_q
      dsimp only at hcases36
      set h36 := Nat.land h64 68719476735
      set hm36 := Nat.land (Nat.add h36 68719476735) 68719476735
      have hh36_eq : h36 = h64 % 2 ^ 36 := land_m36_eq_mod h64
      have hhm36_eq : hm36 = (h36 + (2 ^ 36 - 1)) % 2 ^ 36 := by
        dsimp only [hm36]; rw [land_m36_eq_mod, nat_add_eq]; rfl
      rw [← hh36_eq, ← hhm36_eq] at hcases36
      have htb_lim : Nat.testBit maskLim q = true := by
        rw [hmaskLim, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hq_lt
      set nc := Nat.xor c maskP
      have hnc_eq : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1) := by
        dsimp only [nc]; rw [hmaskP]
      set p0 := Nat.shiftRight h36 6
      set p1 := Nat.shiftRight hm36 6
      have hhit : checkHitFast28 ctzFuel B t a A c h64 q = true := by
        rcases hcases36 with hm0 | hm1
        · have htb : Nat.testBit (Nat.land (shiftAnd30Flat c nc p0) maskLim) q = true := by
            rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
            exact shiftAnd30Flat_spec hqP hnc_eq
              (testBit_match_of_mod_gen (sh := 6) (W := 30) hm0)
          exact scanTurboHits_sound ctzFuel 256 _ _ q hscan0 htb
        · by_cases hlow0 : Nat.beq (Nat.land h36 63) 0 = true
          · rw [hlow0, ite_cond_true] at hscan1
            have htb : Nat.testBit (Nat.land (shiftAnd30Flat c nc p1) maskLim) q = true := by
              rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
              exact shiftAnd30Flat_spec hqP hnc_eq
                (testBit_match_of_mod_gen (sh := 6) (W := 30) hm1)
            exact scanTurboHits_sound ctzFuel 256 _ _ q hscan1 htb
          · have hne0 : h36 % 2 ^ 6 ≠ 0 := by
              intro h0; apply hlow0
              rw [land_63_eq_mod, show (64 : ℕ) = 2 ^ 6 from rfl, h0]; rfl
            have hp10 : p1 = p0 := by
              dsimp only [p1, p0]; rw [hhm36_eq]
              exact pred_shr_eq_of_low_ne_zero
                (by rw [hh36_eq]; exact Nat.mod_lt _ (by decide)) hne0
            have htb : Nat.testBit (Nat.land (shiftAnd30Flat c nc p0) maskLim) q = true := by
              rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true, ← hp10]
              exact shiftAnd30Flat_spec hqP hnc_eq
                (testBit_match_of_mod_gen (sh := 6) (W := 30) hm1)
            exact scanTurboHits_sound ctzFuel 256 _ _ q hscan0 htb
      unfold checkHitFast28 at hhit
      rw [Nat.ble_eq_true_of_le (by rw [nat_add_eq]; omega : Nat.add q 19 ≤ A), ite_cond_true] at hhit
      simp only [bindB_eq] at hhit
      have hsub_Aq : Nat.sub A q = l := by rw [nat_sub_eq]; omega
      rw [hsub_Aq] at hhit
      set w_code := if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l
      have hw_eq : w_code = W := by
        dsimp only [w_code, W]; rw [nat_add_eq]
        cases hble : Nat.ble 64 (t + l)
        · rw [ite_cond_false]
          have : ¬ 64 ≤ t + l := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
          omega
        · rw [ite_cond_true]; have := Nat.le_of_ble_eq_true hble; omega
      have hble_w : Nat.ble (Nat.land (Nat.sub (Nat.add (Nat.land h64 (Nat.sub (Nat.shiftLeft 1 w_code) 1))
          (Nat.shiftLeft 1 w_code)) (Nat.land (Nat.shiftRight c q) (Nat.sub (Nat.shiftLeft 1 w_code) 1)))
          (Nat.sub (Nat.shiftLeft 1 w_code) 1)) 1 = true := by
        rw [land_mask_eq_mod, land_mask_eq_mod, land_mask_eq_mod]
        simp only [nat_sub_eq, nat_add_eq, nat_shl_eq, nat_shr_eq, Nat.shiftLeft_eq,
          Nat.shiftRight_eq_div_pow, one_mul, hw_eq]
        exact Nat.ble_eq_true_of_le hbor_q
      rw [hble_w, ite_cond_true] at hhit
      exact testCandR2_sound' hn_eq (by simp [hA0, show l ≠ 0 by omega, hm1_val]) hhit
    · have hl_gtA : A < l := by omega
      have hm1_zero : m₁ = c % 2 ^ A := by
        have hdvdA : 2 ^ A ∣ 2 ^ l * c :=
          dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_of_lt hl_gtA)) c
        rw [hm1_val, Nat.mod_eq_zero_of_dvd hdvdA, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
      by_cases hl_mid : l ≤ A + 63
      · set j := l - A
        have hj1 : 1 ≤ j := by omega
        have hj63 : j ≤ 63 := by omega
        have hl_eq : l = A + j := by omega
        have hdiv_eq : (2 ^ l * c) / 2 ^ A = c * 2 ^ j := by
          rw [show 2 ^ l * c = 2 ^ A * (c * 2 ^ j) by rw [hl_eq, pow_add]; ring,
            Nat.mul_div_cancel_left _ (by positivity)]
        have hclo_mod : (c_lo * 2 ^ j) % 2 ^ W = (c * 2 ^ j) % 2 ^ W := by
          rw [hc_lo, land_m64_eq_mod, Nat.mul_mod, Nat.mod_mod_of_dvd c (Nat.pow_dvd_pow 2 hW_le64),
            ← Nat.mul_mod]
        have hh_modW : h64 % 2 ^ W = (c / 2 ^ A) % 2 ^ W := by
          rw [hh_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW_le64)]
        have hbor_mid : ((h64 % 2 ^ W + 2 ^ W - ((c_lo * 2 ^ j) % 2 ^ W)) % 2 ^ W) ≤ 1 := by
          rw [hh_modW, hclo_mod, ← hdiv_eq]; exact hborW
        have hW_eq : W = min 64 (t + (A + j)) := by dsimp only [W]; rw [← hl_eq]
        rw [hW_eq] at hbor_mid
        have htest : testCandR2 ctzFuel B a A c 0 = true := by
          cases hg15 : Nat.ble (Nat.land h64 15) 1
          · rw [hg15, ite_cond_false] at hmid
            by_cases hj3 : j ≤ 3
            · have h6W : 6 ≤ min 64 (t + (A + j)) := by omega
              have h6check := mod64_borrow_check h6W hbor_mid
              have hor_true : (Nat.ble (Nat.land (Nat.sub (Nat.add h64 64)
                  (Nat.land (Nat.shiftLeft c_lo 1) 63)) 63) 1 ||
                Nat.ble (Nat.land (Nat.sub (Nat.add h64 64)
                  (Nat.land (Nat.shiftLeft c_lo 2) 63)) 63) 1 ||
                Nat.ble (Nat.land (Nat.sub (Nat.add h64 64)
                  (Nat.land (Nat.shiftLeft c_lo 3) 63)) 63) 1) = true := by
                rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with hj_eq | hj_eq | hj_eq
                · rw [hj_eq] at h6check; rw [h6check]; rfl
                · rw [hj_eq] at h6check; rw [h6check, Bool.or_true]; rfl
                · rw [hj_eq] at h6check; rw [h6check, Bool.or_true]
              rw [hor_true, ite_cond_true] at hmid
              exact checkMidL_R2_mem' 3 j hj1 hj3 hmid hbor_mid
            · exfalso
              set w4 := min 64 (t + (A + j))
              have hdvd16_w : 16 ∣ 2 ^ w4 := by
                change 2 ^ 4 ∣ 2 ^ w4; exact Nat.pow_dvd_pow 2 (by dsimp only [w4]; omega)
              have hdvd16_j : 16 ∣ c_lo * 2 ^ j :=
                dvd_mul_of_dvd_right (by change 2 ^ 4 ∣ 2 ^ j; exact Nat.pow_dvd_pow 2 (by omega)) c_lo
              set g4 := (c_lo * 2 ^ j) % 2 ^ w4
              have hg4_lt : g4 < 2 ^ w4 := Nat.mod_lt _ (by positivity)
              have hg4_mod16 : g4 % 16 = 0 := by
                dsimp only [g4]
                rw [Nat.mod_mod_of_dvd _ hdvd16_w, Nat.mod_eq_zero_of_dvd hdvd16_j]
              have hh_mod16 : (h64 % 2 ^ w4) % 16 = h64 % 16 := Nat.mod_mod_of_dvd h64 hdvd16_w
              set x4 := (h64 % 2 ^ w4 + 2 ^ w4 - g4) % 2 ^ w4
              have hx4_le : x4 ≤ 1 := hbor_mid
              have hx4_mod16 : x4 % 16 = h64 % 16 := by
                dsimp only [x4]
                rw [Nat.mod_mod_of_dvd _ hdvd16_w]
                obtain ⟨qw, hqw⟩ := hdvd16_w
                obtain ⟨qg, hqg⟩ : 16 ∣ g4 := Nat.dvd_of_mod_eq_zero hg4_mod16
                have hqg_lt : qg < qw := by omega
                rw [show h64 % 2 ^ w4 + 2 ^ w4 - g4 = h64 % 2 ^ w4 + 16 * (qw - qg) by omega,
                  Nat.add_mul_mod_self_left, hh_mod16]
              have hh16_le : h64 % 16 ≤ 1 := by
                rw [← hx4_mod16]; exact le_trans (Nat.mod_le x4 16) hx4_le
              rw [land_15_eq_mod, Nat.ble_eq_true_of_le hh16_le] at hg15
              cases hg15
          · rw [hg15, ite_cond_true] at hmid
            exact checkMidL_R2_mem' 63 j hj1 hj63 hmid hbor_mid
        exact testCandR2_sound' (l := 0) hn_eq (by simp [hA0, hm1_zero]) htest
      · have hW64 : W = 64 := by dsimp only [W]; omega
        have hdiv_mod0 : ((2 ^ l * c) / 2 ^ A) % 2 ^ 64 = 0 := by
          have hsplit : 2 ^ l * c = 2 ^ A * (2 ^ 64 * (2 ^ (l - A - 64) * c)) := by
            conv_lhs => rw [show l = A + 64 + (l - A - 64) by omega, pow_add, pow_add]
            ring
          rw [hsplit, Nat.mul_div_cancel_left _ (by positivity)]
          exact Nat.mul_mod_right (2 ^ 64) _
        rw [hW64, ← hh_eq, hdiv_mod0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hh_lt] at hborW
        have hble_h : (Nat.beq A 0 || Nat.ble h64 1) = true := by
          rw [Nat.ble_eq_true_of_le hborW, Bool.or_true]
        rw [hble_h, ite_cond_true] at hbranch0
        exact testCandR2_sound' (l := 0) hn_eq (by simp [hA0, hm1_zero]) hbranch0

private lemma fastR2LoopTurbo30_sound {ctzFuel N B t t1Pow mask128 P maskP : ℕ}
    (hNB : N ≤ B) (ht17 : 17 ≤ t) (ht : t = B + 1 - N) (ht1Pow : t1Pow = 2 ^ (t + 1))
    (hmask128 : mask128 = Nat.sub (Nat.shiftLeft 1 128) 1)
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1) :
    ∀ (cnt a_cur c maskLim a : ℕ),
    cnt ≤ a_cur → a_cur ≤ N → a_cur < a + cnt → a ≤ a_cur →
    (N - a) + 64 ≤ P →
    (3 ^ a_cur * c) % 2 ^ P = 1 →
    maskLim = 2 ^ (N - a_cur - 18) - 1 →
    fastR2LoopTurbo30 ctzFuel N B t t1Pow mask128 maskP cnt a_cur c maskLim = true →
    ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → (riseStep n).1 = a → riseSum 2 n ≤ B := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ _ hgt hle _ _ _ _ _ _ _ _; omega
  | succ cnt' ih =>
    intro a_cur c maskLim a hcnt_le ha_curN hgt hle haP hinv hmlim hloop n hn_odd hn_lt ha_eq
    dsimp only [fastR2LoopTurbo30] at hloop
    obtain ⟨A, hA_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨maskLimNext, hmlim_next, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨hbody, hloop⟩ := Bool.and_eq_true_iff.mp hloop
    obtain ⟨c_next, hc_next_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨a_next, ha_next_def, hrec⟩ := bindB_true_iff.mp hloop
    have ha1 : 1 ≤ a := by rw [← ha_eq]; exact (riseStep_spec hn_odd).1
    have hA_sub : A = N - a_cur := by rw [hA_def, nat_sub_eq]
    rcases (by omega : a ≤ a_cur - 1 ∨ a = a_cur) with hle' | rfl
    · have ha_next_eq : a_next = a_cur - 1 := by rw [ha_next_def, nat_sub_eq]
      have hinv' : (3 ^ a_next * c_next) % 2 ^ P = 1 := by
        have hland : c_next = (3 * c) % 2 ^ P := by
          rw [hc_next_def, hmaskP, land_mask_eq_mod, nat_mul_eq]
        rw [hland, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show 3 ^ a_next * (3 * c) = 3 ^ a_cur * c by
            (conv_rhs => rw [show a_cur = a_next + 1 by omega, pow_succ]); ring, hinv]
      have hmlim' : maskLimNext = 2 ^ (N - a_next - 18) - 1 := by
        rw [hmlim_next]
        by_cases h18 : 18 ≤ A
        · rw [Nat.ble_eq_true_of_le h18, ite_cond_true, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq,
            pow_one, hmlim, show N - a_next - 18 = (N - a_cur - 18) + 1 by omega, pow_succ]
          have hpos : 1 ≤ 2 ^ (N - a_cur - 18) := Nat.one_le_pow _ 2 (by decide)
          omega
        · have hbf : Nat.ble 18 A = false :=
            Bool.eq_false_iff.mpr fun hh => h18 (Nat.le_of_ble_eq_true hh)
          rw [hbf, ite_cond_false, show N - a_next - 18 = 0 by omega]; rfl
      exact ih a_next c_next maskLimNext a (by omega) (by omega) (by omega) (by omega)
        haP hinv' hmlim' hrec n hn_odd hn_lt ha_eq
    · cases hskip : (Nat.ble a (Nat.add t 1) && Nat.blt a N && Nat.blt (Nat.pow 3 a) t1Pow)
      · rw [hskip, ite_cond_false] at hbody
        obtain ⟨h64, hh_def, hbody⟩ := bindB_true_iff.mp hbody
        obtain ⟨h01, hbranch_swar⟩ := Bool.and_eq_true_iff.mp hbody
        obtain ⟨hbranch0, hbranch_mid⟩ := Bool.and_eq_true_iff.mp h01
        by_cases hA0 : A = 0
        · have haN : a = N := by omega
          have hctz_a : ctz (n + 1) = N := ha_eq.trans haN
          have hm_odd : ((n + 1) / 2 ^ N) % 2 = 1 := by
            rw [← hctz_a]; exact div_two_pow_ctz_odd (by omega)
          have hn_eq : n + 1 = 2 ^ N * ((n + 1) / 2 ^ N) := by
            rw [← hctz_a]; exact (Nat.mul_div_cancel' (two_pow_ctz_dvd (n + 1))).symm
          have hm1_eq : (n + 1) / 2 ^ N = 1 := by
            have hm_pos : 1 ≤ (n + 1) / 2 ^ N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_odd
            have := Nat.le_of_mul_le_mul_left (by omega : 2 ^ N * ((n + 1) / 2 ^ N) ≤ 2 ^ N * 1) (by positivity)
            omega
          rw [hA0, haN] at hbranch0
          simp only [Nat.beq_refl, Bool.true_or, ↓reduceIte] at hbranch0
          exact testCandR2_sound' (A := 0) (l := 0) hn_eq (by simp [hm1_eq]) hbranch0
        · have hA_beq_f : Nat.beq A 0 = false :=
            Bool.eq_false_iff.mpr fun hh => hA0 (Nat.eq_of_beq_eq_true hh)
          rw [hA_beq_f, ite_cond_false] at hbranch_mid
          obtain ⟨lim18, hlim18_def, hbranch_mid⟩ := bindB_true_iff.mp hbranch_mid
          obtain ⟨c_win, hc_win_def, hbranch_mid⟩ := bindB_true_iff.mp hbranch_mid
          obtain ⟨c_lo, hc_lo_def, hbranch_mid⟩ := bindB_true_iff.mp hbranch_mid
          obtain ⟨hsmall, hmid⟩ := Bool.and_eq_true_iff.mp hbranch_mid
          have hlim18_eq : lim18 = min 18 A := by
            rw [hlim18_def]
            cases hble : Nat.ble 18 A
            · rw [ite_cond_false]
              have : ¬ 18 ≤ A := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
              omega
            · rw [ite_cond_true]; have := Nat.le_of_ble_eq_true hble; omega
          have hc_win_eq : c_win = (c / 2 ^ (A - lim18)) % 2 ^ 128 := by
            rw [hc_win_def, hmask128, land_mask_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow, nat_sub_eq]
          have hAP : A + 64 ≤ P := by rwa [hA_sub]
          by_contra hgt_B
          obtain ⟨m₁, l, hl1, _, hm_lt, hn_eq, hcong⟩ :=
            checkR2_extract_cong_P hNB ht hAP ha1 (by omega) hA_sub hinv hn_lt ha_eq (Nat.lt_of_not_ge hgt_B)
          have hh_eq : h64 = (c / 2 ^ A) % 2 ^ 64 := by
            rw [hh_def, land_m64_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
          exact hgt_B (turboR2_dispatch ht17 hAP hmaskP (by rwa [← hA_sub] at hmlim)
            hA0 hlim18_eq hc_win_eq hc_lo_def hh_eq hl1 hm_lt hn_eq hcong hbranch0 hsmall hmid hbranch_swar)
      · obtain ⟨hab, h3a_blt⟩ := Bool.and_eq_true_iff.mp hskip
        obtain ⟨_, ha_blt⟩ := Bool.and_eq_true_iff.mp hab
        have h3a_lt : 3 ^ a < 2 ^ (B + 2 - N) := by
          have h1 : Nat.pow 3 a < t1Pow := Nat.le_of_ble_eq_true h3a_blt
          rw [nat_pow_eq, ht1Pow, show t + 1 = B + 2 - N by omega] at h1; exact h1
        exact small_a_bound_r2' hNB ha1 (Nat.le_of_ble_eq_true ha_blt) h3a_lt hn_lt ha_eq

theorem checkR2Turbo30Range_sound {N B a_lo a_hi : ℕ}
    (h : checkR2Turbo30Range N B a_lo a_hi = true) :
    ValidRange2 N B a_lo a_hi := by
  dsimp only [checkR2Turbo30Range] at h
  obtain ⟨hb0, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb1, hhiN⟩ := Bool.and_eq_true_iff.mp hb0
  obtain ⟨hb2, hlohi⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨_, hN16⟩ := Bool.and_eq_true_iff.mp hb2
  have hN16' : N + 16 ≤ B := by have := Nat.le_of_ble_eq_true hN16; rwa [nat_add_eq] at this
  have hlohi' : a_lo ≤ a_hi := Nat.le_of_ble_eq_true hlohi
  have hhiN' : a_hi ≤ N := Nat.le_of_ble_eq_true hhiN
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨t1Pow, ht1Pow_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨mask128, hmask128_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨P, hP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨ctzFuel, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨cnt, hcnt_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskP, hmaskP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨pow3_hi, hpow3_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨c_init, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskLimInit, hmlim_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hinv_beq, hloop⟩ := Bool.and_eq_true_iff.mp h
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have ht1Pow_eq : t1Pow = 2 ^ (t + 1) := by
    rw [ht1Pow_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq]
  have hP_eq : P = (N - a_lo) + 64 := by rw [hP_def, nat_add_eq, nat_sub_eq]
  have hcnt_eq : cnt = a_hi - a_lo := by rw [hcnt_def, nat_sub_eq]
  have hmlim_eq : maskLimInit = 2 ^ (N - a_hi - 18) - 1 := by
    rw [hmlim_def, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_sub_eq, nat_sub_eq]
  rw [hpow3_def] at hinv_beq
  have hinv := powModAux_inv_cert hmaskP_def hinv_beq
  intro n hn_odd hn_lt ha_gt ha_le
  exact fastR2LoopTurbo30_sound (by omega) (by omega) ht_eq ht1Pow_eq hmask128_def hmaskP_def
    cnt a_hi c_init maskLimInit (riseStep n).1 (by omega) hhiN' (by omega) ha_le (by omega)
    hinv hmlim_eq hloop n hn_odd hn_lt rfl

theorem CertTurboRange2.sound {N B lo hi : ℕ} (h : CertTurboRange2 N B lo hi) :
    ValidRange2 N B lo hi := by
  induction h with
  | leaf hc => exact checkR2Turbo30Range_sound hc
  | join _ _ ih1 ih2 => exact validRange2_join ih1 ih2

end Collatz.RiseCapsTurboR2
