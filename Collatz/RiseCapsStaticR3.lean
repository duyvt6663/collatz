import Collatz.RiseCapsFastR2
import Collatz.RiseCapsTurboR2
import Collatz.RiseCapsStaticR3Kernel

/-!
# Soundness Bridge for Static Bloom-Handshake 3-Rise Certificates (`Collatz.RiseCapsStaticR3`)

Connects the zero-Mathlib kernel evaluators in `Collatz.RiseCapsStaticR3Kernel`
(`CertCutoffRange3`, `CertSideR3`, `CertSideL3`) to `Collatz.RiseCaps.RiseCap.Valid 3 N B`.
-/

namespace Collatz.RiseCapsStaticR3

set_option maxHeartbeats 800000
set_option exponentiation.threshold 65536

open Collatz Collatz.Cycles Collatz.RiseCaps Collatz.RiseCapsKernel
open Collatz.RiseCapsFastR2 Collatz.RiseCapsTurboKernel Collatz.RiseCapsTurboR2
open Collatz.FourRise Collatz.RiseCapsStaticR3Kernel

private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private lemma shl_one_eq_pow (w : ℕ) : Nat.shiftLeft 1 w = 2 ^ w := by
  rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul]

private lemma ite_cond_false {α : Sort*} [Decidable (false = true)] (a b : α) :
    (if false = true then a else b) = b := if_neg Bool.noConfusion

private lemma ite_cond_true {α : Sort*} [Decidable (true = true)] (a b : α) :
    (if true = true then a else b) = a := if_pos rfl

private lemma cond_false {α : Type*} (a b : α) : (bif false then a else b) = b := rfl
private lemma cond_true {α : Type*} (a b : α) : (bif true then a else b) = a := rfl

attribute [local irreducible] mask68R3

private lemma survRunLoop_sound {c : ℕ} {f : ℕ → Bool} :
    ∀ (fuel z : ℕ),
      survContainsLoop c fuel z = true →
      survRunLoop f fuel z = true →
      f c = true
  | 0, _, hc, _ => by simp [survContainsLoop] at hc
  | fuel + 1, z, hc, hr => by
    unfold survContainsLoop at hc
    unfold survRunLoop at hr
    cases hz : Nat.beq z 0
    · rw [hz, cond_false] at hc hr
      obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hr
      rw [valB_eq] at htail
      cases heq : Nat.beq (Nat.land z mask68R3) c
      · rw [heq, cond_false, valB_eq] at hc
        exact survRunLoop_sound fuel (Nat.shiftRight z 68) hc htail
      · rwa [← Nat.eq_of_beq_eq_true heq]
    · rw [hz, cond_true] at hc; cases hc

private lemma survRun_sound {t : B16Tree12} {bIdx c : ℕ} {f : ℕ → Bool}
    (hc : survContains t bIdx c = true)
    (hr : survRun t bIdx f = true) : f c = true := by
  unfold survContains at hc
  unfold survRun at hr
  rw [valB_eq] at hc hr
  exact survRunLoop_sound 1024 (b12Get t bIdx) hc hr

attribute [local irreducible] b20Test b12Get survContains survRun bloomR3H1 ctz64k

@[simp] private lemma bindB_eq (x : ℕ) (f : ℕ → Bool) : bindB x f = f x := by
  unfold bindB; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

@[simp] private lemma bindN_eq (x : ℕ) (f : ℕ → ℕ) : bindN x f = f x := by
  unfold bindN; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

private lemma land_mask_eq_mod (x w : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1) = x % 2 ^ w := by
  change x &&& (1 <<< w - 1) = x % 2 ^ w
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 :=
  land_mask_eq_mod x 1

private lemma powFastAux_spec : ∀ (fuel b e acc : ℕ), e < 2 ^ fuel →
    powFastAux fuel b e acc = acc * b ^ e
  | 0, _, e, acc, he => by
    have : e = 0 := by simpa using he
    subst e; simp [powFastAux]
  | fuel + 1, b, e, acc, he => by
    unfold powFastAux
    by_cases he0 : e = 0
    · subst e; simp
    · have hb0 : Nat.beq e 0 = false :=
        Bool.eq_false_iff.mpr fun h => he0 (Nat.eq_of_beq_eq_true h)
      rw [hb0, cond_false]
      simp only [bindN_eq, nat_mul_eq]
      have he_shr : Nat.shiftRight e 1 = e / 2 := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have he_lt : e / 2 < 2 ^ fuel :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [pow_succ] at he; omega)
      rw [he_shr, powFastAux_spec fuel _ (e / 2) _ he_lt]
      have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
      rw [show (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) by rw [pow_mul, sq]]
      rw [land_one_eq_mod_two]
      rcases Nat.mod_two_eq_zero_or_one e with hm0 | hm1
      · rw [hm0]; dsimp only [Nat.beq, cond]
        have he2 : 2 * (e / 2) = e := by omega
        rw [he2]
      · rw [hm1]; dsimp only [Nat.beq, cond]
        conv_rhs => rw [← hdm, hm1, pow_add, pow_one]
        ring

private lemma pow3Fast_eq {e : ℕ} (he : e < 1048576) : pow3Fast e = 3 ^ e := by
  unfold pow3Fast
  rw [powFastAux_spec 20 3 e 1 (by simpa using he), one_mul]

private lemma replayR3_sound : ∀ (r remB n : ℕ), replayR3 r remB n = true → riseSum r n ≤ remB
  | 0, _, _, _ => Nat.zero_le _
  | 1, remB, n, h => by
    unfold replayR3 at h
    simp only [valB_eq, Bool.and_eq_true] at h
    rcases h with ⟨⟨hq_odd, hqk⟩, hk_le⟩
    set k := ctz64k (Nat.add n 1)
    set q := Nat.shiftRight (Nat.add n 1) k
    have hodd : q % 2 = 1 := by
      have := Nat.eq_of_beq_eq_true hq_odd; rwa [land_one_eq_mod_two] at this
    have hmul : 2 ^ k * q = n + 1 := by
      have := Nat.eq_of_beq_eq_true hqk
      rw [nat_shl_eq, Nat.shiftLeft_eq, nat_add_eq, mul_comm] at this
      exact this
    obtain ⟨hctz, _⟩ := ctz_unique hodd hmul
    change (riseStep n).1 + 0 ≤ remB
    have hrs1 : (riseStep n).1 = k := by unfold riseStep; dsimp only; exact hctz
    rw [hrs1, add_zero]
    exact Nat.le_of_ble_eq_true hk_le
  | r' + 2, remB, n, h => by
    unfold replayR3 at h
    simp only [valB_eq, Bool.and_eq_true, and_assoc] at h
    rcases h with ⟨hk20, hq_odd, hqk, hk_le, hpeak1, hn'_odd, hn'd, hrec⟩
    set k := ctz64k (Nat.add n 1)
    set q := Nat.shiftRight (Nat.add n 1) k
    have hk_lt20 : k < 1048576 := Nat.le_of_ble_eq_true hk20
    have hodd : q % 2 = 1 := by
      have := Nat.eq_of_beq_eq_true hq_odd; rwa [land_one_eq_mod_two] at this
    have hmul : 2 ^ k * q = n + 1 := by
      have := Nat.eq_of_beq_eq_true hqk
      rw [nat_shl_eq, Nat.shiftLeft_eq, nat_add_eq, mul_comm] at this
      exact this
    obtain ⟨hctz_n, hdiv_n⟩ := ctz_unique hodd hmul
    set peak := Nat.sub (Nat.mul (pow3Fast k) q) 1
    set d := ctz64k peak
    set n' := Nat.shiftRight peak d
    have hodd' : n' % 2 = 1 := by
      have := Nat.eq_of_beq_eq_true hn'_odd; rwa [land_one_eq_mod_two] at this
    have hmul' : 2 ^ d * n' = peak := by
      have := Nat.eq_of_beq_eq_true hn'd
      rw [nat_shl_eq, Nat.shiftLeft_eq, mul_comm] at this
      exact this
    obtain ⟨hctz_p, hdiv_p⟩ := ctz_unique hodd' hmul'
    have hpeak_eq : 3 ^ k * ((n + 1) / 2 ^ k) - 1 = peak := by
      dsimp only [peak]; rw [hdiv_n, nat_sub_eq, nat_mul_eq, pow3Fast_eq hk_lt20]
    have hrs : riseStep n = (k, n') := by
      unfold riseStep; dsimp only
      rw [hctz_n, hpeak_eq, hctz_p, hdiv_p]
    have ih := replayR3_sound (r' + 1) (Nat.sub remB k) n' hrec
    have hk_le' : k ≤ remB := Nat.le_of_ble_eq_true hk_le
    rw [nat_sub_eq] at ih
    change (riseStep n).1 + riseSum (r' + 1) (riseStep n).2 ≤ remB
    rw [hrs]; dsimp only
    omega

private lemma land_15_eq_mod (x : ℕ) : Nat.land x 15 = x % 16 := by
  have : (15 : ℕ) = Nat.sub (Nat.shiftLeft 1 4) 1 := by decide
  rw [this, land_mask_eq_mod]; rfl

private lemma land_m20_eq_mod (x : ℕ) : Nat.land x 1048575 = x % 2 ^ 20 := by
  have : (1048575 : ℕ) = Nat.sub (Nat.shiftLeft 1 20) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_m16_eq_mod (x : ℕ) : Nat.land x 65535 = x % 2 ^ 16 := by
  have : (65535 : ℕ) = Nat.sub (Nat.shiftLeft 1 16) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_m62R3_eq_mod (x : ℕ) : Nat.land x m62R3 = x % 2 ^ 62 := by
  have : m62R3 = Nat.sub (Nat.shiftLeft 1 62) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma entry_pack_decode {tR s d width : ℕ}
    (hw35 : width ≤ 35) (htR : tR ≤ 2 ^ width) (hs16 : s < 65536) (hd16 : d < 65536) :
    let entry := packEntryR3 d s tR
    entry < 2 ^ 68 ∧
      Nat.shiftRight entry 32 = tR ∧
      Nat.land (Nat.shiftRight entry 16) 65535 = s ∧
      Nat.land entry 65535 = d := by
  dsimp only [packEntryR3]
  simp only [nat_add_eq, nat_shl_eq, nat_shr_eq, land_m16_eq_mod,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have htR36 : tR < 2 ^ 36 := by
    calc tR ≤ 2 ^ width := htR
      _ ≤ 2 ^ 35 := Nat.pow_le_pow_right (by decide) hw35
      _ < 2 ^ 36 := by decide
  refine ⟨by omega, by omega, by omega, by omega⟩

attribute [local irreducible] packEntryR3

private lemma minR3_eq (a b : ℕ) : minR3 a b = min a b := by
  unfold minR3
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos rfl, Nat.min_eq_left h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.le_of_ble_eq_true hb)
    rw [hf, if_neg Bool.false_ne_true, Nat.min_eq_right (by omega)]

private lemma maxR3_eq (a b : ℕ) : maxR3 a b = max a b := by
  unfold maxR3
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos rfl, Nat.max_eq_right h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.le_of_ble_eq_true hb)
    rw [hf, if_neg Bool.false_ne_true, Nat.max_eq_left (by omega)]

/-! ## Part 1: 16-Bit Flat Shift-And SWAR Lemmas -/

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

private lemma testBit_choice16 {c nc P p q k : ℕ} (hqk : q + 4 + k < P)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hp : Nat.testBit c (q + 4 + k) = Nat.testBit p k) :
    Nat.testBit (if Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1 then c else nc)
      (q + 4 + k) = true := by
  have hnc_tb : Nat.testBit nc (q + 4 + k) = !Nat.testBit c (q + 4 + k) := by
    rw [hnc, nat_xor_eq, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hqk, Bool.xor_true]
  rw [← testBit_eq_shr_land_one p k] at hp
  cases hb : Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1
  · rw [ite_cond_false, hnc_tb, hp, hb]; rfl
  · rw [ite_cond_true, hp, hb]

private lemma sa_step16 {s c nc P p q k : ℕ} (hqP : q + 20 ≤ P) (hk : k + 1 < 16)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hs : Nat.testBit s (q + 4 + (k + 1)) = true)
    (hp : Nat.testBit c (q + 4 + k) = Nat.testBit p k) :
    Nat.testBit (Nat.land (Nat.shiftRight s 1)
      (if Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1 then c else nc)) (q + 4 + k) = true := by
  change Nat.testBit ((s >>> 1) &&& _) (q + 4 + k) = true
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show 1 + (q + 4 + k) = q + 4 + (k + 1) by omega,
    hs, testBit_choice16 (by omega) hnc hp]
  rfl

private lemma shiftAnd16Flat_spec {c nc P p q : ℕ} (hqP : q + 20 ≤ P)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hm : ∀ k < 16, Nat.testBit c (q + 4 + k) = Nat.testBit p k) :
    Nat.testBit (shiftAnd16Flat c nc p) q = true := by
  unfold shiftAnd16Flat
  dsimp only
  rw [nat_shr_eq, Nat.testBit_shiftRight, Nat.add_comm 4 q,
    show Nat.land p 1 = Nat.land (Nat.shiftRight p 0) 1 from rfl,
    show q + 4 = q + 4 + 0 from (Nat.add_zero _).symm]
  refine sa_step16 hqP (by decide) hnc ?_ (hm 0 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 1 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 2 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 3 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 4 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 5 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 6 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 7 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 8 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 9 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 10 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 11 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 12 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 13 (by decide))
  refine sa_step16 hqP (by decide) hnc ?_ (hm 14 (by decide))
  exact testBit_choice16 (by omega) hnc (hm 15 (by decide))

private lemma borrow20_of_borrowW {X Y W : ℕ} (h20 : 20 ≤ W)
    (hbor : ((X % 2 ^ W + 2 ^ W - Y % 2 ^ W) % 2 ^ W) ≤ 1) :
    let h20_val := X % 2 ^ 20
    let hm20 := (h20_val + 1048575) % 2 ^ 20
    Y % 2 ^ 20 = h20_val ∨ Y % 2 ^ 20 = hm20 := by
  dsimp only
  set xw := X % 2 ^ W
  set yw := Y % 2 ^ W
  have hxw : xw < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hyw : yw < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hdvd : 2 ^ 20 ∣ 2 ^ W := Nat.pow_dvd_pow 2 h20
  have hx20 : xw % 2 ^ 20 = X % 2 ^ 20 := Nat.mod_mod_of_dvd X hdvd
  have hy20 : yw % 2 ^ 20 = Y % 2 ^ 20 := Nat.mod_mod_of_dvd Y hdvd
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
  · exact Or.inl (by rw [← hx20, ← hy20, heq])
  · refine Or.inr ?_
    have hmod20 : (yw + 1) % 2 ^ 20 = X % 2 ^ 20 := by
      rw [← hx20, ← h1, Nat.mod_mod_of_dvd _ hdvd]
    rw [← hmod20, Nat.mod_add_mod, show yw + 1 + 1048575 = yw + 2 ^ 20 * 1 by omega,
      Nat.add_mul_mod_self_left, hy20]

private lemma testBit_match20 {C idx val : ℕ} (hm : (C / 2 ^ idx) % 2 ^ 20 = val) :
    ∀ k < 16, Nat.testBit C (idx + 4 + k) = Nat.testBit (Nat.shiftRight val 4) k := by
  intro k hk
  rw [nat_shr_eq, Nat.testBit_shiftRight, ← hm, Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : 4 + k < 20), Bool.true_and, Nat.testBit_div_two_pow]
  congr 1; omega

private lemma pred20_shr4_eq_of_low_ne_zero {x : ℕ} (hx : x < 2 ^ 20) (hlow : x % 16 ≠ 0) :
    Nat.shiftRight ((x + 1048575) % 2 ^ 20) 4 = Nat.shiftRight x 4 := by
  have hpos_x : 1 ≤ x := Nat.pos_of_ne_zero fun h0 => hlow (by simp [h0])
  have hm_eq : (x + 1048575) % 2 ^ 20 = x - 1 := by
    rw [show x + 1048575 = (x - 1) + 2 ^ 20 * 1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hm_eq, nat_shr_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  change (x - 1) / 16 = x / 16
  omega

private lemma shiftAnd16_detect_hit {ctzFuel P cnt u_sh va M_top idx : ℕ}
    {checkHit : ℕ → Bool}
    (hidx_lt : idx < cnt) (hidx_P : idx + 20 ≤ P)
    (hm20 : (va / 2 ^ M_top) % 2 ^ 20 = (u_sh / 2 ^ idx) % 2 ^ 20 ∨
            ((va / 2 ^ M_top) % 2 ^ 20 + 1048575) % 2 ^ 20 = (u_sh / 2 ^ idx) % 2 ^ 20)
    (hscan0 : scanTurboHits ctzFuel (Nat.add cnt 1)
      (Nat.land (shiftAnd16Flat u_sh (Nat.xor u_sh (Nat.sub (Nat.shiftLeft 1 P) 1))
        (Nat.shiftRight (Nat.land (Nat.shiftRight va M_top) 1048575) 4))
        (Nat.sub (Nat.shiftLeft 1 cnt) 1)) checkHit = true)
    (hscan1 : (if Nat.beq (Nat.land (Nat.land (Nat.shiftRight va M_top) 1048575) 15) 0 then
        scanTurboHits ctzFuel (Nat.add cnt 1)
          (Nat.land (shiftAnd16Flat u_sh (Nat.xor u_sh (Nat.sub (Nat.shiftLeft 1 P) 1))
            (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.shiftRight va M_top) 1048575)
              1048575) 1048575) 4))
            (Nat.sub (Nat.shiftLeft 1 cnt) 1)) checkHit
      else true) = true) :
    checkHit idx = true := by
  set h20 := Nat.land (Nat.shiftRight va M_top) 1048575
  have hh20_eq : h20 = (va / 2 ^ M_top) % 2 ^ 20 := by
    dsimp only [h20]; rw [land_m20_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
  have hh20_lt : h20 < 2 ^ 20 := by rw [hh20_eq]; exact Nat.mod_lt _ (by decide)
  have hmask_tb : ∀ w, Nat.testBit (Nat.land w (Nat.sub (Nat.shiftLeft 1 cnt) 1)) idx =
      Nat.testBit w idx := by
    intro w
    change Nat.testBit (w &&& (1 <<< cnt - 1)) idx = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true hidx_lt, Bool.and_true]
  rcases hm20 with hm0 | hm1
  · rw [← hh20_eq] at hm0
    have htb := shiftAnd16Flat_spec hidx_P rfl (testBit_match20 hm0.symm)
    exact scanTurboHits_sound _ _ _ _ idx hscan0 (by rw [hmask_tb]; exact htb)
  · rw [← hh20_eq] at hm1
    by_cases hlow0 : Nat.beq (Nat.land h20 15) 0 = true
    · rw [hlow0, ite_cond_true] at hscan1
      have hm1_mod : Nat.land (Nat.add h20 1048575) 1048575 = (h20 + 1048575) % 2 ^ 20 := by
        rw [land_m20_eq_mod, nat_add_eq]
      rw [hm1_mod] at hscan1
      have htb := shiftAnd16Flat_spec hidx_P rfl (testBit_match20 hm1.symm)
      exact scanTurboHits_sound _ _ _ _ idx hscan1 (by rw [hmask_tb]; exact htb)
    · have hlow_ne : h20 % 16 ≠ 0 := by
        intro h0
        apply hlow0
        rw [land_15_eq_mod, h0]; rfl
      have hshr_eq := pred20_shr4_eq_of_low_ne_zero hh20_lt hlow_ne
      have htb_m := testBit_match20 hm1.symm
      have htb0 : ∀ k < 16, Nat.testBit u_sh (idx + 4 + k) =
          Nat.testBit (Nat.shiftRight h20 4) k := by
        intro k hk; rw [htb_m k hk, hshr_eq]
      have htb := shiftAnd16Flat_spec hidx_P rfl htb0
      exact scanTurboHits_sound _ _ _ _ idx hscan0 (by rw [hmask_tb]; exact htb)

/-! ## Part 2: Soundness of Global Cutoffs (`CertCutoffRange3.sound`) -/

def ValidCutoffRange3 (N B lo hi : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N →
    lo < (riseStep n).1 → (riseStep n).1 ≤ hi →
    ((riseStep n).1 = N ∨ N ≤ (riseStep n).1 + fallExp n ∨
      N + 20 ≤ (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n) →
    riseSum 3 n ≤ B

private lemma mul_two_pow_div_two_pow {u l M : ℕ} (hle : l ≤ M) :
    (2 ^ l * u) / 2 ^ M = u / 2 ^ (M - l) := by
  have hsplit : 2 ^ M = 2 ^ l * 2 ^ (M - l) := by rw [← pow_add]; congr 1; omega
  rw [hsplit, Nat.mul_div_mul_left _ _ (by positivity)]

private lemma pow2_lt_cancel {x y : ℕ} (h : 2 ^ x < 2 ^ y) : x < y := by
  by_contra hge
  exact Nat.not_le_of_lt h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))

private lemma pow2_le_cancel {x y : ℕ} (h : 2 ^ x ≤ 2 ^ y) : x ≤ y := by
  by_contra hgt
  exact Nat.not_lt_of_le h (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_le hgt))

private lemma r3_large_sl {N B P n c_a : ℕ} (hNB18 : N + 18 ≤ B)
    (hn_odd : n % 2 = 1) (hn_lt : n < 2 ^ N)
    (hgeB1 : B + 1 ≤ riseSum 3 n) (hP : N + 64 ≤ P)
    (hsl_big : N + 20 ≤ (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n)
    (hca : (3 ^ (riseStep n).1 * c_a) % 2 ^ P = 1) :
    let a := (riseStep n).1
    let l := fallExp n
    let u_a := (2 ^ a * c_a) % 2 ^ P
    let v_a := u_a - 1
    n = (v_a % 2 ^ N + 2 ^ N - (2 ^ l * u_a) % 2 ^ N) % 2 ^ N ∧
      ((v_a / 2 ^ N) % 2 ^ 20 + 2 ^ 20 - ((2 ^ l * u_a) / 2 ^ N) % 2 ^ 20) % 2 ^ 20 ≤ 1 := by
  obtain ⟨_, hl1, _, hn1_odd, hn_eq, _⟩ := riseStep_algebra hn_odd
  obtain ⟨_, hd1, _, _, _, _⟩ := riseStep_algebra hn1_odd
  set a := (riseStep n).1
  have ha_le_N : a ≤ N := by
    have hle : 2 ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) ⟨_, hn_eq⟩
    have hlt : 2 ^ a < 2 ^ (N + 1) := by rw [pow_succ]; omega
    have := pow2_lt_cancel hlt
    omega
  set l := fallExp n
  set b := (riseStep (riseStep n).2).1
  set d := fallExp (riseStep n).2
  set g := (riseStep (riseStep (riseStep n).2).2).1
  set s := a + b
  set M := N + 20
  set P' := max P (s + 1)
  have hMP : M ≤ P := by omega
  have hPP' : P ≤ P' := le_max_left P (s + 1)
  have h1P' : 1 ≤ P' := by omega
  set c_a' := pureInvOdd (3 ^ a) P'
  set c_s' := pureInvOdd (3 ^ s) P'
  have hca' : (3 ^ a * c_a') % 2 ^ P' = 1 := (pureInvOdd_spec (three_pow_odd a) P' h1P').1
  have hcs' : (3 ^ s * c_s') % 2 ^ P' = 1 := (pureInvOdd_spec (three_pow_odd s) P' h1P').1
  have hua'_pos : 1 ≤ (2 ^ a * c_a') % 2 ^ P' := ua_pos_of_inv (by omega) hca'
  have hrs_eq : riseSum 3 n = a + b + g := by
    change a + (b + (g + 0)) = a + b + g; omega
  have hM_le_sl : M ≤ s + l := by omega
  have hcong := r3_extract_cong hn_odd (M := M) (P := P') (by omega) (by omega) hca' hcs' hua'_pos
  change (n + 2 ^ l * ((2 ^ a * c_a') % 2 ^ P') + 2 ^ (l + d) * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M =
    (((2 ^ a * c_a') % 2 ^ P' - 1) + 2 ^ l * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M at hcong
  have hz2 : (2 ^ (l + d) * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M = 0 :=
    two_pow_mul_inv_mod_zero (by omega) (by omega)
  have hz3' : (2 ^ l * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M = 0 :=
    two_pow_mul_inv_mod_zero (by omega) hM_le_sl
  rw [Nat.add_mod (n + 2 ^ l * ((2 ^ a * c_a') % 2 ^ P')), hz2, add_zero, Nat.mod_mod] at hcong
  rw [Nat.add_mod ((2 ^ a * c_a') % 2 ^ P' - 1), hz3', add_zero, Nat.mod_mod] at hcong
  set u_a := (2 ^ a * c_a) % 2 ^ P
  set v_a := u_a - 1
  have hua_pos : 1 ≤ u_a := ua_pos_of_inv (by omega) hca
  have h2P_ge2 : 2 ≤ 2 ^ P := by
    have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hca_eq : c_a % 2 ^ P = c_a' % 2 ^ P := by
    apply inv_odd_unique hca
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hPP'), hca']
    exact Nat.mod_eq_of_lt (by omega)
  have hua_eq : ((2 ^ a * c_a') % 2 ^ P') % 2 ^ P = u_a := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hPP')]
    dsimp only [u_a]
    rw [Nat.mul_mod (2 ^ a) c_a', ← hca_eq, ← Nat.mul_mod]
  have hdvdMP : 2 ^ M ∣ 2 ^ P := Nat.pow_dvd_pow 2 hMP
  have hua_M : ((2 ^ a * c_a') % 2 ^ P') % 2 ^ M = u_a % 2 ^ M := by
    rw [← Nat.mod_mod_of_dvd _ hdvdMP, hua_eq]
  have hva_M : (((2 ^ a * c_a') % 2 ^ P') - 1) % 2 ^ M = v_a % 2 ^ M := by
    have hva1 : v_a + 1 = u_a := by omega
    apply add_right_mod_cancel (z := 1) (Nat.one_le_pow M 2 (by decide))
    rw [Nat.sub_add_cancel hua'_pos, hva1, hua_M]
  have hcong2 : (n + 2 ^ l * u_a) % 2 ^ (N + 20) = v_a % 2 ^ (N + 20) := by
    change (n + 2 ^ l * u_a) % 2 ^ M = v_a % 2 ^ M
    rw [Nat.add_mod n, Nat.mul_mod (2 ^ l) u_a, ← hua_M, ← Nat.mul_mod, ← Nat.add_mod,
      hcong, hva_M]
  exact window_borrow_r2 hn_lt hcong2

private lemma checkCutoffsR3Loop_sound {ctzFuel N B P twoN maskN maskP : ℕ}
    (h8N : 8 ≤ N) (hNB18 : N + 18 ≤ B) (hP : P = N + 64)
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1) :
    ∀ (cnt a c : ℕ), a ≤ N → (3 ^ a * c) % 2 ^ P = 1 →
      checkCutoffsR3Loop ctzFuel N B twoN maskN maskP cnt a c = true →
      ValidCutoffRange3 N B (a - cnt) a
  | 0, a, _, _, _, _ => by
    intro n _ _ hlo hhi _; omega
  | cnt + 1, a, c, haN, hinv, hloop => by
    dsimp only [checkCutoffsR3Loop] at hloop
    simp only [bindB_eq, Bool.and_eq_true] at hloop
    obtain ⟨hcur, hrec⟩ := hloop
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · intro n _ _ hlo hhi _; omega
    · have hc_next : (3 ^ (Nat.sub a 1) * Nat.land (Nat.mul 3 c) maskP) % 2 ^ P = 1 := by
        rw [hmaskP, land_mask_eq_mod, nat_mul_eq, nat_sub_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have : 3 ^ (a - 1) * (3 * c) = 3 ^ a * c := by
          conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
          ring
        rw [this, hinv]
      have ih := checkCutoffsR3Loop_sound h8N hNB18 hP htwoN hmaskN hmaskP
        cnt (Nat.sub a 1) _ (by rw [nat_sub_eq]; omega) hc_next hrec
      intro n hn_odd hn_lt hlo hhi hcases
      set an := (riseStep n).1
      rcases (by omega : an ≤ a - 1 ∨ an = a) with hle_prev | han_eq
      · exact ih n hn_odd hn_lt (by rw [nat_sub_eq]; omega) (by rw [nat_sub_eq]; exact hle_prev) hcases
      · subst a
        by_contra hgt_B
        have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt_B
        have ha0_f : Nat.beq an 0 = false :=
          Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
        rw [ha0_f, ite_cond_false] at hcur
        by_cases ha_eq_N : an = N
        · rw [ha_eq_N, Nat.beq_refl, ite_cond_true, htwoN] at hcur
          obtain ⟨_, _, _, _, hn_eq, _⟩ := riseStep_algebra hn_odd
          have hdvd : 2 ^ N ∣ (n + 1) := ⟨(n + 1) / 2 ^ N, by rw [← ha_eq_N]; exact hn_eq⟩
          have hle2N : 2 ^ N ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
          have hn_val : n = Nat.sub (2 ^ N) 1 := by rw [nat_sub_eq]; omega
          rw [← hn_val] at hcur
          exact hgt_B (replayR3_sound 3 B n hcur)
        · have ha_lt_N : an < N := by omega
          have haN_f : Nat.beq an N = false :=
            Bool.eq_false_iff.mpr fun h => ha_eq_N (Nat.eq_of_beq_eq_true h)
          rw [haN_f, ite_cond_false] at hcur
          simp only [Bool.and_eq_true] at hcur
          obtain ⟨hua1, hrep_vaN, hls_branch⟩ := hcur
          set ua := Nat.land (Nat.shiftLeft c an) maskP
          set va := Nat.sub ua 1
          set vaN := Nat.land va maskN
          set uaN := Nat.land ua maskN
          have hua_eq : ua = (2 ^ an * c) % 2 ^ P := by
            dsimp only [ua]; rw [hmaskP, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm]
          have hva_eq : va = ua - 1 := rfl
          have hvaN_eq : vaN = va % 2 ^ N := by dsimp only [vaN]; rw [hmaskN, land_mask_eq_mod]
          have hrep_of_al : N ≤ an + fallExp n → n = vaN → replayR3 3 B n = true := by
            intro hal_n hn_eq_vaN
            rw [← hn_eq_vaN] at hrep_vaN
            rcases Bool.or_eq_true_iff.mp hrep_vaN with hpre | hrep
            · exfalso
              obtain ⟨ha16_b, hne_b⟩ := Bool.and_eq_true_iff.mp hpre
              have ha16 : an + 16 ≤ N := by
                rw [nat_add_eq] at ha16_b; exact Nat.le_of_ble_eq_true ha16_b
              have hl16 : 16 ≤ fallExp n := by omega
              obtain ⟨_, _, _, _, _, hstep_eq⟩ := riseStep_algebra hn_odd
              have hq16 : ((n + 1) / 2 ^ an) % 2 ^ 16 = c % 2 ^ 16 := by
                apply inv_odd_unique (m := 3 ^ an)
                · obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 2 hl16
                  have h1 : 3 ^ an * ((n + 1) / 2 ^ an) = 1 + 2 ^ 16 * (m * (riseStep n).2) := by
                    calc 3 ^ an * ((n + 1) / 2 ^ an) = 2 ^ fallExp n * (riseStep n).2 + 1 := hstep_eq.symm
                      _ = 1 + (2 ^ 16 * m) * (riseStep n).2 := by rw [hm]; ring
                      _ = 1 + 2 ^ 16 * (m * (riseStep n).2) := by ring
                  rw [h1, Nat.add_mul_mod_self_left]; rfl
                · have h16P : 16 ≤ P := by omega
                  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h16P), hinv]
              have hbeq_t : Nat.beq (Nat.land (Nat.shiftRight (Nat.add n 1) an) 65535)
                  (Nat.land c 65535) = true := by
                apply Nat.beq_eq.mpr
                rw [land_m16_eq_mod, land_m16_eq_mod, nat_shr_eq, nat_add_eq,
                  Nat.shiftRight_eq_div_pow, hq16]
              rw [hbeq_t] at hne_b
              cases hne_b
            · exact hrep
          rcases hcases with h_aN | h_al | h_bs
          · exact ha_eq_N h_aN
          · have hn_va := r3_large_al (by omega) hn_odd hn_lt hgeB1 (by omega) (by omega) h_al hinv
            rw [← hua_eq, ← hva_eq, ← hvaN_eq] at hn_va
            exact hgt_B (replayR3_sound 3 B n (hrep_of_al h_al hn_va))
          · by_cases hal_ge : N ≤ an + fallExp n
            · have hn_va := r3_large_al (by omega) hn_odd hn_lt hgeB1 (by omega) (by omega) hal_ge hinv
              rw [← hua_eq, ← hva_eq, ← hvaN_eq] at hn_va
              exact hgt_B (replayR3_sound 3 B n (hrep_of_al hal_ge hn_va))
            · obtain ⟨_, hl1, _, hn1_odd, hn0_eq, hstep0_eq⟩ := riseStep_algebra hn_odd
              obtain ⟨_, _, _, _, hn1_eq, _⟩ := riseStep_algebra hn1_odd
              set l := fallExp n
              have ha13_le : 13 ≤ an := by
                by_contra hlt13
                have ha12 : an ≤ 12 := by omega
                have h3a : 3 ^ an ≤ 531441 :=
                  le_trans (Nat.pow_le_pow_right (by decide) ha12) (by decide : 3 ^ 12 ≤ 531441)
                set n1 := (riseStep n).2
                set b := (riseStep n1).1
                have h2b_le : 2 ^ b ≤ n1 + 1 := Nat.le_of_dvd (by omega) ⟨_, hn1_eq⟩
                have hmul1 : 2 ^ an * (2 ^ l * n1 + 1) ≤ 3 ^ an * 2 ^ N := by
                  calc 2 ^ an * (2 ^ l * n1 + 1) = 2 ^ an * (3 ^ an * ((n + 1) / 2 ^ an)) := by rw [hstep0_eq]
                    _ = 3 ^ an * (2 ^ an * ((n + 1) / 2 ^ an)) := by ring
                    _ = 3 ^ an * (n + 1) := by rw [← hn0_eq]
                    _ ≤ 3 ^ an * 2 ^ N := Nat.mul_le_mul_left _ hn_lt
                have hal_pow : 2 ^ (an + l) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
                have hab_pow : 2 ^ N * 1048576 ≤ 2 ^ (an + b + l) := by
                  calc 2 ^ N * 1048576 = 2 ^ (N + 20) := by rw [pow_add]; rfl
                    _ ≤ 2 ^ (an + b + l) := Nat.pow_le_pow_right (by decide) h_bs
                have hchain : 2 ^ (an + b + l) < 531442 * 2 ^ N := by
                  calc 2 ^ (an + b + l) = 2 ^ (an + l) * 2 ^ b := by
                        rw [show an + b + l = (an + l) + b by omega, pow_add]
                    _ ≤ 2 ^ (an + l) * (n1 + 1) := Nat.mul_le_mul_left _ h2b_le
                    _ = 2 ^ an * (2 ^ l * n1) + 2 ^ (an + l) := by rw [pow_add]; ring
                    _ < 2 ^ an * (2 ^ l * n1 + 1) + 2 ^ (an + l) := by
                        have : 0 < 2 ^ an := by positivity
                        linarith
                    _ ≤ 3 ^ an * 2 ^ N + 2 ^ N := Nat.add_le_add hmul1 hal_pow
                    _ ≤ 531441 * 2 ^ N + 2 ^ N := Nat.add_le_add_right (Nat.mul_le_mul_right _ h3a) _
                    _ = 531442 * 2 ^ N := by ring
                have h2N_pos : 0 < 2 ^ N := by positivity
                nlinarith
              have ha2_le : an + 2 ≤ N := by omega
              have ha_cond : Nat.ble 13 an = true ∧ Nat.ble (Nat.add an 2) N = true :=
                ⟨Nat.ble_eq_true_of_le ha13_le, by rw [nat_add_eq]; exact Nat.ble_eq_true_of_le ha2_le⟩
              rw [if_pos ha_cond] at hls_branch
              simp only [Bool.and_eq_true] at hls_branch
              obtain ⟨hscan0, hscan1⟩ := hls_branch
              obtain ⟨hn_cand, hbor_20⟩ :=
                r3_large_sl hNB18 hn_odd hn_lt hgeB1 (by omega) h_bs hinv
              rw [← hua_eq, ← hva_eq] at hn_cand hbor_20
              set l_top := Nat.sub (Nat.sub N an) 1
              set idx := l_top - l
              have hl_top_eq : l_top = N - an - 1 := rfl
              have hidx_lt : idx < l_top := by omega
              have hm20_raw := borrow20_of_borrowW (le_rfl : 20 ≤ 20) hbor_20
              set u_sh := Nat.shiftRight ua (Nat.add an 1)
              have hush_div : u_sh / 2 ^ idx = (2 ^ l * ua) / 2 ^ N := by
                dsimp only [u_sh]
                rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
                  mul_two_pow_div_two_pow (by omega : l ≤ N)]
                congr 2; change (an + 1) + (N - an - 1 - l) = N - l; omega
              rw [← hush_div] at hm20_raw
              have hm20_symm :
                  (va / 2 ^ N) % 2 ^ 20 = (u_sh / 2 ^ idx) % 2 ^ 20 ∨
                  ((va / 2 ^ N) % 2 ^ 20 + 1048575) % 2 ^ 20 = (u_sh / 2 ^ idx) % 2 ^ 20 := by
                rcases hm20_raw with h1 | h2
                · exact Or.inl h1.symm
                · exact Or.inr h2.symm
              rw [hmaskP] at hscan0 hscan1
              have hhit := shiftAnd16_detect_hit (P := P) hidx_lt (by omega) hm20_symm hscan0 hscan1
              unfold checkHitLargeS_R3 at hhit
              have hidx_ble : Nat.ble idx (Nat.sub l_top 1) = true :=
                Nat.ble_eq_true_of_le (by change idx ≤ l_top - 1; omega)
              rw [hidx_ble, ite_cond_true, bindB_eq, bindB_eq] at hhit
              have hl_rec : Nat.sub l_top idx = l := by change l_top - (l_top - l) = l; omega
              rw [hl_rec] at hhit
              have hcand_eq :
                  Nat.land (Nat.sub (Nat.add vaN twoN) (Nat.land (Nat.shiftLeft uaN l) maskN)) maskN = n := by
                rw [hmaskN, land_mask_eq_mod, land_mask_eq_mod, hvaN_eq, htwoN,
                  nat_sub_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]
                have hua_l : (uaN * 2 ^ l) % 2 ^ N = (2 ^ l * ua) % 2 ^ N := by
                  dsimp only [uaN]; rw [hmaskN, land_mask_eq_mod, mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                rw [hua_l, ← hn_cand]
              rw [hcand_eq] at hhit
              exact hgt_B (replayR3_sound 3 B n hhit)

theorem checkCutoffsR3Range_sound {N B lo hi : ℕ}
    (h : checkCutoffsR3Range N B lo hi = true) :
    ValidCutoffRange3 N B lo hi := by
  unfold checkCutoffsR3Range at h
  simp only [bindB_eq, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h8N, hNB18, hlo_hi, hhi_N, hinv_beq, hloop⟩
  have h8N' := Nat.le_of_ble_eq_true h8N
  have hNB18' : N + 18 ≤ B := Nat.le_of_ble_eq_true hNB18
  have hlo_hi' := Nat.le_of_ble_eq_true hlo_hi
  have hhi_N' := Nat.le_of_ble_eq_true hhi_N
  have hinv := powModAux_inv_cert (P := Nat.add N 64) rfl hinv_beq
  have hres := checkCutoffsR3Loop_sound h8N' hNB18' rfl (shl_one_eq_pow N) rfl rfl
    (Nat.sub hi lo) hi _ hhi_N' hinv hloop
  rwa [show hi - Nat.sub hi lo = lo by change hi - (hi - lo) = lo; omega] at hres

private lemma CertCutoffRange3.nb18 {N B lo hi : ℕ} (h : CertCutoffRange3 N B lo hi) :
    N + 18 ≤ B := by
  induction h with
  | leaf hchk =>
    unfold checkCutoffsR3Range at hchk
    simp only [bindB_eq, Bool.and_eq_true, and_assoc] at hchk
    exact Nat.le_of_ble_eq_true hchk.2.1
  | join _ _ ih1 _ => exact ih1

theorem CertCutoffRange3.sound {N B lo hi : ℕ} (h : CertCutoffRange3 N B lo hi) :
    ValidCutoffRange3 N B lo hi := by
  induction h with
  | leaf hchk => exact checkCutoffsR3Range_sound hchk
  | @join lo mid hi _ _ ih1 ih2 =>
    intro n ho hN hlo hhi hc
    by_cases hm : (riseStep n).1 ≤ mid
    · exact ih1 n ho hN hlo hm hc
    · exact ih2 n ho hN (by omega) hhi hc

/-! ## Part 3: Backward Un-shifting `restoreR3_sound` and Forward Shift `moveR3_spec` -/

lemma restoreR3_sound {ctzFuel N B : ℕ} :
    ∀ {T t_sh z n : ℕ},
      restoreR3 ctzFuel (2 ^ N) B T z = true →
      n < 2 ^ N → t_sh ≤ T → 2 ^ t_sh ∣ (n + 1) →
      z + 1 = 3 ^ t_sh * ((n + 1) / 2 ^ t_sh) →
      riseSum 3 n ≤ B
  | T, 0, z, n, hrest, hn_lt, _, _, hz_eq => by
    simp only [pow_zero, one_mul, Nat.div_one] at hz_eq
    have hzn : z = n := by omega
    subst hzn
    have hval : validStartR3 ctzFuel (2 ^ N) B z = true := by
      cases T with
      | zero => exact hrest
      | succ T' => exact (Bool.and_eq_true_iff.mp hrest).1
    unfold validStartR3 at hval
    have hble_f : Nat.ble (2 ^ N) z = false :=
      Bool.eq_false_iff.mpr fun hh => Nat.not_le_of_lt hn_lt (Nat.le_of_ble_eq_true hh)
    rw [hble_f, Bool.false_or] at hval
    exact replayR3_sound 3 B z hval
  | 0, _ + 1, _, _, _, _, ht, _, _ => by omega
  | T' + 1, k + 1, z, n, hrest, hn_lt, ht, hdvd, hz_eq => by
    unfold restoreR3 at hrest
    obtain ⟨_, hbr⟩ := Bool.and_eq_true_iff.mp hrest
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0; simp [show m = 0 by omega] at hm
    have hdiv_k1 : (n + 1) / 2 ^ (k + 1) = m := by
      rw [hm]; exact Nat.mul_div_cancel_left m (by positivity)
    have hdvd_k : 2 ^ k ∣ (n + 1) :=
      dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ k)) ⟨m, hm⟩
    have hdiv_k : (n + 1) / 2 ^ k = 2 * m := by
      rw [hm, pow_succ, mul_assoc]; exact Nat.mul_div_cancel_left (2 * m) (by positivity)
    have hz3 : Nat.add z 1 = 3 * (3 ^ k * m) := by
      change z + 1 = _; rw [hz_eq, hdiv_k1, pow_succ]; ring
    have hmod3 : Nat.mod (Nat.add z 1) 3 = 0 := by
      change (z + 1) % 3 = 0; rw [show z + 1 = Nat.add z 1 from rfl, hz3]; omega
    rw [hmod3] at hbr
    have hnot_true : (!Nat.beq 0 0) = false := rfl
    rw [hnot_true, Bool.false_or] at hbr
    have hback_eq : backR3 z + 1 = 3 ^ k * ((n + 1) / 2 ^ k) := by
      unfold backR3
      change 2 * ((z + 1) / 3) - 1 + 1 = _
      have hq : (z + 1) / 3 = 3 ^ k * m := by
        rw [show z + 1 = Nat.add z 1 from rfl, hz3, Nat.mul_div_cancel_left _ (by decide)]
      have hq_pos : 1 ≤ 3 ^ k * m := Nat.mul_pos (by positivity) hm_pos
      rw [hq, hdiv_k]
      have : 2 * (3 ^ k * m) ≥ 1 := by omega
      rw [Nat.sub_add_cancel this]; ring
    exact restoreR3_sound hbr hn_lt (by omega) hdvd_k hback_eq

lemma moveR3_spec {N B T G t_sh n : ℕ}
    (hn_odd : n % 2 = 1) (hn_lt : n < 2 ^ N)
    (ha_lt : (riseStep n).1 < N) (hgeB1 : B + 1 ≤ riseSum 3 n)
    (ht_lt : t_sh < (riseStep n).1) (ht_le : t_sh ≤ T)
    (h3T : 3 ^ T ≤ 2 ^ (T + G)) :
    let n' := 3 ^ t_sh * ((n + 1) / 2 ^ t_sh) - 1
    2 ^ t_sh ∣ (n + 1) ∧
    n' + 1 = 3 ^ t_sh * ((n + 1) / 2 ^ t_sh) ∧
    n' % 2 = 1 ∧
    n' < 2 ^ (N + G) ∧
    (riseStep n').1 = (riseStep n).1 - t_sh ∧
    fallExp n' = fallExp n ∧
    (riseStep n').2 = (riseStep n).2 ∧
    B - T + 1 ≤ riseSum 3 n' := by
  obtain ⟨ha1, hl1, hm1_odd, hn1_odd, hn_eq, hp1⟩ := riseStep_algebra hn_odd
  set a := (riseStep n).1
  set m₁ := (n + 1) / 2 ^ a
  set A := a - t_sh
  have hA1 : 1 ≤ A := by omega
  have ha_split : 2 ^ a = 2 ^ t_sh * 2 ^ A := by rw [← pow_add]; congr 1; omega
  have hdvd_t : 2 ^ t_sh ∣ (n + 1) := ⟨2 ^ A * m₁, by rw [hn_eq, ha_split, mul_assoc]⟩
  have hdiv_t : (n + 1) / 2 ^ t_sh = 2 ^ A * m₁ := by
    rw [hn_eq, ha_split, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  set n' := 3 ^ t_sh * ((n + 1) / 2 ^ t_sh) - 1
  have hm1_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm1_odd
  have h2A_even : (2 ^ A) % 2 = 0 := by
    rw [show A = (A - 1) + 1 by omega, pow_succ]; omega
  have hprod_ge2 : 2 ≤ 3 ^ t_sh * (2 ^ A * m₁) := by
    have h2A_ge2 : 2 ≤ 2 ^ A := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hA1
    have h3_pos : 1 ≤ 3 ^ t_sh := Nat.one_le_pow t_sh 3 (by decide)
    calc 2 = 1 * (2 * 1) := rfl
      _ ≤ 3 ^ t_sh * (2 ^ A * m₁) := Nat.mul_le_mul h3_pos (Nat.mul_le_mul h2A_ge2 hm1_pos)
  have hn'1_eq : n' + 1 = 3 ^ t_sh * ((n + 1) / 2 ^ t_sh) := by
    dsimp only [n']; rw [hdiv_t]; omega
  have hn'_odd : n' % 2 = 1 := by
    have hev : (n' + 1) % 2 = 0 := by
      rw [hn'1_eq, hdiv_t, show 3 ^ t_sh * (2 ^ A * m₁) = 2 ^ A * (3 ^ t_sh * m₁) by ring,
        Nat.mul_mod, h2A_even, zero_mul, Nat.zero_mod]
    omega
  have hn1_lt_2N : n + 1 < 2 ^ N := by
    by_contra hge
    have heq2N : n + 1 = 2 ^ N := by omega
    have hN_le_a : N ≤ a := le_ctz_of_two_pow_dvd (by omega) ⟨1, by omega⟩
    omega
  have h3t_le : 3 ^ t_sh ≤ 2 ^ (t_sh + G) := by
    have hmul : 3 ^ t_sh * 2 ^ (T - t_sh) ≤ 2 ^ (t_sh + G) * 2 ^ (T - t_sh) := by
      calc 3 ^ t_sh * 2 ^ (T - t_sh)
          ≤ 3 ^ t_sh * 3 ^ (T - t_sh) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 3 ^ T := by rw [← pow_add, show t_sh + (T - t_sh) = T by omega]
        _ ≤ 2 ^ (T + G) := h3T
        _ = 2 ^ (t_sh + G) * 2 ^ (T - t_sh) := by rw [← pow_add]; congr 1; omega
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hdiv_lt : (n + 1) / 2 ^ t_sh < 2 ^ (N - t_sh) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add, show N - t_sh + t_sh = N by omega]; exact hn1_lt_2N
  have hn'_lt : n' < 2 ^ (N + G) := by
    have hle1 : n' + 1 < 2 ^ (t_sh + G) * 2 ^ (N - t_sh) := by
      rw [hn'1_eq]
      calc 3 ^ t_sh * ((n + 1) / 2 ^ t_sh)
          ≤ 2 ^ (t_sh + G) * ((n + 1) / 2 ^ t_sh) := Nat.mul_le_mul_right _ h3t_le
        _ < 2 ^ (t_sh + G) * 2 ^ (N - t_sh) := Nat.mul_lt_mul_of_pos_left hdiv_lt (by positivity)
    rw [← pow_add, show t_sh + G + (N - t_sh) = N + G by omega] at hle1
    omega
  have hodd_q' : (3 ^ t_sh * m₁) % 2 = 1 := by
    rw [Nat.mul_mod, three_pow_odd, hm1_odd]
  have hmul_q' : 2 ^ A * (3 ^ t_sh * m₁) = n' + 1 := by
    rw [hn'1_eq, hdiv_t]; ring
  obtain ⟨hctz_n', hdiv_n'⟩ := ctz_unique hodd_q' hmul_q'
  have hpeak_eq : 3 ^ A * ((n' + 1) / 2 ^ A) - 1 = 3 ^ a * m₁ - 1 := by
    rw [hdiv_n', ← mul_assoc, ← pow_add, show A + t_sh = a by omega]
  have hrs_n' : riseStep n' = (A, (riseStep n).2) := by
    unfold riseStep
    dsimp only
    rw [hctz_n', hpeak_eq]
    rfl
  have hfe_n' : fallExp n' = fallExp n := by
    unfold fallExp
    dsimp only
    rw [hctz_n', hpeak_eq]
    rfl
  have hsum_n' : B - T + 1 ≤ riseSum 3 n' := by
    change B + 1 ≤ a + ((riseStep (riseStep n).2).1 + ((riseStep (riseStep (riseStep n).2).2).1 + 0)) at hgeB1
    change B - T + 1 ≤ (riseStep n').1 + ((riseStep (riseStep n').2).1 +
      ((riseStep (riseStep (riseStep n').2).2).1 + 0))
    rw [hrs_n']
    dsimp only
    omega
  exact ⟨hdvd_t, hn'1_eq, hn'_odd, hn'_lt, by rw [hrs_n'], hfe_n', by rw [hrs_n'], hsum_n'⟩

/-! ## Part 4: Bloom-Handshake Bin Lemma & Pass R Soundness (`CertSideR3.sound`) -/

private lemma bin_handshake {tL tR : ℕ} (hle1 : tR ≤ tL + 1) (hle2 : tL ≤ tR + 2) :
    Nat.shiftRight tL 2 = Nat.shiftRight (Nat.sub tR 1) 2 ∨
      Nat.shiftRight tL 2 = Nat.shiftRight (Nat.add tR 2) 2 := by
  simp only [nat_shr_eq, nat_sub_eq, nat_add_eq, Nat.shiftRight_eq_div_pow]
  change tL / 4 = (tR - 1) / 4 ∨ tL / 4 = (tR + 2) / 4
  omega

private lemma word62_mod_r3 {z j w : ℕ} (h : j + w ≤ 62) :
    ((z % 2 ^ 62) >>> j) % 2 ^ w = (z >>> j) % 2 ^ w := by
  have hd : 2 ^ j * 2 ^ w ∣ 2 ^ 62 := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 h
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z,
    Nat.mod_mod_of_dvd _ hd]

private lemma beq_land_one_zero_eq (x : ℕ) :
    Nat.beq (Nat.land x 1) 0 = !Nat.beq (Nat.land x 1) 1 := by
  rw [land_one_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private lemma beq_invDil_eq_not_dilTest (pt : R3Table) (idx : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight pt.invDil idx) 1) 1 = !pt.dilTest idx := by
  unfold R3Table.dilTest dilBitZero
  rw [beq_land_one_zero_eq, Bool.not_not]

private lemma inactiveRaw_eq_not_activeRaw (invDil invPres presMask dilMask r' bin : ℕ) :
    inactiveRaw invDil invPres presMask dilMask r' bin = !activeRaw invDil invPres presMask dilMask r' bin := by
  unfold inactiveRaw activeRaw presBitZero dilBitZero
  simp only [valB_eq, beq_land_one_zero_eq]
  cases Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight bin r') dilMask)) 1) 1 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight invDil
      (Nat.land (Nat.add (Nat.land (Nat.shiftRight bin r') dilMask) dilMask) dilMask)) 1) 1 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H1 bin presMask)) 1) 1 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H2 bin presMask)) 1) 1 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H3 bin presMask)) 1) 1 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H4 bin presMask)) 1) 1 <;>
    rfl

private lemma land_one_step {a b : ℕ} (hb : b ≤ 1) :
    Nat.land a b ≤ 1 ∧ (Nat.land a b = 1 → Nat.beq (Nat.land a 1) 1 = true ∧ b = 1) := by
  have hle : Nat.land a b ≤ b := Nat.and_le_right
  refine ⟨le_trans hle hb, fun h1 => ?_⟩
  have hb1 : b = 1 := by omega
  subst hb1
  exact ⟨Nat.beq_eq.mpr h1, rfl⟩

attribute [local irreducible] presBitZero R3Table.dilTest

private lemma div_sum_2guard {p X V : ℕ} (hp2 : 2 ≤ p) :
    let Q := (X / p + V / p) / 4
    ((X + V) / (4 * p) = Q ∨ (X + V) / (4 * p) = Q + 1) ∧
    ((X + V + 3) / (4 * p) = Q ∨ (X + V + 3) / (4 * p) = Q + 1) := by
  dsimp only
  set qx := X / p
  set rx := X % p
  set qv := V / p
  set rv := V % p
  have hrx : rx < p := Nat.mod_lt X (by omega)
  have hrv : rv < p := Nat.mod_lt V (by omega)
  have hX : X = p * qx + rx := (Nat.div_add_mod X p).symm
  have hV : V = p * qv + rv := (Nat.div_add_mod V p).symm
  set Q := (qx + qv) / 4
  set R := (qx + qv) % 4
  have hR : R < 4 := Nat.mod_lt (qx + qv) (by decide)
  have hQ : qx + qv = 4 * Q + R := (Nat.div_add_mod (qx + qv) 4).symm
  have hXV : X + V = (p * R + rx + rv) + Q * (4 * p) := by
    calc X + V = p * (qx + qv) + (rx + rv) := by linarith
      _ = p * (4 * Q + R) + (rx + rv) := by rw [hQ]
      _ = (p * R + rx + rv) + Q * (4 * p) := by ring
  have hd1 : (X + V) / (4 * p) = Q + (p * R + rx + rv) / (4 * p) := by
    rw [hXV, Nat.add_mul_div_right _ _ (by omega), add_comm]
  have hd2 : (X + V + 3) / (4 * p) = Q + (p * R + rx + rv + 3) / (4 * p) := by
    rw [show X + V + 3 = (p * R + rx + rv + 3) + Q * (4 * p) by linarith,
      Nat.add_mul_div_right _ _ (by omega), add_comm]
  have hq1 : (p * R + rx + rv) / (4 * p) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  have hq2 : (p * R + rx + rv + 3) / (4 * p) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  constructor
  · rw [hd1]
    match (p * R + rx + rv) / (4 * p), hq1 with
    | 0, _ => exact Or.inl (Nat.add_zero Q)
    | 1, _ => exact Or.inr rfl
  · rw [hd2]
    match (p * R + rx + rv + 3) / (4 * p), hq2 with
    | 0, _ => exact Or.inl (Nat.add_zero Q)
    | 1, _ => exact Or.inr rfl

private lemma dil_reject_checkKeyR {pt : R3Table}
    {dilMask r' width W maskW v_sub v_top2 wg wf s d : ℕ}
    (h4D : 4 ≤ pt.dilBits) (hDW : pt.dilBits + 3 ≤ width)
    (hsh : pt.dilShift = width - pt.dilBits)
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hdil1 : pt.dilTest dilMask = true)
    (hdil2 : pt.dilTest (Nat.sub dilMask 1) = true)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hv1 : 1 ≤ v_sub) (hvW : v_sub ≤ W)
    (hv_top2 : v_top2 = Nat.shiftRight (Nat.sub (Nat.add v_sub W) 1) r')
    (hwg : wg = wf >>> r')
    (hno : pt.dilTest (Nat.land (Nat.shiftRight (Nat.add wg v_top2) 2) dilMask) = false) :
    checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
      (Nat.land (Nat.add (Nat.land wf maskW) v_sub) maskW) s d = true := by
  set D := pt.dilBits
  set M := 2 ^ D
  set p := 2 ^ r'
  have hr'1 : 1 ≤ r' := by rw [hr', nat_sub_eq]; omega
  have hp2 : 2 ≤ p := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r' := Nat.pow_le_pow_right (by decide) hr'1
  have hM16 : 16 ≤ M := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) h4D
  have hW_split : W = (4 * p) * M := by
    have hw_eq : width = 2 + r' + D := by rw [hr', nat_sub_eq]; omega
    rw [hW, hw_eq, pow_add, pow_add]
    rfl
  set X := wf % W
  have hX_lt : X < W := Nat.mod_lt _ (by omega)
  set V := v_sub + W - 1
  set Q := (X / p + V / p) / 4
  have hidx_eq : Nat.land (Nat.shiftRight (Nat.add wg v_top2) 2) dilMask = Q % M := by
    rw [hdilMask, land_mask_eq_mod, nat_shr_eq, nat_add_eq, Nat.shiftRight_eq_div_pow,
      hv_top2, nat_shr_eq, nat_sub_eq, nat_add_eq, Nat.shiftRight_eq_div_pow, hwg,
      Nat.shiftRight_eq_div_pow]
    change ((wf / p + V / p) / 4) % M = ((X / p + V / p) / 4) % M
    have hXp : X / p = (wf / p) % (4 * M) := by
      dsimp only [X]
      rw [show W = p * (4 * M) by linarith [hW_split],
        ← div_mod_eq_mod_mul_div wf p (4 * M) (by omega) (by omega)]
    rw [hXp]
    have hwf_dm : wf / p = (wf / p) % (4 * M) + 4 * (M * ((wf / p) / (4 * M))) := by
      have h := (Nat.div_add_mod (wf / p) (4 * M)).symm
      linarith
    conv_lhs => rw [hwf_dm]
    rw [show (wf / p) % (4 * M) + 4 * (M * ((wf / p) / (4 * M))) + V / p =
        ((wf / p) % (4 * M) + V / p) + (M * ((wf / p) / (4 * M))) * 4 by ring,
      Nat.add_mul_div_right _ _ (by decide), Nat.add_mul_mod_self_left]
  rw [hidx_eq] at hno
  obtain ⟨hQ1, hQ2⟩ := div_sum_2guard (X := X) (V := V) hp2
  set kR := Nat.land (Nat.add (Nat.land wf maskW) v_sub) maskW
  have hkR_eq : kR = (X + v_sub) % W := by
    dsimp only [kR, X]; rw [hmaskW, land_mask_eq_mod, land_mask_eq_mod, ← hW, nat_add_eq]
  have hkR_ne0 : kR ≠ 0 := by
    intro hk0
    have hsumW : X + v_sub = W := by
      have hdm : W * ((X + v_sub) / W) + (X + v_sub) % W = X + v_sub :=
        Nat.div_add_mod (X + v_sub) W
      rw [← hkR_eq, hk0, add_zero] at hdm
      have hlt2 : (X + v_sub) / W < 2 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      match (X + v_sub) / W, hdm, hlt2 with
      | 0, hdm0, _ => rw [mul_zero] at hdm0; omega
      | 1, hdm1, _ => rw [mul_one] at hdm1; exact hdm1.symm
    have hXV_eq : X + V = (4 * p - 1) + (2 * M - 1) * (4 * p) := by
      dsimp only [V]
      have h1 : X + (v_sub + W - 1) = (X + v_sub) + W - 1 := by omega
      have h2M : 4 * p * M + 4 * p * M = 4 * p + (2 * M - 1) * (4 * p) := by
        have hm1 : (2 * M - 1) + 1 = 2 * M := by omega
        calc 4 * p * M + 4 * p * M = (2 * M) * (4 * p) := by ring
          _ = ((2 * M - 1) + 1) * (4 * p) := by rw [hm1]
          _ = 4 * p + (2 * M - 1) * (4 * p) := by ring
      rw [h1, hsumW, hW_split, h2M]
      omega
    have hdiv_hi : (X + V) / (4 * p) = 2 * M - 1 := by
      rw [hXV_eq, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega : 4 * p - 1 < 4 * p), zero_add]
    rw [hdiv_hi] at hQ1
    have hdM1 : dilMask = M - 1 := by
      rw [hdilMask, shl_one_eq_pow, nat_sub_eq]
    rcases hQ1 with h1 | h2
    · change 2 * M - 1 = Q at h1
      have hmod : Q % M = dilMask := by
        rw [← h1, hdM1, show 2 * M - 1 = (M - 1) + M * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hno; rw [hdil1] at hno; cases hno
    · change 2 * M - 1 = Q + 1 at h2
      have hmod : Q % M = Nat.sub dilMask 1 := by
        have hQeq : Q = (M - 2) + M * 1 := by omega
        rw [hQeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), nat_sub_eq, hdM1]
        omega
      rw [hmod] at hno; rw [hdil2] at hno; cases hno
  have hk0_b : Nat.beq kR 0 = false :=
    Bool.eq_false_iff.mpr fun h => hkR_ne0 (Nat.eq_of_beq_eq_true h)
  have hkR_pos : 1 ≤ kR := Nat.pos_of_ne_zero hkR_ne0
  have hact_false : ∀ (bin z : ℕ),
      bin = z / 4 →
      ((z / (4 * p)) % M = Q % M ∨ z / (4 * p) % M = (Q + 1) % M) →
      activeRaw pt.invDil pt.invPres pt.presMask dilMask r' bin = false := by
    intro bin z hbin hmod_cases
    unfold activeRaw
    simp only [valB_eq]
    have hdil_eq : ∀ u, dilBitZero pt.invDil u = pt.dilTest u := by
      intro u; unfold R3Table.dilTest; rfl
    rw [hdil_eq, hdil_eq]
    have htop : Nat.land (Nat.shiftRight bin r') dilMask = (z / (4 * p)) % M := by
      rw [hdilMask, land_mask_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow, hbin,
        Nat.div_div_eq_div_mul]
    rw [htop]
    rcases hmod_cases with hm0 | hm1
    · simp only [hm0, hno, Bool.false_and]
    · rw [hm1]
      have hprev : Nat.land (Nat.add ((Q + 1) % M) dilMask) dilMask = Q % M := by
        rw [hdilMask, land_mask_eq_mod, nat_add_eq, shl_one_eq_pow, nat_sub_eq]
        change ((Q + 1) % M + (M - 1)) % M = Q % M
        rw [Nat.mod_add_mod, show Q + 1 + (M - 1) = Q + M * 1 by omega,
          Nat.add_mul_mod_self_left]
      simp only [hprev, hno, Bool.false_and, Bool.and_false]
  set q0 := (X + v_sub) / W
  set qW := q0 + 1
  have hXV_decomp : X + V = (kR - 1) + (M * qW) * (4 * p) := by
    have hdm : X + v_sub = W * q0 + kR := by
      have h := (Nat.div_add_mod (X + v_sub) W).symm
      rwa [← hkR_eq] at h
    dsimp only [V, qW]
    have h1 : X + (v_sub + W - 1) = (X + v_sub) + W - 1 := by omega
    rw [h1, hdm]
    have h2 : W * q0 + kR + W - 1 = (kR - 1) + W * q0 + W := by omega
    rw [h2, hW_split]
    ring
  have hmod_b0 : ((kR - 1) / (4 * p)) % M = ((X + V) / (4 * p)) % M := by
    rw [hXV_decomp, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_left]
  have hmod_b1 : ((kR + 2) / (4 * p)) % M = ((X + V + 3) / (4 * p)) % M := by
    have hXV3 : X + V + 3 = (kR + 2) + (M * qW) * (4 * p) := by omega
    rw [hXV3, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_left]
  have hb0_f : inactiveRaw pt.invDil pt.invPres pt.presMask dilMask r' (Nat.shiftRight (Nat.sub kR 1) 2) = true := by
    rw [inactiveRaw_eq_not_activeRaw]
    have hf : activeRaw pt.invDil pt.invPres pt.presMask dilMask r' (Nat.shiftRight (Nat.sub kR 1) 2) = false := by
      apply hact_false _ (kR - 1)
      · rw [nat_shr_eq, nat_sub_eq, Nat.shiftRight_eq_div_pow]
      · rw [hmod_b0]
        rcases hQ1 with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h])
    rw [hf]; rfl
  have hb1_f : inactiveRaw pt.invDil pt.invPres pt.presMask dilMask r' (Nat.shiftRight (Nat.add kR 2) 2) = true := by
    rw [inactiveRaw_eq_not_activeRaw]
    have hf : activeRaw pt.invDil pt.invPres pt.presMask dilMask r' (Nat.shiftRight (Nat.add kR 2) 2) = false := by
      apply hact_false _ (kR + 2)
      · rw [nat_shr_eq, nat_add_eq, Nat.shiftRight_eq_div_pow]
      · rw [hmod_b1]
        rcases hQ2 with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h])
    rw [hf]; rfl
  unfold checkKeyR checkEntryR
  simp only [valB_eq, hk0_b, hb0_f, hb1_f]
  cases Nat.beq (Nat.shiftRight (Nat.add kR 2) 2) (Nat.shiftRight (Nat.sub kR 1) 2) <;> rfl

private lemma sweepR3Slot_sound {pt : R3Table}
    {dilMask r' width W maskW v_sub v_top2 start s wg wf q : ℕ}
    (h4D : 4 ≤ pt.dilBits) (hDW : pt.dilBits + 3 ≤ width)
    (hsh : pt.dilShift = width - pt.dilBits)
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hdil1 : pt.dilTest dilMask = true)
    (hdil2 : pt.dilTest (Nat.sub dilMask 1) = true)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hv1 : 1 ≤ v_sub) (hvW : v_sub ≤ W)
    (hv_top2 : v_top2 = Nat.shiftRight (Nat.sub (Nat.add v_sub W) 1) r')
    (hwg : wg = wf >>> r')
    (hok :
      (bif Nat.beq (Nat.land (Nat.shiftRight pt.invDil
          (Nat.land (Nat.shiftRight (Nat.add wg v_top2) 2) dilMask)) 1) 1
       then true
       else
         checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
           (Nat.land (Nat.add (Nat.land wf maskW) v_sub) maskW)
           s (Nat.sub start q)) = true) :
    checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
      (Nat.land (Nat.add (Nat.land wf maskW) v_sub) maskW)
      s (Nat.sub start q) = true := by
  rw [beq_invDil_eq_not_dilTest] at hok
  cases hd : pt.dilTest (Nat.land (Nat.shiftRight (Nat.add wg v_top2) 2) dilMask)
  · exact dil_reject_checkKeyR h4D hDW hsh hdilMask hdil1 hdil2 hr' hW hmaskW hv1 hvW hv_top2 hwg hd
  · rw [hd, Bool.not_true, cond_false] at hok
    exact hok

private lemma sweepR3Rem_at {pt : R3Table}
    {dilMask r' width W maskW v_sub v_top2 start s : ℕ}
    (h4D : 4 ≤ pt.dilBits) (hDW : pt.dilBits + 3 ≤ width)
    (hsh : pt.dilShift = width - pt.dilBits)
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hdil1 : pt.dilTest dilMask = true)
    (hdil2 : pt.dilTest (Nat.sub dilMask 1) = true)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hv1 : 1 ≤ v_sub) (hvW : v_sub ≤ W)
    (hv_top2 : v_top2 = Nat.shiftRight (Nat.sub (Nat.add v_sub W) 1) r') :
    ∀ (cnt wg wf q j : ℕ), j < cnt → wg = wf >>> r' →
      sweepR3Rem pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
        W maskW v_sub v_top2 start s cnt wg wf q = true →
      checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
        (Nat.land (Nat.add (Nat.land (wf >>> j) maskW) v_sub) maskW)
        s (Nat.sub start (q + j)) = true
  | 0, _, _, _, _, hj, _, _ => by omega
  | cnt + 1, wg, wf, q, 0, _, hwg, hok => by
    simp only [sweepR3Rem, valB_eq, Bool.and_eq_true] at hok
    rw [Nat.shiftRight_zero, Nat.add_zero]
    exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2 hr' hW hmaskW hv1 hvW hv_top2 hwg hok.1
  | cnt + 1, wg, wf, q, j' + 1, hj, hwg, hok => by
    simp only [sweepR3Rem, valB_eq, Bool.and_eq_true] at hok
    have hwg' : Nat.shiftRight wg 1 = (Nat.shiftRight wf 1) >>> r' := by
      rw [nat_shr_eq, nat_shr_eq, hwg, ← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm r' 1]
    have hi := sweepR3Rem_at h4D hDW hsh hdilMask hdil1 hdil2
      hr' hW hmaskW hv1 hvW hv_top2 cnt (Nat.shiftRight wg 1) (Nat.shiftRight wf 1) (Nat.add q 1)
      j' (by omega) hwg' hok.2
    have hw : (Nat.shiftRight wf 1) >>> j' = wf >>> (j' + 1) := by
      change (wf >>> 1) >>> j' = wf >>> (j' + 1)
      rw [← Nat.shiftRight_add, Nat.add_comm 1 j']
    have hq : Nat.add q 1 + j' = q + (j' + 1) := by change (q + 1) + j' = _; omega
    rwa [hw, hq] at hi

private lemma shr_comm_r' (wf r' k : ℕ) : Nat.shiftRight (wf >>> r') k = (wf >>> k) >>> r' := by
  rw [nat_shr_eq, ← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm r' k]

private lemma sweepR3Oct_at {pt : R3Table}
    {dilMask r' width W maskW v_sub v_top2 start s : ℕ}
    (h4D : 4 ≤ pt.dilBits) (hDW : pt.dilBits + 3 ≤ width)
    (hsh : pt.dilShift = width - pt.dilBits)
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hdil1 : pt.dilTest dilMask = true)
    (hdil2 : pt.dilTest (Nat.sub dilMask 1) = true)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hv1 : 1 ≤ v_sub) (hvW : v_sub ≤ W)
    (hv_top2 : v_top2 = Nat.shiftRight (Nat.sub (Nat.add v_sub W) 1) r') :
    ∀ (k wg wf q j : ℕ), j < 8 * k → wg = wf >>> r' →
      sweepR3Oct pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
        W maskW v_sub v_top2 start s k wg wf q = true →
      checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
        (Nat.land (Nat.add (Nat.land (wf >>> j) maskW) v_sub) maskW)
        s (Nat.sub start (q + j)) = true
  | 0, _, _, _, _, hj, _, _ => by omega
  | k + 1, wg, wf, q, j, hj, hwg, hok => by
    dsimp only [sweepR3Oct] at hok
    simp only [valB_eq, Bool.and_eq_true, and_assoc] at hok
    rcases hok with ⟨h0, h1, h2, h3, h4, h5, h6, h7, hrec⟩
    by_cases hj8 : j < 8
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Nat.shiftRight_zero, Nat.add_zero]
        exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2 hr' hW hmaskW hv1 hvW hv_top2 hwg h0
      · exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2
          hr' hW hmaskW hv1 hvW hv_top2 (by rw [hwg]; exact shr_comm_r' wf r' 1) h1
      · exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2
          hr' hW hmaskW hv1 hvW hv_top2 (by rw [hwg]; exact shr_comm_r' wf r' 2) h2
      · exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2
          hr' hW hmaskW hv1 hvW hv_top2 (by rw [hwg]; exact shr_comm_r' wf r' 3) h3
      · exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2
          hr' hW hmaskW hv1 hvW hv_top2 (by rw [hwg]; exact shr_comm_r' wf r' 4) h4
      · exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2
          hr' hW hmaskW hv1 hvW hv_top2 (by rw [hwg]; exact shr_comm_r' wf r' 5) h5
      · exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2
          hr' hW hmaskW hv1 hvW hv_top2 (by rw [hwg]; exact shr_comm_r' wf r' 6) h6
      · exact sweepR3Slot_sound h4D hDW hsh hdilMask hdil1 hdil2
          hr' hW hmaskW hv1 hvW hv_top2 (by rw [hwg]; exact shr_comm_r' wf r' 7) h7
    · have hwg8 : Nat.shiftRight wg 8 = (Nat.shiftRight wf 8) >>> r' := by
        rw [hwg]; exact shr_comm_r' wf r' 8
      have hi := sweepR3Oct_at h4D hDW hsh hdilMask hdil1 hdil2
        hr' hW hmaskW hv1 hvW hv_top2 k (Nat.shiftRight wg 8) (Nat.shiftRight wf 8)
        (Nat.add q 8) (j - 8) (by omega) hwg8 hrec
      have hw : (Nat.shiftRight wf 8) >>> (j - 8) = wf >>> j := by
        change (wf >>> 8) >>> (j - 8) = wf >>> j
        rw [← Nat.shiftRight_add, show 8 + (j - 8) = j by omega]
      have hq : Nat.add q 8 + (j - 8) = q + j := by change (q + 8) + (j - 8) = _; omega
      rwa [hw, hq] at hi

private lemma piecesR3Loop_at {pt : R3Table}
    {dilMask r' width W maskW span v_sub v_top2 start s us : ℕ}
    (h4D : 4 ≤ pt.dilBits) (hDW : pt.dilBits + 3 ≤ width)
    (hsh : pt.dilShift = width - pt.dilBits)
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hdil1 : pt.dilTest dilMask = true)
    (hdil2 : pt.dilTest (Nat.sub dilMask 1) = true)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hv1 : 1 ≤ v_sub) (hvW : v_sub ≤ W)
    (hv_top2 : v_top2 = Nat.shiftRight (Nat.sub (Nat.add v_sub W) 1) r')
    (hw62 : width < 62) (hspan : span = 62 - width) :
    ∀ (k us_cur q rem j : ℕ), j < rem → rem ≤ k * span → us_cur = us >>> q →
      piecesR3Loop pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
        W maskW span v_sub v_top2 start s k us_cur q rem = true →
      checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
        (((us / 2 ^ (q + j)) % W + v_sub) % W) s (Nat.sub start (q + j)) = true
  | 0, _, _, rem, j, hj, hrem, _, _ => by simp at hrem; omega
  | k + 1, us_cur, q, rem, j, hj, hrem, hus_cur, hok => by
    simp only [piecesR3Loop, valB_eq, Bool.and_eq_true] at hok
    rcases hok with ⟨hoct, hrem_sw, hnext⟩
    by_cases hjs : j < span
    · rw [minR3_eq] at hoct hrem_sw
      set cnt := min span rem
      have hmin : j < cnt := Nat.lt_min.mpr ⟨hjs, hj⟩
      set wf := Nat.land us_cur m62R3
      set nOct := Nat.shiftRight cnt 3
      set sh8 := Nat.shiftLeft nOct 3
      have hnOct_eq : nOct = cnt / 8 := by
        dsimp only [nOct]; rw [nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hsh8_eq : sh8 = 8 * (cnt / 8) := by
        dsimp only [sh8]; rw [nat_shl_eq, Nat.shiftLeft_eq, hnOct_eq, mul_comm]
      have hrem8_eq : Nat.land cnt 7 = cnt % 8 := by
        have : (7 : ℕ) = Nat.sub (Nat.shiftLeft 1 3) 1 := by decide
        rw [this, land_mask_eq_mod]; rfl
      have hsw : checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
          (Nat.land (Nat.add (Nat.land (wf >>> j) maskW) v_sub) maskW)
          s (Nat.sub start (q + j)) = true := by
        by_cases hj_oct : j < 8 * nOct
        · exact sweepR3Oct_at h4D hDW hsh hdilMask hdil1 hdil2
            hr' hW hmaskW hv1 hvW hv_top2 nOct (Nat.shiftRight wf r') wf q j hj_oct rfl hoct
        · have hj_rem : j - sh8 < Nat.land cnt 7 := by
            rw [hsh8_eq, hrem8_eq]; have := Nat.div_add_mod cnt 8; omega
          have hwg_sh : Nat.shiftRight (Nat.shiftRight wf r') sh8 = (Nat.shiftRight wf sh8) >>> r' :=
            shr_comm_r' wf r' sh8
          have hr_res := sweepR3Rem_at h4D hDW hsh hdilMask hdil1 hdil2
            hr' hW hmaskW hv1 hvW hv_top2 (Nat.land cnt 7)
            (Nat.shiftRight (Nat.shiftRight wf r') sh8) (Nat.shiftRight wf sh8) (Nat.add q sh8)
            (j - sh8) hj_rem hwg_sh hrem_sw
          have hwf_sh : (Nat.shiftRight wf sh8) >>> (j - sh8) = wf >>> j := by
            change (wf >>> sh8) >>> (j - sh8) = wf >>> j
            rw [← Nat.shiftRight_add, show sh8 + (j - sh8) = j by rw [hsh8_eq]; rw [hnOct_eq] at hj_oct; omega]
          have hq_sh : Nat.add q sh8 + (j - sh8) = q + j := by
            change (q + sh8) + (j - sh8) = q + j
            rw [hsh8_eq]; rw [hnOct_eq] at hj_oct; omega
          rwa [hwf_sh, hq_sh] at hr_res
      have hkr_eq :
          Nat.land (Nat.add (Nat.land (wf >>> j) maskW) v_sub) maskW =
            (((us / 2 ^ (q + j)) % W + v_sub) % W) := by
        rw [hmaskW, land_mask_eq_mod, land_mask_eq_mod, ← hW, nat_add_eq]
        have hm62 : wf = (us >>> q) % 2 ^ 62 := by
          dsimp only [wf]; rw [hus_cur, land_m62R3_eq_mod]
        rw [hm62, hW, word62_mod_r3 (by omega), ← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
      rwa [hkr_eq] at hsw
    · have hrem' : rem - span ≤ k * span := by rw [Nat.succ_mul] at hrem; omega
      have hus_next : Nat.shiftRight us_cur span = us >>> Nat.add q span := by
        rw [nat_shr_eq, nat_add_eq, hus_cur, ← Nat.shiftRight_add]
      have hres := piecesR3Loop_at h4D hDW hsh hdilMask hdil1 hdil2
        hr' hW hmaskW hv1 hvW hv_top2 hw62 hspan k
        (Nat.shiftRight us_cur span) (Nat.add q span) (Nat.sub rem span) (j - span)
        (by change j - span < rem - span; omega) hrem' hus_next hnext
      rwa [show Nat.add q span + (j - span) = q + j by change (q + span) + (j - span) = _; omega] at hres

private lemma sweepR3HighD_at {pt : R3Table} {dilMask r' start width W maskW v_sub s us : ℕ}
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1) :
    ∀ (cnt d0 off : ℕ), off < cnt →
      sweepR3HighD pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' start W maskW v_sub s us cnt d0 = true →
      checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W
        ((((2 ^ (d0 + off) * us) / 2 ^ start) % W + v_sub) % W) s (d0 + off) = true
  | 0, _, _, hoff, _ => by omega
  | cnt + 1, d0, 0, _, hok => by
    simp only [sweepR3HighD, valB_eq, Bool.and_eq_true] at hok
    rw [Nat.add_zero]
    have h1 := hok.1
    have hkr_eq :
        Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.shiftLeft us d0) start) maskW) v_sub) maskW =
          ((((2 ^ d0 * us) / 2 ^ start) % W + v_sub) % W) := by
      rw [hmaskW, land_mask_eq_mod, land_mask_eq_mod, ← hW, nat_add_eq, nat_shr_eq, nat_shl_eq,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mul_comm]
    rwa [hkr_eq] at h1
  | cnt + 1, d0, off' + 1, hoff, hok => by
    simp only [sweepR3HighD, valB_eq, Bool.and_eq_true] at hok
    have hi := sweepR3HighD_at hW hmaskW cnt (Nat.add d0 1) off' (by omega) hok.2
    rwa [show Nat.add d0 1 + off' = d0 + (off' + 1) by change (d0 + 1) + off' = _; omega] at hi

private lemma powModAux_odd_eq {P maskP fuel e : ℕ}
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hodd : Nat.beq (Nat.land (powModAux maskP fuel 3 e 1) 1) 1 = true) :
    powModAux maskP fuel 3 e 1 % 2 ^ P = 3 ^ e % 2 ^ P := by
  have h1 : (powModAux maskP fuel 3 e 1) % 2 = 1 := by
    rw [← land_one_eq_mod_two]; exact Nat.eq_of_beq_eq_true hodd
  have hne0 : powModAux maskP fuel 3 e 1 ≠ 0 := fun h0 => by simp [h0] at h1
  have haux : ∀ (f base exp acc : ℕ),
      powModAux maskP f base exp acc = 0 ∨
        powModAux maskP f base exp acc % 2 ^ P = (acc * base ^ exp) % 2 ^ P := by
    intro f
    induction f with
    | zero =>
      intro base exp acc; dsimp only [powModAux]
      cases h0 : Nat.beq exp 0
      · rw [ite_cond_false]; exact Or.inl rfl
      · rw [ite_cond_true, Nat.eq_of_beq_eq_true h0, pow_zero, mul_one]; exact Or.inr rfl
    | succ f ih =>
      intro base exp acc; dsimp only [powModAux]
      cases h0 : Nat.beq exp 0
      · rw [ite_cond_false, bindN_eq, bindN_eq]
        set acc' := if Nat.beq (Nat.land exp 1) 1 then Nat.land (Nat.mul acc base) maskP else acc
        set base' := Nat.land (Nat.mul base base) maskP
        rcases ih base' (Nat.shiftRight exp 1) acc' with hz | hmod
        · exact Or.inl hz
        · refine Or.inr (hmod.trans ?_)
          have hbase' : base' = (base * base) % 2 ^ P := by
            dsimp only [base']; rw [hmaskP, land_mask_eq_mod, nat_mul_eq]
          have hshr : Nat.shiftRight exp 1 = exp / 2 := by
            rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
          have hacc' : acc' % 2 ^ P = (acc * base ^ (exp % 2)) % 2 ^ P := by
            dsimp only [acc']; rw [land_one_eq_mod_two]
            rcases Nat.mod_two_eq_zero_or_one exp with he0 | he1
            · rw [he0, show Nat.beq 0 1 = false from rfl, ite_cond_false, pow_zero, mul_one]
            · rw [he1, Nat.beq_refl, ite_cond_true, hmaskP, land_mask_eq_mod, nat_mul_eq,
                pow_one, Nat.mod_mod]
          rw [hshr, Nat.mul_mod, hacc', hbase', ← Nat.pow_mod, ← Nat.mul_mod]
          have hexp : acc * base ^ (exp % 2) * (base * base) ^ (exp / 2) = acc * base ^ exp := by
            have he : exp = exp % 2 + 2 * (exp / 2) := (Nat.mod_add_div exp 2).symm
            (conv_rhs => rw [he, pow_add, pow_mul, sq])
            ring
          rw [hexp]
      · rw [ite_cond_true, Nat.eq_of_beq_eq_true h0, pow_zero, mul_one]; exact Or.inr rfl
  rcases haux fuel 3 e 1 with hz | hmod
  · exact False.elim (hne0 hz)
  · simpa using hmod

def SideRDone (pt : R3Table) (N B L_lo D_lo D_cap : ℕ) (D_many : Bool)
    (T G width s_lo s_hi s_step j_lo j_hi : ℕ) : Prop :=
  let Np := N + G
  let start := Np - L_lo
  let W := 2 ^ width
  let SW := max (start + width) Np
  let dilMask := Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1
  let r' := Nat.sub pt.dilShift 2
  20 ≤ width ∧ width ≤ 35 ∧ s_hi < 65536 ∧
  ∀ s d : ℕ, s_lo ≤ s → s ≤ s_hi → (s - s_lo) % s_step = 0 →
    j_lo ≤ (s - s_lo) / s_step → (s - s_lo) / s_step < j_hi →
    s < start + width →
    InBucketRange D_lo D_cap D_many d →
    1000 * ((B - N) + L_lo + d) < 1585 * min (min B (N + 19 - L_lo)) (s + T) →
    let us := (2 ^ s * pureInvOdd (3 ^ s) SW) % 2 ^ SW
    let kR := (((2 ^ d * us) / 2 ^ start) % W + W - (us / 2 ^ start) % W) % W
    ∃ d_eff : ℕ, d_eff < 65536 ∧
      ((2 ^ d_eff * us) / 2 ^ start) % W = ((2 ^ d * us) / 2 ^ start) % W ∧
      (2 ^ d_eff * (us % 2 ^ Np)) % 2 ^ Np = (2 ^ d * (us % 2 ^ Np)) % 2 ^ Np ∧
      checkKeyR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W kR s d_eff = true

private lemma checkSideRLoop_sound {pt : R3Table}
    {dilMask r' s_unsh_cap : ℕ}
    {N B L_lo base_alg D_lo D_cap : ℕ} {D_many : Bool}
    {T G s_lo s_hi s_step stepMulS start width W maskW SW maskSW : ℕ}
    (h1SW : 1 ≤ SW) (hw20 : 20 ≤ width) (hw35 : width ≤ 35)
    (h1step : 1 ≤ s_step) (hs_hi_B : s_hi ≤ B)
    (h4D : 4 ≤ pt.dilBits) (hDW : pt.dilBits + 3 ≤ width)
    (hsh : pt.dilShift = width - pt.dilBits)
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hdil1 : pt.dilTest dilMask = true)
    (hdil2 : pt.dilTest (Nat.sub dilMask 1) = true)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hs_unsh_cap : s_unsh_cap = min B (N + 19 - L_lo))
    (hbase_alg : base_alg = (B - N) + L_lo)
    (hB16 : B < 65536) (hSW16 : SW < 65536) (hDcap16 : D_many = true ∨ D_cap < 65536)
    (hDlo16 : D_lo < 65536)
    (hstart : start = N + G - L_lo)
    (hSW : SW = max (start + width) (N + G))
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hmaskSW : maskSW = Nat.sub (Nat.shiftLeft 1 SW) 1)
    (hstepMulS : stepMulS % 2 ^ SW = 3 ^ s_step % 2 ^ SW) :
    ∀ (cnt j_top s_cur c_s : ℕ),
      cnt ≤ j_top + 1 →
      s_cur = s_lo + j_top * s_step →
      s_cur ≤ s_hi →
      (3 ^ s_cur * c_s) % 2 ^ SW = 1 →
      checkSideRLoop pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
        s_unsh_cap T base_alg D_lo D_cap D_many
        s_lo start width W maskW SW maskSW s_step stepMulS cnt s_cur c_s = true →
      SideRDone pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step (j_top + 1 - cnt) (j_top + 1)
  | 0, _, _, _, _, _, _, _, _ => by
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro _ _ _ _ _ hjlo hjhi _ _ _; omega
  | cnt + 1, j_top, s_cur, c_s, hcnt_le, hs_cur, hs_le_hi, hinv, hloop => by
    dsimp only [checkSideRLoop] at hloop
    simp only [valB_eq, Bool.and_eq_true] at hloop
    obtain ⟨hcur, hrec⟩ := hloop
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro s d hs_lo hs_hi hs_mod hj_lo hj_hi hs_sw hD_in halg_d
    set idxS := (s - s_lo) / s_step
    have hs_decomp : s = s_lo + idxS * s_step := by
      have hdm := Nat.div_add_mod (s - s_lo) s_step
      rw [hs_mod, add_zero, mul_comm] at hdm
      change idxS * s_step = s - s_lo at hdm
      omega
    rcases (by omega : idxS < j_top ∨ idxS = j_top) with hprev | hcur_j
    · have hj_top_pos : 1 ≤ j_top := by omega
      have hcnt_le' : cnt ≤ (j_top - 1) + 1 := by omega
      have hmul_lt : (j_top - 1) * s_step < j_top * s_step :=
        (Nat.mul_lt_mul_right h1step).mpr (by omega)
      have hs_prev : Nat.sub s_cur s_step = s_lo + (j_top - 1) * s_step := by
        rw [nat_sub_eq, hs_cur]
        have : j_top * s_step = (j_top - 1) * s_step + s_step := by
          conv_lhs => rw [show j_top = (j_top - 1) + 1 by omega, Nat.succ_mul]
        omega
      have hc_next : (3 ^ (Nat.sub s_cur s_step) * Nat.land (Nat.mul stepMulS c_s) maskSW) % 2 ^ SW = 1 := by
        rw [hmaskSW, land_mask_eq_mod, nat_mul_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          ← mul_assoc, Nat.mul_mod (_ * stepMulS) c_s, Nat.mul_mod (3 ^ _) stepMulS, hstepMulS,
          ← Nat.mul_mod (3 ^ _) (3 ^ s_step), ← pow_add, ← Nat.mul_mod]
        have hexp : Nat.sub s_cur s_step + s_step = s_cur := by
          rw [nat_sub_eq, hs_cur]
          have : s_step ≤ j_top * s_step := Nat.le_mul_of_pos_left _ hj_top_pos
          omega
        rw [hexp, hinv]
      have ih := checkSideRLoop_sound h1SW hw20 hw35 h1step hs_hi_B h4D hDW hsh
        hdilMask hdil1 hdil2 hr' hs_unsh_cap hbase_alg hB16 hSW16 hDcap16 hDlo16
        hstart hSW hW hmaskW hmaskSW hstepMulS cnt (j_top - 1) (Nat.sub s_cur s_step) _
        hcnt_le' hs_prev (by omega) hc_next hrec
      exact ih.2.2.2 s d hs_lo hs_hi hs_mod (by change _ ≤ idxS; omega) (by change idxS < _; omega) hs_sw hD_in halg_d
    · have hs_eq : s = s_cur := by rw [hs_decomp, hcur_j, hs_cur]
      subst hs_eq
      exact (by
        rw [← hstart] at hs_sw ⊢
        rw [← hSW, ← hW, ← hdilMask, ← hr']
        have hcond_s : Nat.ble s_lo s = true ∧ Nat.blt s (Nat.add start width) = true :=
          ⟨Nat.ble_eq_true_of_le hs_lo, Nat.ble_eq_true_of_le hs_sw⟩
        rw [if_pos hcond_s] at hcur
        set s_unsh := minR3 s_unsh_cap (Nat.add s T)
        have hs_unsh_eq : s_unsh = min (min B (N + 19 - L_lo)) (s + T) := by
          dsimp only [s_unsh]; rw [minR3_eq, hs_unsh_cap, nat_add_eq]
        set k_max := Nat.div (Nat.sub (Nat.mul 1585 s_unsh) 1) 1000
        have hk_max_ge_d : base_alg + d ≤ k_max := by
          dsimp only [k_max]
          rw [nat_mul_eq, nat_sub_eq, hs_unsh_eq]
          change base_alg + d ≤ (1585 * min (min B (N + 19 - L_lo)) (s + T) - 1) / 1000
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
          rw [hbase_alg]
          omega
        have hk_max_ble : Nat.ble (Nat.add base_alg D_lo) k_max = true := by
          apply Nat.ble_eq_true_of_le
          rw [nat_add_eq]; have := hD_in.1; omega
        rw [hk_max_ble, ite_cond_true] at hcur
        set d_alg := Nat.sub k_max base_alg
        have hd_le_alg : d ≤ d_alg := by dsimp only [d_alg]; rw [nat_sub_eq]; omega
        set d_sw := maxR3 D_lo (Nat.sub SW s)
        set d_top_raw := if D_many then d_sw else minR3 D_cap d_sw
        set d_hi := minR3 d_top_raw d_alg
        set d_eff := min d d_hi
        have hd_sw_ge : D_lo ≤ d_sw := by
          dsimp only [d_sw]; rw [maxR3_eq]; exact le_max_left _ _
        have hd_top_raw_ge : D_lo ≤ d_top_raw := by
          dsimp only [d_top_raw]
          rcases hD_in.2 with hm | hcap
          · rw [hm, ite_cond_true]; exact hd_sw_ge
          · cases D_many
            · rw [ite_cond_false, minR3_eq]; exact le_min (Nat.le_trans hD_in.1 hcap) hd_sw_ge
            · rw [ite_cond_true]; exact hd_sw_ge
        have hd_hi_ge : D_lo ≤ d_hi := by
          dsimp only [d_hi]; rw [minR3_eq]; exact le_min hd_top_raw_ge (Nat.le_trans hD_in.1 hd_le_alg)
        have hdeff_lo : D_lo ≤ d_eff := le_min hD_in.1 hd_hi_ge
        have hdeff_hi : d_eff ≤ d_hi := min_le_right d d_hi
        have hd_sw_16 : d_sw < 65536 := by
          dsimp only [d_sw]; rw [maxR3_eq, nat_sub_eq]
          exact max_lt hDlo16 (Nat.lt_of_le_of_lt (Nat.sub_le SW s) hSW16)
        have hd_hi_16 : d_hi < 65536 := by
          dsimp only [d_hi]; rw [minR3_eq]
          refine Nat.lt_of_le_of_lt (min_le_left _ _) ?_
          dsimp only [d_top_raw]
          cases D_many
          · rw [ite_cond_false, minR3_eq]; exact Nat.lt_of_le_of_lt (min_le_right _ _) hd_sw_16
          · rw [ite_cond_true]; exact hd_sw_16
        have hdeff_16 : d_eff < 65536 := Nat.lt_of_le_of_lt hdeff_hi hd_hi_16
        have hble_dhi : Nat.ble D_lo d_hi = true := Nat.ble_eq_true_of_le hd_hi_ge
        rw [hble_dhi, ite_cond_true] at hcur
        simp only [Bool.and_eq_true] at hcur
        obtain ⟨hlowD, hhighD⟩ := hcur
        have hc_eq : c_s % 2 ^ SW = pureInvOdd (3 ^ s) SW % 2 ^ SW :=
          inv_odd_unique hinv (pureInvOdd_spec (three_pow_odd s) SW h1SW).1
        set us := (2 ^ s * pureInvOdd (3 ^ s) SW) % 2 ^ SW
        have hus_code : Nat.land (Nat.shiftLeft c_s s) maskSW = us := by
          rw [hmaskSW, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm,
            Nat.mul_mod (2 ^ s) c_s, hc_eq, ← Nat.mul_mod]
        rw [hus_code] at hlowD hhighD
        have hSW_ge_sw : start + width ≤ SW := by rw [hSW]; exact le_max_left _ _
        have hSW_ge_Np : N + G ≤ SW := by rw [hSW]; exact le_max_right _ _
        have hdiv_eq : ((2 ^ d_eff * us) / 2 ^ start) % W = ((2 ^ d * us) / 2 ^ start) % W ∧
            (2 ^ d_eff * (us % 2 ^ (N + G))) % 2 ^ (N + G) =
              (2 ^ d * (us % 2 ^ (N + G))) % 2 ^ (N + G) := by
          by_cases hle : d ≤ d_hi
          · rw [show d_eff = d from min_eq_left hle]; exact ⟨rfl, rfl⟩
          · have hd_hi_SW : SW ≤ s + d_hi := by
              dsimp only [d_hi, d_top_raw, d_sw] at hle ⊢
              rw [minR3_eq, maxR3_eq, nat_sub_eq] at hle ⊢
              rcases hD_in.2 with hm | hcap
              · rw [hm, ite_cond_true] at hle ⊢; omega
              · by_cases hDm : D_many = true
                · rw [hDm, ite_cond_true] at hle ⊢; omega
                · have hDf : D_many = false := Bool.eq_false_iff.mpr hDm
                  rw [hDf, ite_cond_false, minR3_eq] at hle ⊢; omega
            have hz_sw : ∀ x, SW ≤ s + x → (2 ^ x * us) % 2 ^ (start + width) = 0 := by
              intro x hx; dsimp only [us]
              exact two_pow_mul_inv_mod_zero hSW_ge_sw (by omega)
            have hz_Np : ∀ x, SW ≤ s + x → (2 ^ x * (us % 2 ^ (N + G))) % 2 ^ (N + G) = 0 := by
              intro x hx; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; dsimp only [us]
              exact two_pow_mul_inv_mod_zero hSW_ge_Np (by omega)
            have h1 : ((2 ^ d_eff * us) / 2 ^ start) % W = 0 := by
              rw [div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
                hW, ← pow_add, hz_sw d_eff (by omega), Nat.zero_div]
            have h2 : ((2 ^ d * us) / 2 ^ start) % W = 0 := by
              rw [div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
                hW, ← pow_add, hz_sw d (by omega), Nat.zero_div]
            rw [h1, h2, hz_Np d_eff (by omega), hz_Np d (by omega)]
            exact ⟨rfl, rfl⟩
        refine ⟨d_eff, hdeff_16, hdiv_eq.1, hdiv_eq.2, ?_⟩
        set us_hi := Nat.land (Nat.shiftRight us start) maskW
        have hus_hi_eq : us_hi = (us / 2 ^ start) % W := by
          dsimp only [us_hi]; rw [hmaskW, land_mask_eq_mod, ← hW, nat_shr_eq, Nat.shiftRight_eq_div_pow]
        have hus_hi_lt : us_hi < W := by rw [hus_hi_eq]; exact Nat.mod_lt _ (by rw [hW]; positivity)
        have hv_sub_pos : 1 ≤ Nat.sub W us_hi := by rw [nat_sub_eq]; omega
        have hv_sub_le : Nat.sub W us_hi ≤ W := by rw [nat_sub_eq]; omega
        have hsub_add : ∀ x, (x + Nat.sub W us_hi) % W = (x + W - (us / 2 ^ start) % W) % W := by
          intro x; rw [nat_sub_eq, hus_hi_eq]; congr 1; omega
        rw [← hdiv_eq.1]
        by_cases hdeff_st : d_eff ≤ start
        · have hD_st : Nat.ble D_lo start = true := Nat.ble_eq_true_of_le (by omega)
          rw [hD_st, ite_cond_true, minR3_eq] at hlowD
          set d_top := min d_hi start
          have hdeff_top : d_eff ≤ d_top := le_min hdeff_hi hdeff_st
          unfold piecesR3 at hlowD
          rw [valB_eq, valB_eq] at hlowD
          set span := 62 - width
          have hsp_pos : 0 < span := by omega
          set q_cnt := Nat.add (Nat.sub d_top D_lo) 1
          have hq_cnt_eq : q_cnt = d_top - D_lo + 1 := rfl
          have hdiv_le : q_cnt ≤ ((q_cnt + span - 1) / span) * span := by
            have h1 := Nat.div_add_mod (q_cnt + span - 1) span
            have h2 := Nat.mod_lt (q_cnt + span - 1) hsp_pos
            have h3 : span * ((q_cnt + span - 1) / span) = ((q_cnt + span - 1) / span) * span := Nat.mul_comm _ _
            omega
          set j := d_top - d_eff
          have hj_lt : j < q_cnt := by omega
          have hp := piecesR3Loop_at h4D hDW hsh hdilMask hdil1 hdil2
            hr' hW hmaskW hv_sub_pos hv_sub_le rfl (by omega) rfl
            ((q_cnt + span - 1) / span) (Nat.shiftRight us (Nat.sub start d_top))
            (Nat.sub start d_top) q_cnt j hj_lt hdiv_le rfl hlowD
          have hqj_eq : Nat.sub start d_top + j = start - d_eff := by
            change (start - d_top) + (d_top - d_eff) = start - d_eff; omega
          have hsub_d : Nat.sub start (start - d_eff) = d_eff := by
            change start - (start - d_eff) = d_eff; omega
          rw [hqj_eq, hsub_d, hsub_add] at hp
          have hmul_shr : (2 ^ d_eff * us) / 2 ^ start = us / 2 ^ (start - d_eff) :=
            mul_two_pow_div_two_pow hdeff_st
          rwa [hmul_shr]
        · have hst_dhi : Nat.blt start d_hi = true := Nat.ble_eq_true_of_le (by omega)
          rw [hst_dhi, ite_cond_true] at hhighD
          have hdlo2_eq : maxR3 D_lo (Nat.add start 1) = max D_lo (Nat.add start 1) := maxR3_eq _ _
          rw [hdlo2_eq] at hhighD
          set d_lo2 := max D_lo (Nat.add start 1)
          have hdeff_lo2 : d_lo2 ≤ d_eff := max_le hdeff_lo (by change start + 1 ≤ d_eff; omega)
          have hoff_lt : d_eff - d_lo2 < Nat.add (Nat.sub d_hi d_lo2) 1 := by
            change d_eff - d_lo2 < (d_hi - d_lo2) + 1; omega
          have hp := sweepR3HighD_at (pt := pt) hW hmaskW (Nat.add (Nat.sub d_hi d_lo2) 1) d_lo2 (d_eff - d_lo2) hoff_lt hhighD
          rwa [show d_lo2 + (d_eff - d_lo2) = d_eff by omega, hsub_add] at hp)

theorem CertSideR3.sound {pt : R3Table} {N B L_lo D_lo D_cap : ℕ} {D_many : Bool}
    {T G width s_lo s_hi s_step lo hi : ℕ}
    (h : CertSideR3 pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step lo hi) :
    SideRDone pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step lo hi := by
  induction h with
  | @leaf j_lo j_hi hchk =>
    unfold checkSideRRange at hchk
    simp only [valB_eq, Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hchk
    rcases hchk with ⟨h8N, _hNB18, _h1L, _hLN, _h1D, hDlo16, _h2s, _hslohi, hsB,
      hB16, hw20, hw35, h1st, hlo_hi, _htot, hcases⟩
    have h8N' := Nat.le_of_ble_eq_true h8N
    have hs_hi_B : s_hi ≤ B := Nat.le_of_ble_eq_true hsB
    have hB16' : B < 65536 := Nat.le_of_ble_eq_true hB16
    have hw20' := Nat.le_of_ble_eq_true hw20
    have hw35' := Nat.le_of_ble_eq_true hw35
    by_cases heq_jh : j_lo = j_hi
    · refine ⟨hw20', hw35', by omega, ?_⟩
      intro _ _ _ _ _ hj1 hj2 _ _ _; omega
    · rcases hcases with heq_b | hnonempty
      · exact False.elim (heq_jh (Nat.eq_of_beq_eq_true heq_b))
      · rcases hnonempty with ⟨_hTGW, h4D, hDW, hsh_b, hdil1, hdil2,
          hSW16, hDcap16, hstop_le, hinv_beq, hodd_step, hloop⟩
        have hlt_jh : j_lo < j_hi := Nat.lt_of_le_of_ne (Nat.le_of_ble_eq_true hlo_hi) heq_jh
        set Np := Nat.add N G
        set start := Nat.sub Np L_lo
        set SW := maxR3 (Nat.add start width) Np
        have hSW_eq : SW = max (start + width) (N + G) := by dsimp only [SW]; rw [maxR3_eq]; rfl
        have h1SW : 1 ≤ SW := by rw [hSW_eq]; exact le_trans (by omega : 1 ≤ N + G) (le_max_right _ _)
        have hinv := powModAux_inv_cert (P := SW) rfl hinv_beq
        have hstepS := powModAux_odd_eq (P := SW) rfl hodd_step
        have hD16' : D_many = true ∨ D_cap < 65536 := by
          rcases hDcap16 with hm | hc
          · exact Or.inl hm
          · exact Or.inr (Nat.le_of_ble_eq_true hc)
        have hDW' : pt.dilBits + 3 ≤ width := by
          have := Nat.le_of_ble_eq_true hDW; rwa [nat_add_eq] at this
        have hsh' : pt.dilShift = width - pt.dilBits := by
          have := Nat.eq_of_beq_eq_true hsh_b; rwa [nat_sub_eq] at this
        have hsu_cap : minR3 B (Nat.sub (Nat.add N 19) L_lo) = min B (N + 19 - L_lo) := by
          rw [minR3_eq, nat_sub_eq, nat_add_eq]
        have hres := checkSideRLoop_sound h1SW hw20' hw35'
          (Nat.le_of_ble_eq_true h1st) hs_hi_B
          (Nat.le_of_ble_eq_true h4D) hDW' hsh' rfl hdil1 hdil2 rfl hsu_cap rfl
          hB16' (Nat.le_of_ble_eq_true hSW16) hD16' (Nat.le_of_ble_eq_true hDlo16)
          rfl hSW_eq (shl_one_eq_pow width) rfl rfl hstepS
          (Nat.sub j_hi j_lo) (j_hi - 1) (Nat.add s_lo (Nat.mul (Nat.sub j_hi 1) s_step)) _
          (by change j_hi - j_lo ≤ (j_hi - 1) + 1; omega)
          rfl (Nat.le_of_ble_eq_true hstop_le) hinv hloop
        rwa [show (j_hi - 1) + 1 - Nat.sub j_hi j_lo = j_lo by
          change (j_hi - 1) + 1 - (j_hi - j_lo) = j_lo; omega,
          show (j_hi - 1) + 1 = j_hi by omega] at hres
  | @join j_lo j_mid j_hi _ _ ih1 ih2 =>
    refine ⟨ih1.1, ih1.2.1, ih1.2.2.1, ?_⟩
    intro s d hslo hshi hsmod hjlo hjhi hssw hD halg
    by_cases hm : (s - s_lo) / s_step < j_mid
    · exact ih1.2.2.2 s d hslo hshi hsmod hjlo hm hssw hD halg
    · exact ih2.2.2.2 s d hslo hshi hsmod (by omega) hjhi hssw hD halg

/-! ## Part 5: Pass L Soundness (`CertSideL3.sound`) and Sub-Rectangle Composition -/

private lemma sweepL3Word_at {surv : B16Tree12}
    {invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW v_subL A vaNp uaNp : ℕ} :
    ∀ (cnt word l0 j : ℕ), j < cnt →
      sweepL3Word surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW v_subL A vaNp uaNp cnt word l0 = true →
      let kL := Nat.land (Nat.add (Nat.land (word >>> j) maskW) v_subL) maskW
      testSideLKey surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp A (l0 + j) vaNp uaNp kL = true ∧
        (kL ≤ 1 → testSideLKey surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp A (l0 + j) vaNp uaNp (kL + W) = true)
  | 0, _, _, _, hj, _ => by omega
  | cnt + 1, word, l0, 0, _, hok => by
    simp only [sweepL3Word, valB_eq, Bool.and_eq_true, Bool.or_eq_true] at hok
    rw [Nat.shiftRight_zero, Nat.add_zero]
    refine ⟨hok.1.1, fun hk1 => ?_⟩
    rcases hok.1.2 with hbad | hgood
    · rw [Nat.ble_eq_true_of_le hk1] at hbad; cases hbad
    · exact hgood
  | cnt + 1, word, l0, j' + 1, hj, hok => by
    simp only [sweepL3Word, valB_eq, Bool.and_eq_true] at hok
    have hi := sweepL3Word_at cnt (Nat.shiftRight word 1) (Nat.add l0 1) j' (by omega) hok.2
    have hw : (Nat.shiftRight word 1) >>> j' = word >>> (j' + 1) := by
      change (word >>> 1) >>> j' = word >>> (j' + 1)
      rw [← Nat.shiftRight_add, Nat.add_comm 1 j']
    have hl : Nat.add l0 1 + j' = l0 + (j' + 1) := by change (l0 + 1) + j' = _; omega
    rwa [hw, hl] at hi

private lemma piecesL3Loop_at {surv : B16Tree12}
    {invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp width W maskW span start v_subL A va vaNp uaNp : ℕ}
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hw62 : width < 62) (hspan : span = 62 - width) :
    ∀ (k va_cur l0 rem j : ℕ), j < rem → rem ≤ k * span → va_cur = va >>> (start + l0) →
      piecesL3Loop surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW span v_subL
        A vaNp uaNp k va_cur l0 rem = true →
      let kL := ((va / 2 ^ (start + (l0 + j))) % W + v_subL) % W
      testSideLKey surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp A (l0 + j) vaNp uaNp kL = true ∧
        (kL ≤ 1 → testSideLKey surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp A (l0 + j) vaNp uaNp (kL + W) = true)
  | 0, _, _, rem, j, hj, hrem, _, _ => by simp at hrem; omega
  | k + 1, va_cur, l0, rem, j, hj, hrem, hva_cur, hok => by
    simp only [piecesL3Loop, valB_eq, Bool.and_eq_true] at hok
    by_cases hjs : j < span
    · rw [minR3_eq] at hok
      have hmin : j < min span rem := Nat.lt_min.mpr ⟨hjs, hj⟩
      have hsw := sweepL3Word_at (min span rem) _ l0 j hmin hok.1
      have hkl_eq :
          Nat.land (Nat.add (Nat.land ((Nat.land va_cur m62R3) >>> j) maskW) v_subL) maskW =
            ((va / 2 ^ (start + (l0 + j))) % W + v_subL) % W := by
        rw [hmaskW, land_mask_eq_mod, land_mask_eq_mod, ← hW, nat_add_eq]
        have hm62 : Nat.land va_cur m62R3 = (va >>> (start + l0)) % 2 ^ 62 := by
          rw [hva_cur, land_m62R3_eq_mod]
        rw [hm62, hW, word62_mod_r3 (by omega), ← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow,
          show start + l0 + j = start + (l0 + j) by omega]
      rwa [hkl_eq] at hsw
    · have hrem' : rem - span ≤ k * span := by rw [Nat.succ_mul] at hrem; omega
      have hva_next : Nat.shiftRight va_cur span = va >>> (start + Nat.add l0 span) := by
        rw [nat_shr_eq, nat_add_eq, hva_cur, ← Nat.shiftRight_add, show start + l0 + span = start + (l0 + span) by omega]
      have hres := piecesL3Loop_at hW hmaskW hw62 hspan k
        (Nat.shiftRight va_cur span) (Nat.add l0 span) (Nat.sub rem span) (j - span)
        (by change j - span < rem - span; omega) hrem' hva_next hok.2
      rwa [show Nat.add l0 span + (j - span) = l0 + j by change (l0 + span) + (j - span) = _; omega] at hres

/-- A sub-rectangle specification parameterized by `(A_lo, A_hi, A_step, K_step)` and
`(s_lo, s_hi, s_step)` on the dyadically shifted odd integer `n'`. -/
def ValidSubRect3 (N B L_lo L_cap : ℕ) (L_many : Bool)
    (D_lo D_cap : ℕ) (D_many : Bool)
    (T _G A_lo A_hi A_step K_step s_lo s_hi s_step : ℕ) : Prop :=
  ∀ n t_sh : ℕ, n % 2 = 1 → n < 2 ^ N →
    (riseStep n).1 + fallExp n < N →
    (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ B →
    (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n < N + 20 →
    InBucketRange L_lo L_cap L_many (fallExp n) →
    InBucketRange D_lo D_cap D_many (fallExp (riseStep n).2) →
    t_sh ≤ T → t_sh < (riseStep n).1 →
    let A := (riseStep n).1 - t_sh
    let S' := A + (riseStep (riseStep n).2).1
    A_lo ≤ A → A < A_hi → (A - A_lo) % A_step < K_step →
    s_lo ≤ S' → S' ≤ s_hi → (S' - s_lo) % s_step = 0 →
    riseSum 3 n ≤ B

def SideLDone (pt : R3Table) (N B L_lo L_cap : ℕ) (L_many : Bool)
    (D_lo T G width A_lo A_hi A_step K_step s_hi i_lo i_hi : ℕ) : Prop :=
  ∀ (D_cap s_lo s_step tot_j : ℕ) (D_many : Bool),
    1 ≤ s_step → (s_hi - s_lo) / s_step + 1 ≤ tot_j →
    SideRDone pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step 0 tot_j →
    ∀ n t_sh : ℕ, n % 2 = 1 → n < 2 ^ N →
      (riseStep n).1 + fallExp n < N →
      (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ B →
      (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n < N + 20 →
      InBucketRange L_lo L_cap L_many (fallExp n) →
      InBucketRange D_lo D_cap D_many (fallExp (riseStep n).2) →
      t_sh ≤ T → t_sh < (riseStep n).1 →
      let A := (riseStep n).1 - t_sh
      let S' := A + (riseStep (riseStep n).2).1
      A_lo ≤ A → A < A_hi → (A - A_lo) % A_step < K_step →
      i_lo ≤ (A - A_lo) / A_step → (A - A_lo) / A_step < i_hi →
      s_lo ≤ S' → S' ≤ s_hi → (S' - s_lo) % s_step = 0 →
      riseSum 3 n ≤ B

private lemma r3_alg_d_bound {N B L_lo T t_sh n : ℕ}
    (hNB : N ≤ B) (hn_odd : n % 2 = 1) (hn_lt : n < 2 ^ N)
    (hgeB1 : B + 1 ≤ riseSum 3 n)
    (hal_lt : (riseStep n).1 + fallExp n < N)
    (hsB : (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ B)
    (hsl_lt : (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n < N + 20)
    (hl_lo : L_lo ≤ fallExp n)
    (ht_le : t_sh ≤ T) (ht_lt : t_sh < (riseStep n).1) :
    let S' := ((riseStep n).1 - t_sh) + (riseStep (riseStep n).2).1
    1000 * ((B - N) + L_lo + fallExp (riseStep n).2) < 1585 * min (min B (N + 19 - L_lo)) (S' + T) := by
  dsimp only
  set a := (riseStep n).1
  set l := fallExp n
  set n1 := (riseStep n).2
  set b := (riseStep n1).1
  set d := fallExp n1
  set n2 := (riseStep n1).2
  set g := (riseStep n2).1
  obtain ⟨_, _, _, hn1_odd, hn_eq, hstep1⟩ := riseStep_algebra hn_odd
  obtain ⟨_, hd1, _, hn2_odd, hn1_eq, hstep2⟩ := riseStep_algebra hn1_odd
  obtain ⟨_, _, _, _, hn2_eq, _⟩ := riseStep_algebra hn2_odd
  set m1 := (n + 1) / 2 ^ a
  set m2 := (n1 + 1) / 2 ^ b
  set m3 := (n2 + 1) / 2 ^ g
  have hm3_pos : 0 < m3 := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn2_eq
  have h2g_le : 2 ^ g ≤ n2 + 1 := by
    rw [hn2_eq]; exact Nat.le_mul_of_pos_right _ hm3_pos
  have hm1_le : m1 ≤ 2 ^ l * 2 ^ (N - a - l) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ a)
    calc 2 ^ a * m1 = n + 1 := hn_eq.symm
      _ ≤ 2 ^ N := hn_lt
      _ = 2 ^ (a + (l + (N - a - l))) := by congr 1; omega
      _ = 2 ^ a * (2 ^ l * 2 ^ (N - a - l)) := by rw [pow_add, pow_add]
  have hn1_lt : n1 < 3 ^ a * 2 ^ (N - a - l) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ l)
    calc 2 ^ l * n1 < 2 ^ l * n1 + 1 := Nat.lt_succ_self _
      _ = 3 ^ a * m1 := hstep1
      _ ≤ 3 ^ a * (2 ^ l * 2 ^ (N - a - l)) := Nat.mul_le_mul_left _ hm1_le
      _ = 2 ^ l * (3 ^ a * 2 ^ (N - a - l)) := by ring
  have hn1_bound : 2 ^ (a + l) * (n1 + 1) ≤ 3 ^ a * 2 ^ N := by
    calc 2 ^ (a + l) * (n1 + 1)
        ≤ 2 ^ (a + l) * (3 ^ a * 2 ^ (N - a - l)) := Nat.mul_le_mul_left _ hn1_lt
      _ = 3 ^ a * (2 ^ (a + l) * 2 ^ (N - a - l)) := by ring
      _ = 3 ^ a * 2 ^ N := by rw [← pow_add]; congr 2; omega
  have hb_step : 2 ^ b * (2 ^ d * n2 + 1) = 3 ^ b * (n1 + 1) := by
    rw [hstep2]
    calc 2 ^ b * (3 ^ b * m2) = 3 ^ b * (2 ^ b * m2) := by ring
      _ = 3 ^ b * (n1 + 1) := by rw [hn1_eq]
  have h2d_ge2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
  have hn2_ge1 : 1 ≤ n2 := by change n2 % 2 = 1 at hn2_odd; omega
  have hchain : 2 ^ (a + b + g + l + d) < 3 ^ (a + b) * 2 ^ (N + 1) := by
    calc 2 ^ (a + b + g + l + d)
        = 2 ^ (a + l) * 2 ^ b * (2 ^ d * 2 ^ g) := by
          simp only [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (a + l) * 2 ^ b * (2 ^ d * (n2 + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2g_le)
      _ < 2 ^ (a + l) * 2 ^ b * (2 * (2 ^ d * n2 + 1)) :=
          Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
      _ = 2 * (2 ^ (a + l) * (2 ^ b * (2 ^ d * n2 + 1))) := by ring
      _ = 2 * (2 ^ (a + l) * (3 ^ b * (n1 + 1))) := by rw [hb_step]
      _ = 2 * (3 ^ b * (2 ^ (a + l) * (n1 + 1))) := by ring
      _ ≤ 2 * (3 ^ b * (3 ^ a * 2 ^ N)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn1_bound)
      _ = 3 ^ (a + b) * 2 ^ (N + 1) := by rw [pow_add 3 a b, pow_succ 2 N]; ring
  set K := (B - N) + L_lo + d
  set M_s := min (min B (N + 19 - L_lo)) ((a - t_sh + b) + T)
  have hK_le : K + (N + 1) ≤ a + b + g + l + d := by
    change B + 1 ≤ a + (b + (g + 0)) at hgeB1
    omega
  have hab_le_Ms : a + b ≤ M_s := le_min (le_min hsB (by omega)) (by omega)
  have h2K_3M : 2 ^ K < 3 ^ M_s := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (N + 1))
    calc 2 ^ K * 2 ^ (N + 1) = 2 ^ (K + (N + 1)) := (pow_add 2 K (N + 1)).symm
      _ ≤ 2 ^ (a + b + g + l + d) := Nat.pow_le_pow_right (by decide) hK_le
      _ < 3 ^ (a + b) * 2 ^ (N + 1) := hchain
      _ ≤ 3 ^ M_s * 2 ^ (N + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hab_le_Ms)
  apply pow2_lt_cancel
  calc 2 ^ (1000 * K) = (2 ^ K) ^ 1000 := by rw [mul_comm, pow_mul]
    _ < (3 ^ M_s) ^ 1000 := Nat.pow_lt_pow_left h2K_3M (by decide)
    _ = (3 ^ 1000) ^ M_s := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (2 ^ 1585) ^ M_s := Nat.pow_le_pow_left (by decide : 3 ^ 1000 ≤ 2 ^ 1585) M_s
    _ = 2 ^ (1585 * M_s) := (pow_mul 2 1585 M_s).symm

private lemma checkSideLOneA_sound {pt : R3Table}
    {dilMask r' ctzFuel N twoN B T G Np twoNp maskNp P maskP L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    {s_lo s_hi s_step tot_j start width W maskW A_cur c_A n t_sh : ℕ}
    (h8N : 8 ≤ N) (hNB18 : N + 18 ≤ B) (h1L : 1 ≤ L_lo) (hLN : L_lo ≤ N)
    (hA_pos : 1 ≤ A_cur) (hA_lt_N : A_cur < N)
    (hw20 : 20 ≤ width) (hw35 : width ≤ 35) (h3T : 3 ^ T ≤ 2 ^ (T + G))
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hNp : Np = N + G) (hP : P = Np + N + 128)
    (hstart : start = Np - L_lo) (hTGW : T + G + width ≤ L_lo + D_lo + (B + 1 - N))
    (htwoN : twoN = 2 ^ N) (htwoNp : twoNp = 2 ^ Np)
    (hmaskNp : maskNp = Nat.sub (Nat.shiftLeft 1 Np) 1)
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hinvA : (3 ^ A_cur * c_A) % 2 ^ P = 1)
    (hone : checkSideLOneA pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
      ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
      s_hi start width W maskW A_cur c_A = true)
    (_h1s : 1 ≤ s_step) (htot_j : (s_hi - s_lo) / s_step + 1 ≤ tot_j)
    (hSideR : SideRDone pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step 0 tot_j)
    (hn_odd : n % 2 = 1) (hn_lt : n < 2 ^ N)
    (hal_lt : (riseStep n).1 + fallExp n < N)
    (hsB_ab : (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ B)
    (hsl_lt : (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n < N + 20)
    (hL_in : InBucketRange L_lo L_cap L_many (fallExp n))
    (hD_in : InBucketRange D_lo D_cap D_many (fallExp (riseStep n).2))
    (ht_le : t_sh ≤ T) (ht_lt : t_sh < (riseStep n).1)
    (hA_eq : (riseStep n).1 - t_sh = A_cur)
    (hs_lo : s_lo ≤ ((riseStep n).1 - t_sh) + (riseStep (riseStep n).2).1)
    (hs_hi : ((riseStep n).1 - t_sh) + (riseStep (riseStep n).2).1 ≤ s_hi)
    (hs_mod : ((((riseStep n).1 - t_sh) + (riseStep (riseStep n).2).1) - s_lo) % s_step = 0) :
    riseSum 3 n ≤ B := by
  set A := (riseStep n).1 - t_sh
  set S' := A + (riseStep (riseStep n).2).1
  unfold checkSideLOneA at hone
  simp only [valB_eq, bindB_eq, Bool.and_eq_true] at hone
  obtain ⟨hua1_b, hbranch⟩ := hone
  by_contra hgt_B
  have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt_B
  have ha_lt_N : (riseStep n).1 < N := by
    obtain ⟨_, hl1, _, _, _, _⟩ := riseStep_algebra hn_odd; omega
  obtain ⟨hdvd_t, hn'1_eq, hn'_odd, hn'_lt, hrs_n'_1, hfe_n', hrs_n'_2, hsum_n'⟩ :=
    moveR3_spec hn_odd hn_lt ha_lt_N hgeB1 ht_lt ht_le h3T
  set n' := 3 ^ t_sh * ((n + 1) / 2 ^ t_sh) - 1
  have hAn' : (riseStep n').1 = A_cur := by rw [hrs_n'_1, ← hA_eq]
  have hSn' : (riseStep n').1 + (riseStep (riseStep n').2).1 = S' := by
    rw [hrs_n'_1, hrs_n'_2]
  set l := fallExp n
  set d := fallExp (riseStep n).2
  have hl_lo : L_lo ≤ l := hL_in.1
  have hd_lo : D_lo ≤ d := hD_in.1
  have hAl_lt : A_cur + l < N := by rw [← hA_eq]; omega
  set max_l := Nat.sub (Nat.sub N 1) A_cur
  set l_hi := if L_many then max_l else minR3 L_cap max_l
  have hl_le_hi : l ≤ l_hi := by
    have hm : l ≤ max_l := by dsimp only [max_l]; rw [nat_sub_eq, nat_sub_eq]; omega
    dsimp only [l_hi]
    rcases hL_in.2 with hmany | hcap
    · rw [hmany, ite_cond_true]; exact hm
    · cases L_many
      · rw [ite_cond_false, minR3_eq]; exact le_min hcap hm
      · rw [ite_cond_true]; exact hm
  have hl_hi_lt_N : l_hi < N := by
    have hm : max_l < N := by dsimp only [max_l]; rw [nat_sub_eq, nat_sub_eq]; omega
    dsimp only [l_hi]
    split_ifs
    · exact hm
    · rw [minR3_eq]; exact Nat.lt_of_le_of_lt (min_le_right _ _) hm
  have hble_llo : Nat.ble L_lo l_hi = true :=
    Nat.ble_eq_true_of_le (Nat.le_trans hL_in.1 hl_le_hi)
  rw [hble_llo, ite_cond_true] at hbranch
  simp only [Bool.and_eq_true] at hbranch
  obtain ⟨hbigS_br, hpiecesL⟩ := hbranch
  set ua := Nat.land (Nat.shiftLeft c_A A_cur) maskP
  set va := Nat.sub ua 1
  set vaNp := Nat.land va maskNp
  set uaNp := Nat.land ua maskNp
  have hua_eq : ua = (2 ^ A_cur * c_A) % 2 ^ P := by
    dsimp only [ua]; rw [hmaskP, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm]
  have hua1 : 1 ≤ ua := Nat.le_of_ble_eq_true hua1_b
  have hva_eq : va = ua - 1 := rfl
  have hvaNp_eq : vaNp = va % 2 ^ Np := by dsimp only [vaNp]; rw [hmaskNp, land_mask_eq_mod]
  have huaNp_eq : uaNp = ua % 2 ^ Np := by dsimp only [uaNp]; rw [hmaskNp, land_mask_eq_mod]
  have hSn'' : A_cur + (riseStep (riseStep n).2).1 = S' := by rw [← hA_eq]
  obtain ⟨_, hd1, _, hn2'_odd, _, _⟩ :=
    riseStep_algebra (n := (riseStep n').2) (by rw [hrs_n'_2]; exact (riseStep_algebra hn_odd).2.2.2.1)
  obtain ⟨hg1, _, _, _, _, _⟩ := riseStep_algebra hn2'_odd
  by_cases hS_big : start + width ≤ S'
  · have hW_le_3A : W ≤ 3 ^ A_cur := by
      obtain ⟨_, _, _, hn1'_odd, hn'0_eq, hstep1'⟩ := riseStep_algebra hn'_odd
      obtain ⟨_, _, _, _, hn1'_eq, _⟩ := riseStep_algebra hn1'_odd
      rw [hAn'] at hn'0_eq
      rw [hAn', hfe_n'] at hstep1'
      set n1' := (riseStep n').2
      set b' := (riseStep n1').1
      set m1' := (n' + 1) / 2 ^ A_cur
      set m2' := (n1' + 1) / 2 ^ b'
      have hm2'_pos : 0 < m2' := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn1'_eq
      have h2b' : 2 ^ b' ≤ n1' + 1 := by
        rw [hn1'_eq]; exact Nat.le_mul_of_pos_right _ hm2'_pos
      have hm1'_le : m1' ≤ 2 ^ l * 2 ^ (Np - A_cur - l) := by
        refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ A_cur)
        calc 2 ^ A_cur * m1' = n' + 1 := hn'0_eq.symm
          _ ≤ 2 ^ (N + G) := hn'_lt
          _ = 2 ^ (A_cur + (l + (Np - A_cur - l))) := by congr 1; omega
          _ = 2 ^ A_cur * (2 ^ l * 2 ^ (Np - A_cur - l)) := by rw [pow_add, pow_add]
      have hn1'_lt : n1' < 3 ^ A_cur * 2 ^ (Np - A_cur - l) := by
        apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ l)
        calc 2 ^ l * n1' < 2 ^ l * n1' + 1 := Nat.lt_succ_self _
          _ = 3 ^ A_cur * m1' := hstep1'
          _ ≤ 3 ^ A_cur * (2 ^ l * 2 ^ (Np - A_cur - l)) := Nat.mul_le_mul_left _ hm1'_le
          _ = 2 ^ l * (3 ^ A_cur * 2 ^ (Np - A_cur - l)) := by ring
      have hn1'_le : n1' + 1 ≤ 3 ^ A_cur * 2 ^ (Np - A_cur - L_lo) := by
        calc n1' + 1 ≤ 3 ^ A_cur * 2 ^ (Np - A_cur - l) := hn1'_lt
          _ ≤ 3 ^ A_cur * 2 ^ (Np - A_cur - L_lo) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      have hAb' : A_cur + b' = S' := by rw [← hAn']; exact hSn'
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ start)
      calc 2 ^ start * W = 2 ^ (start + width) := by rw [hW, pow_add]
        _ ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide) hS_big
        _ = 2 ^ A_cur * 2 ^ b' := by rw [← hAb', pow_add]
        _ ≤ 2 ^ A_cur * (n1' + 1) := Nat.mul_le_mul_left _ h2b'
        _ ≤ 2 ^ A_cur * (3 ^ A_cur * 2 ^ (Np - A_cur - L_lo)) := Nat.mul_le_mul_left _ hn1'_le
        _ = (2 ^ A_cur * 2 ^ (Np - A_cur - L_lo)) * 3 ^ A_cur := by ring
        _ = 2 ^ start * 3 ^ A_cur := by rw [← pow_add]; congr 2; omega
    have hcond_sw : Nat.ble (Nat.add start width) s_hi = true ∧
        (Nat.ble 23 A_cur || Nat.ble W (Nat.pow 3 A_cur)) = true := by
      rw [nat_add_eq, nat_pow_eq]
      exact ⟨Nat.ble_eq_true_of_le (by omega),
        Bool.or_eq_true_iff.mpr (Or.inr (Nat.ble_eq_true_of_le hW_le_3A))⟩
    rw [if_pos hcond_sw] at hbigS_br
    simp only [Bool.and_eq_true] at hbigS_br
    obtain ⟨hscan0, hscan1⟩ := hbigS_br
    set P' := max P (S' + 1)
    have hPP' : P ≤ P' := le_max_left _ _
    set ca' := pureInvOdd (3 ^ A_cur) P'
    set cs' := pureInvOdd (3 ^ S') P'
    have hca' : (3 ^ A_cur * ca') % 2 ^ P' = 1 :=
      (pureInvOdd_spec (three_pow_odd A_cur) P' (by omega)).1
    have hcs' : (3 ^ S' * cs') % 2 ^ P' = 1 :=
      (pureInvOdd_spec (three_pow_odd S') P' (by omega)).1
    have hua'_pos : 1 ≤ (2 ^ A_cur * ca') % 2 ^ P' := ua_pos_of_inv (by omega) hca'
    have hSl_ge : Np + width ≤ S' + l := by
      have := hL_in.1; omega
    have hcong' := r3_extract_cong hn'_odd (M := Np + width) (P := P')
      (by omega)
      (by rw [hAn', hrs_n'_2, hfe_n']; omega)
      (by rwa [hAn']) (by rwa [hSn']) (by rwa [hAn'])
    dsimp only at hcong'
    rw [hAn', hfe_n', hrs_n'_2, hSn''] at hcong'
    have hz2 : (2 ^ (l + d) * ((2 ^ S' * cs') % 2 ^ P')) % 2 ^ (Np + width) = 0 :=
      two_pow_mul_inv_mod_zero (by omega) (by omega)
    have hz3 : (2 ^ l * ((2 ^ S' * cs') % 2 ^ P')) % 2 ^ (Np + width) = 0 :=
      two_pow_mul_inv_mod_zero (by omega) hSl_ge
    have hL0 : (n' + 2 ^ l * ((2 ^ A_cur * ca') % 2 ^ P') + 2 ^ (l + d) * ((2 ^ S' * cs') % 2 ^ P')) %
        2 ^ (Np + width) = (n' + 2 ^ l * ((2 ^ A_cur * ca') % 2 ^ P')) % 2 ^ (Np + width) := by
      rw [Nat.add_mod, hz2, add_zero, Nat.mod_mod]
    have hR0 : (((2 ^ A_cur * ca') % 2 ^ P' - 1) + 2 ^ l * ((2 ^ S' * cs') % 2 ^ P')) %
        2 ^ (Np + width) = ((2 ^ A_cur * ca') % 2 ^ P' - 1) % 2 ^ (Np + width) := by
      rw [Nat.add_mod, hz3, add_zero, Nat.mod_mod]
    rw [hL0, hR0] at hcong'
    have hca_eqP : c_A % 2 ^ P = ca' % 2 ^ P := by
      apply inv_odd_unique hinvA
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hPP'), hca']
      exact Nat.mod_eq_of_lt (by have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega); omega)
    have hua_eqP : ((2 ^ A_cur * ca') % 2 ^ P') % 2 ^ P = ua := by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hPP'), hua_eq,
        Nat.mul_mod (2 ^ A_cur) ca', ← hca_eqP, ← Nat.mul_mod]
    have hdvdM_P : 2 ^ (Np + width) ∣ 2 ^ P := Nat.pow_dvd_pow 2 (by omega)
    have hua_M : ((2 ^ A_cur * ca') % 2 ^ P') % 2 ^ (Np + width) = ua % 2 ^ (Np + width) := by
      rw [← Nat.mod_mod_of_dvd _ hdvdM_P, hua_eqP]
    have hva_M : (((2 ^ A_cur * ca') % 2 ^ P') - 1) % 2 ^ (Np + width) = va % 2 ^ (Np + width) := by
      apply add_right_mod_cancel (z := 1) (Nat.one_le_pow _ 2 (by decide))
      rw [Nat.sub_add_cancel hua'_pos, show va + 1 = ua by omega, hua_M]
    have hcong2 : (n' + 2 ^ l * ua) % 2 ^ (Np + width) = va % 2 ^ (Np + width) := by
      rw [Nat.add_mod n', Nat.mul_mod (2 ^ l) ua, ← hua_M, ← Nat.mul_mod, ← Nat.add_mod,
        hcong', hva_M]
    obtain ⟨hn'_cand, hbor_w⟩ := window_borrow_r2 (by rw [hNp]; exact hn'_lt) hcong2
    have hm20_raw := borrow20_of_borrowW hw20 hbor_w
    set u_sh := Nat.shiftRight ua (Nat.sub Np l_hi)
    set idx := l_hi - l
    have hush_div : u_sh / 2 ^ idx = (2 ^ l * ua) / 2 ^ Np := by
      dsimp only [u_sh]
      rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        mul_two_pow_div_two_pow (by omega : l ≤ Np)]
      congr 2; change (Np - l_hi) + (l_hi - l) = Np - l; omega
    rw [← hush_div] at hm20_raw
    have hm20_symm :
        (va / 2 ^ Np) % 2 ^ 20 = (u_sh / 2 ^ idx) % 2 ^ 20 ∨
        ((va / 2 ^ Np) % 2 ^ 20 + 1048575) % 2 ^ 20 = (u_sh / 2 ^ idx) % 2 ^ 20 := by
      rcases hm20_raw with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    set l_cnt := Nat.add (Nat.sub l_hi L_lo) 1
    have hidx_lt : idx < l_cnt := by change l_hi - l < (l_hi - L_lo) + 1; omega
    have hhit := shiftAnd16_detect_hit (P := P) hidx_lt (by omega) hm20_symm
      (by rw [hmaskP] at hscan0; exact hscan0) (by rw [hmaskP] at hscan1; exact hscan1)
    unfold checkHitShiftedLargeS at hhit
    have hidx_ble : Nat.ble idx l_hi = true := Nat.ble_eq_true_of_le (by omega)
    rw [hidx_ble, ite_cond_true, valB_eq, valB_eq] at hhit
    have hl_rec : Nat.sub l_hi idx = l := by change l_hi - (l_hi - l) = l; omega
    rw [hl_rec] at hhit
    have hcand_eq :
        Nat.land (Nat.sub (Nat.add vaNp twoNp) (Nat.land (Nat.shiftLeft uaNp l) maskNp)) maskNp = n' := by
      rw [hmaskNp, land_mask_eq_mod, land_mask_eq_mod, hvaNp_eq, htwoNp,
        nat_sub_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]
      have hua_l : (uaNp * 2 ^ l) % 2 ^ Np = (2 ^ l * ua) % 2 ^ Np := by
        dsimp only [uaNp]; rw [hmaskNp, land_mask_eq_mod, mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hua_l, ← hn'_cand]
    rw [hcand_eq, htwoN] at hhit
    exact hgt_B (restoreR3_sound hhit hn_lt ht_le hdvd_t hn'1_eq)
  · -- Meet-in-the-middle handshake case: S' < start + width!
    have hS_lt_sw : S' < start + width := Nat.lt_of_not_ge hS_big
    set c_S := pureInvOdd (3 ^ S') P
    have hcS_P : (3 ^ S' * c_S) % 2 ^ P = 1 :=
      (pureInvOdd_spec (three_pow_odd S') P (by omega)).1
    set us_P := (2 ^ S' * c_S) % 2 ^ P
    have hM_le_P : start + l + width ≤ P := by omega
    have hMag : start + l + width ≤
        (riseStep n').1 + (riseStep (riseStep n').2).1 +
        (riseStep (riseStep (riseStep n').2).2).1 + fallExp n' + fallExp (riseStep n').2 := by
      have hrs3 : riseSum 3 n' = (riseStep n').1 + (riseStep (riseStep n').2).1 +
          (riseStep (riseStep (riseStep n').2).2).1 := by
        change _ + (_ + (_ + 0)) = _; omega
      rw [← hrs3, hfe_n', hrs_n'_2]
      have := hD_in.1
      omega
    have hcong := r3_extract_cong hn'_odd hM_le_P hMag
      (by rwa [hAn']) (by rwa [hSn']) (by rw [hAn', ← hua_eq]; exact hua1)
    dsimp only at hcong
    rw [hAn', hfe_n', hrs_n'_2, hSn''] at hcong
    rw [← hua_eq, ← hva_eq] at hcong
    obtain ⟨hn'_cand, hbor4⟩ :=
      window_borrow_r3 (N := Np) (by rw [hNp]; exact hn'_lt)
        (by have := hL_in.1; omega) hcong
    rw [← hW] at hbor4
    set keyL := ((va / 2 ^ (start + l)) % W + W - (ua / 2 ^ start) % W) % W
    set keyR := (((2 ^ d * us_P) / 2 ^ start) % W + W - (us_P / 2 ^ start) % W) % W
    have hW4 : 4 ≤ W := by
      rw [hW]; calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨htL_cases, htR_cases, hle1, hle2⟩ :=
      emit_keys_cover hW4 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hbor4
    set tL := targetKeyL W keyL keyR
    set tR := targetKeyR W keyL keyR
    set SW := max (start + width) (N + G)
    have hSW_le_P : SW ≤ P := by dsimp only [SW]; omega
    have hcS_SW : c_S % 2 ^ SW = pureInvOdd (3 ^ S') SW % 2 ^ SW := by
      apply inv_odd_unique
      · rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hSW_le_P), hcS_P]
        exact Nat.mod_eq_of_lt (by have : 2 ^ 1 ≤ 2 ^ SW := Nat.pow_le_pow_right (by decide) (by omega); omega)
      · exact (pureInvOdd_spec (three_pow_odd S') SW (by omega)).1
    set us_SW := (2 ^ S' * pureInvOdd (3 ^ S') SW) % 2 ^ SW
    have hus_mod_SW : us_P % 2 ^ SW = us_SW := by
      dsimp only [us_P, us_SW]
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hSW_le_P),
        Nat.mul_mod (2 ^ S') c_S, hcS_SW, ← Nat.mul_mod]
    have hus_div_W : ∀ x, ((2 ^ x * us_P) / 2 ^ start) % W = ((2 ^ x * us_SW) / 2 ^ start) % W := by
      intro x
      have hsw_le : start + width ≤ SW := le_max_left _ _
      rw [div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
        div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
        hW, ← pow_add]
      congr 1
      rw [Nat.mul_mod (2 ^ x) us_P, ← Nat.mod_mod_of_dvd us_P (Nat.pow_dvd_pow 2 hsw_le),
        hus_mod_SW, ← Nat.mul_mod]
    have hkeyR_eq : keyR = (((2 ^ d * us_SW) / 2 ^ start) % W + W - (us_SW / 2 ^ start) % W) % W := by
      dsimp only [keyR]
      have h0 := hus_div_W 0
      simp only [pow_zero, one_mul] at h0
      rw [hus_div_W d, h0]
    have hj_lt_tot : (S' - s_lo) / s_step < tot_j := by
      have hdiv_le : (S' - s_lo) / s_step ≤ (s_hi - s_lo) / s_step :=
        Nat.div_le_div_right (by omega)
      omega
    have halg_d := r3_alg_d_bound (by omega) hn_odd hn_lt hgeB1 hal_lt hsB_ab hsl_lt hL_in.1 ht_le ht_lt
    obtain ⟨d_eff, hdeff_16, hdeff_W, hdeff_Np, hchkR⟩ :=
      hSideR.2.2.2 S' d hs_lo hs_hi hs_mod (Nat.zero_le _) hj_lt_tot
        (by rw [← hNp, ← hstart]; exact hS_lt_sw) hD_in halg_d
    have hSW_Np : max (start + width) Np = SW := by dsimp only [SW]; rw [hNp]
    rw [← hNp, ← hstart, hSW_Np] at hdeff_W hdeff_Np hchkR
    rw [← hW] at hdeff_W hchkR
    rw [← hdilMask, ← hr', ← hkeyR_eq] at hchkR
    have hentryR : checkEntryR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' tR S' d_eff = true := by
      unfold checkKeyR at hchkR
      obtain ⟨hE0, hEW⟩ := Bool.and_eq_true_iff.mp hchkR
      rcases htR_cases with heqR | ⟨hk0, heqRW⟩
      · rwa [heqR]
      · change keyR = 0 at hk0
        rw [hk0] at hEW
        have hEW' : checkEntryR pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r' W S' d_eff = true := by
          rcases Bool.or_eq_true_iff.mp hEW with hbad | hgood
          · cases hbad
          · exact hgood
        rwa [heqRW]
    unfold piecesL3 at hpiecesL
    rw [valB_eq, valB_eq] at hpiecesL
    set span := 62 - width
    have hsp_pos : 0 < span := by omega
    set l_cnt := Nat.add (Nat.sub l_hi L_lo) 1
    have hdiv_le : l_cnt ≤ ((l_cnt + span - 1) / span) * span := by
      have h1 := Nat.div_add_mod (l_cnt + span - 1) span
      have h2 := Nat.mod_lt (l_cnt + span - 1) hsp_pos
      have h3 : span * ((l_cnt + span - 1) / span) = ((l_cnt + span - 1) / span) * span := Nat.mul_comm _ _
      omega
    have hj_lt : l - L_lo < l_cnt := by change l - L_lo < (l_hi - L_lo) + 1; omega
    have hpL := piecesL3Loop_at (va := va) (start := start) hW hmaskW (by omega) rfl
      ((l_cnt + span - 1) / span) (Nat.shiftRight va (Nat.add start L_lo)) L_lo l_cnt (l - L_lo)
      hj_lt hdiv_le (by rw [nat_shr_eq, nat_add_eq]) hpiecesL
    rw [show L_lo + (l - L_lo) = l by omega] at hpL
    have hua_s_eq : Nat.land (Nat.shiftRight ua start) maskW = (ua / 2 ^ start) % W := by
      rw [hmaskW, land_mask_eq_mod, ← hW, nat_shr_eq, Nat.shiftRight_eq_div_pow]
    have hsubL : ((va / 2 ^ (start + l)) % W +
        Nat.sub W (Nat.land (Nat.shiftRight ua start) maskW)) % W = keyL := by
      rw [hua_s_eq, nat_sub_eq]
      have hltW : (ua / 2 ^ start) % W < W := Nat.mod_lt _ (by rw [hW]; positivity)
      dsimp only [keyL]; congr 1; omega
    rw [hsubL] at hpL
    have htestL : testSideLKey pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
        ctzFuel twoN B T Np twoNp maskNp A_cur l vaNp uaNp tL = true := by
      rcases htL_cases with heq | ⟨hk1, heqW⟩
      · rw [heq]; exact hpL.1
      · rw [heqW]; exact hpL.2 hk1
    unfold testSideLKey at htestL
    simp only [valB_eq, Bool.and_eq_true] at htestL
    obtain ⟨hactL, hrun_or⟩ := htestL
    unfold checkEntryR at hentryR
    simp only [valB_eq, inactiveRaw_eq_not_activeRaw, Bool.and_eq_true] at hentryR
    obtain ⟨hbin0_R, hbin1_R⟩ := hentryR
    set entry := packEntryR3 d_eff S' tR
    have hsp_cont :
        b20Test pt.survPres (Nat.land (Nat.shiftRight tL 2) 524287) = true ∧
          survContains pt.surv (Nat.land (Nat.shiftRight tL 2) pt.dirMask) entry = true := by
      rcases bin_handshake hle1 hle2 with hb0 | hb1
      · rw [hb0] at hactL ⊢
        rw [hactL, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbin0_R
        exact hbin0_R
      · rw [hb1] at hactL ⊢
        cases hbeq10 : Nat.beq (Nat.shiftRight (Nat.add tR 2) 2) (Nat.shiftRight (Nat.sub tR 1) 2)
        · rw [hbeq10, Bool.false_or, hactL, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbin1_R
          exact hbin1_R
        · have heq10 := Nat.eq_of_beq_eq_true hbeq10
          rw [heq10] at hactL ⊢
          rw [hactL, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbin0_R
          exact hbin0_R
    rw [hsp_cont.1, Bool.not_true, Bool.false_or] at hrun_or
    have heval := survRun_sound hsp_cont.2 hrun_or
    have htR_le_W : tR ≤ 2 ^ width := by
      rw [← hW]
      rcases htR_cases with heqR | ⟨_, heqRW⟩
      · rw [heqR]; exact Nat.le_of_lt (Nat.mod_lt _ (by rw [hW]; positivity))
      · rw [heqRW]
    have hS16 : S' < 65536 := Nat.lt_of_le_of_lt hs_hi hSideR.2.2.1
    obtain ⟨_, hdec_tR, hdec_s, hdec_d⟩ := entry_pack_decode hw35 htR_le_W hS16 hdeff_16
    unfold evalSurvCollision at heval
    simp only [valB_eq] at heval
    rw [hdec_tR, hdec_s, hdec_d] at heval
    have hAS : A_cur < S' := by
      rw [← hA_eq]; have := (riseStep_algebra (riseStep_algebra hn_odd).2.2.2.1).1; omega
    have hguard : (Nat.blt A_cur S' && Nat.ble tR (Nat.add tL 1) && Nat.ble tL (Nat.add tR 2)) = true := by
      simp only [Bool.and_eq_true, nat_add_eq]
      exact ⟨⟨Nat.ble_eq_true_of_le hAS, Nat.ble_eq_true_of_le hle1⟩, Nat.ble_eq_true_of_le hle2⟩
    rw [hguard, cond_true] at heval
    obtain ⟨hcs_inv_beq, hrest_cand⟩ := Bool.and_eq_true_iff.mp heval
    have hcs_Np := powModAux_inv_cert hmaskNp hcs_inv_beq
    set c_s_code := invOddFast (powModAux maskNp 20 3 S' 1) maskNp Np
    have hNp_le_SW : Np ≤ SW := by rw [hNp]; exact le_max_right _ _
    have hcS_Np_eq : c_s_code % 2 ^ Np = pureInvOdd (3 ^ S') SW % 2 ^ Np := by
      apply inv_odd_unique hcs_Np
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hNp_le_SW),
        (pureInvOdd_spec (three_pow_odd S') SW (by omega)).1]
      exact Nat.mod_eq_of_lt (by have : 2 ^ 1 ≤ 2 ^ Np := Nat.pow_le_pow_right (by decide) (by omega); omega)
    have husNp_code : Nat.land (Nat.shiftLeft c_s_code S') maskNp = us_P % 2 ^ Np := by
      rw [hmaskNp, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm,
        Nat.mul_mod (2 ^ S') c_s_code, hcS_Np_eq, ← Nat.mul_mod]
      rw [← Nat.mod_mod_of_dvd us_P (Nat.pow_dvd_pow 2 hNp_le_SW), hus_mod_SW]
      dsimp only [us_SW]
      exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hNp_le_SW)).symm
    rw [husNp_code] at hrest_cand
    have hdeff_Np' : (2 ^ d_eff * (us_P % 2 ^ Np)) % 2 ^ Np = (2 ^ d * (us_P % 2 ^ Np)) % 2 ^ Np := by
      have hus_eq_Np : us_P % 2 ^ Np = us_SW % 2 ^ Np := by
        rw [← Nat.mod_mod_of_dvd us_P (Nat.pow_dvd_pow 2 hNp_le_SW), hus_mod_SW]
      rw [hus_eq_Np, hdeff_Np]
    have hcand_eq :
        Nat.land (Nat.add vaNp (Nat.shiftLeft (Nat.sub (Nat.add
          (Nat.land (Nat.sub (Nat.add (us_P % 2 ^ Np) twoNp)
            (Nat.land (Nat.shiftLeft (us_P % 2 ^ Np) d_eff) maskNp)) maskNp)
          twoNp) uaNp) l)) maskNp = n' := by
      rw [hmaskNp, land_mask_eq_mod, land_mask_eq_mod, land_mask_eq_mod,
        hvaNp_eq, huaNp_eq, htwoNp, nat_add_eq, nat_sub_eq, nat_add_eq, nat_sub_eq,
        nat_add_eq, nat_shl_eq, nat_shl_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        mul_comm (us_P % 2 ^ Np) (2 ^ d_eff), hdeff_Np',
        mul_comm (_ - _) (2 ^ l), ← hn'_cand]
    rw [hcand_eq, htwoN] at hrest_cand
    exact hgt_B (restoreR3_sound hrest_cand hn_lt ht_le hdvd_t hn'1_eq)

private lemma checkSideLCluster_sound {pt : R3Table}
    {dilMask r' ctzFuel N twoN B T Np twoNp maskNp P maskP L_lo L_cap : ℕ} {L_many : Bool}
    {s_hi start width W maskW A_base A_hi : ℕ}
    (h1base : 1 ≤ A_base) (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1) :
    ∀ (r_cnt A_cur c_A : ℕ),
      A_cur + 1 = A_base + r_cnt →
      (3 ^ A_cur * c_A) % 2 ^ P = 1 →
      checkSideLCluster pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
        ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
        s_hi start width W maskW A_hi r_cnt A_cur c_A = true →
      ∀ r < r_cnt, A_base + r < A_hi →
        ∃ c_r : ℕ, (3 ^ (A_base + r) * c_r) % 2 ^ P = 1 ∧
          checkSideLOneA pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
            ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
            s_hi start width W maskW (A_base + r) c_r = true
  | 0, _, _, _, _, _, _, hr, _ => by omega
  | r_cnt + 1, A_cur, c_A, hA_cur, hinv, hcl, r, hr_lt, hAr_hi => by
    dsimp only [checkSideLCluster] at hcl
    simp only [valB_eq, Bool.and_eq_true, Bool.or_eq_true] at hcl
    obtain ⟨hhead, htail⟩ := hcl
    rcases (by omega : r < r_cnt ∨ r = r_cnt) with hprev | rfl
    · have hA_ge2 : 2 ≤ A_cur := by omega
      have hc_prev : (3 ^ (Nat.sub A_cur 1) * Nat.land (Nat.mul 3 c_A) maskP) % 2 ^ P = 1 := by
        rw [hmaskP, land_mask_eq_mod, nat_mul_eq, nat_sub_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have : 3 ^ (A_cur - 1) * (3 * c_A) = 3 ^ A_cur * c_A := by
          conv_rhs => rw [show A_cur = (A_cur - 1) + 1 by omega, pow_succ]
          ring
        rw [this, hinv]
      exact checkSideLCluster_sound h1base hmaskP r_cnt (Nat.sub A_cur 1) _
        (by rw [nat_sub_eq]; omega) hc_prev htail r hprev hAr_hi
    · have hA_eq : A_base + r = A_cur := by omega
      rw [hA_eq] at hAr_hi ⊢
      rcases hhead with hbad | hone
      · have hblt_t : Nat.blt A_cur A_hi = true := Nat.ble_eq_true_of_le hAr_hi
        rw [hblt_t] at hbad; cases hbad
      · exact ⟨c_A, hinv, hone⟩

private lemma checkSideLLoop_sound {pt : R3Table}
    {dilMask r' ctzFuel N twoN B T G Np twoNp maskNp P maskP L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo s_hi start width W maskW A_lo A_hi A_step K_step stepMul : ℕ}
    (h8N : 8 ≤ N) (hNB18 : N + 18 ≤ B) (h1L : 1 ≤ L_lo) (hLN : L_lo ≤ N)
    (h1A : 1 ≤ A_lo) (hAN : A_hi ≤ N) (h1K : 1 ≤ K_step) (hKA : K_step ≤ A_step)
    (hw20 : 20 ≤ width) (hw35 : width ≤ 35) (h3T : 3 ^ T ≤ 2 ^ (T + G))
    (hdilMask : dilMask = Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1)
    (hr' : r' = Nat.sub pt.dilShift 2)
    (hNp : Np = N + G) (hP : P = Np + N + 128)
    (hstart : start = Np - L_lo) (hTGW : T + G + width ≤ L_lo + D_lo + (B + 1 - N))
    (htwoN : twoN = 2 ^ N) (htwoNp : twoNp = 2 ^ Np)
    (hmaskNp : maskNp = Nat.sub (Nat.shiftLeft 1 Np) 1)
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hstepMul : stepMul % 2 ^ P = 3 ^ A_step % 2 ^ P) :
    ∀ (cnt i_top A_blk c_blk : ℕ),
      cnt ≤ i_top + 1 →
      A_blk = A_lo + i_top * A_step + (K_step - 1) →
      (3 ^ A_blk * c_blk) % 2 ^ P = 1 →
      checkSideLLoop pt.surv pt.invDil pt.invPres pt.presMask pt.survPres pt.dirMask dilMask r'
        ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
        s_hi start width W maskW A_hi A_step K_step stepMul cnt A_blk c_blk = true →
      SideLDone pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi
        (i_top + 1 - cnt) (i_top + 1)
  | 0, _, _, _, _, _, _, _ => by
    unfold SideLDone
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlo hhi _ _ _; omega
  | cnt + 1, i_top, A_blk, c_blk, hcnt_le, hA_blk, hinv_blk, hloop => by
    dsimp only [checkSideLLoop] at hloop
    simp only [valB_eq, Bool.and_eq_true] at hloop
    obtain ⟨hcl, hrec⟩ := hloop
    unfold SideLDone
    intro D_cap s_lo s_step tot_j D_many h1s htot_j hSideR n t_sh hn_odd hn_lt hal_lt hsB_ab hsl_lt
      hL_in hD_in ht_le ht_lt A S' hA_lo hA_hi hA_mod hi_lo hi_hi hs_lo hs_hi hs_mod
    set idxA := (A - A_lo) / A_step
    set remA := (A - A_lo) % A_step
    have hA_decomp : A = A_lo + idxA * A_step + remA := by
      have hdm := Nat.div_add_mod (A - A_lo) A_step
      rw [mul_comm] at hdm
      change idxA * A_step + remA = A - A_lo at hdm
      omega
    rcases (by omega : idxA < i_top ∨ idxA = i_top) with hprev | hcur_i
    · have hi_top_pos : 1 ≤ i_top := by omega
      have hcnt_le' : cnt ≤ (i_top - 1) + 1 := by omega
      have hA_prev : Nat.sub A_blk A_step = A_lo + (i_top - 1) * A_step + (K_step - 1) := by
        rw [nat_sub_eq, hA_blk]
        have : i_top * A_step = (i_top - 1) * A_step + A_step := by
          conv_lhs => rw [show i_top = (i_top - 1) + 1 by omega, Nat.succ_mul]
        omega
      have hc_prev : (3 ^ (Nat.sub A_blk A_step) * Nat.land (Nat.mul stepMul c_blk) maskP) % 2 ^ P = 1 := by
        rw [hmaskP, land_mask_eq_mod, nat_mul_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          ← mul_assoc, Nat.mul_mod (_ * stepMul) c_blk, Nat.mul_mod (3 ^ _) stepMul, hstepMul,
          ← Nat.mul_mod (3 ^ _) (3 ^ A_step), ← pow_add, ← Nat.mul_mod]
        have hexp : Nat.sub A_blk A_step + A_step = A_blk := by
          rw [nat_sub_eq, hA_blk]
          have : A_step ≤ i_top * A_step := Nat.le_mul_of_pos_left _ hi_top_pos
          omega
        rw [hexp, hinv_blk]
      have ih := checkSideLLoop_sound h8N hNB18 h1L hLN h1A hAN h1K hKA hw20 hw35 h3T
        hdilMask hr' hNp hP hstart hTGW htwoN htwoNp hmaskNp hmaskP hW hmaskW hstepMul
        cnt (i_top - 1) (Nat.sub A_blk A_step) _ hcnt_le' hA_prev hc_prev hrec
      exact ih D_cap s_lo s_step tot_j D_many h1s htot_j hSideR n t_sh hn_odd hn_lt hal_lt hsB_ab hsl_lt
        hL_in hD_in ht_le ht_lt hA_lo hA_hi hA_mod
        (by change _ ≤ idxA; omega) (by change idxA < _; omega) hs_lo hs_hi hs_mod
    · set A_base := A_lo + i_top * A_step
      have hA_eq_base : A = A_base + remA := by rw [hA_decomp, hcur_i]
      obtain ⟨c_r, hinv_r, hone_r⟩ :=
        checkSideLCluster_sound (A_base := A_base) (by omega) hmaskP K_step A_blk c_blk
          (by dsimp only [A_base]; omega) hinv_blk hcl remA hA_mod (by rwa [← hA_eq_base])
      exact checkSideLOneA_sound h8N hNB18 h1L hLN (by omega) (by omega)
        hw20 hw35 h3T hdilMask hr' hNp hP hstart hTGW htwoN htwoNp hmaskNp hmaskP hW hmaskW
        hinv_r hone_r h1s htot_j hSideR hn_odd hn_lt hal_lt hsB_ab hsl_lt hL_in hD_in ht_le ht_lt
        hA_eq_base hs_lo hs_hi hs_mod

theorem CertSideL3.sound {pt : R3Table} {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo T G width A_lo A_hi A_step K_step s_hi lo hi : ℕ}
    (h : CertSideL3 pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi lo hi) :
    SideLDone pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi lo hi := by
  induction h with
  | @leaf i_lo i_hi hchk =>
    unfold checkSideLRange at hchk
    simp only [valB_eq, Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hchk
    rcases hchk with ⟨h8N, hNB18, h1L, hLN, _h1D, h1A, _hAlohi, hAN, h1K, hKA, hlo_hi, _htot, hcases⟩
    by_cases heq_lh : i_lo = i_hi
    · unfold SideLDone
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _; omega
    · rcases hcases with heq_b | hnonempty
      · exact False.elim (heq_lh (Nat.eq_of_beq_eq_true heq_b))
      · rcases hnonempty with ⟨hTGW, hw20, hw35, _h4D, _hDW, _hsh, hT20, h3T, _hAtop_lt, hinv_top, hodd_step, hloop⟩
        have hlt_lh : i_lo < i_hi := Nat.lt_of_le_of_ne (Nat.le_of_ble_eq_true hlo_hi) heq_lh
        set P := Nat.add (Nat.add (Nat.add N G) N) 128
        have hinv := powModAux_inv_cert (P := P) rfl hinv_top
        have hstep := powModAux_odd_eq (P := P) rfl hodd_step
        have h3T' : 3 ^ T ≤ 2 ^ (T + G) := by
          have := Nat.le_of_ble_eq_true h3T
          rwa [pow3Fast_eq (Nat.le_of_ble_eq_true hT20), nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq] at this
        have hTGW' : T + G + width ≤ L_lo + D_lo + (B + 1 - N) := by
          have := Nat.le_of_ble_eq_true hTGW
          simpa only [nat_add_eq, nat_sub_eq] using this
        have h1K' := Nat.le_of_ble_eq_true h1K
        have hres := checkSideLLoop_sound
          (Nat.le_of_ble_eq_true h8N) (Nat.le_of_ble_eq_true hNB18)
          (Nat.le_of_ble_eq_true h1L) (Nat.le_of_ble_eq_true hLN)
          (Nat.le_of_ble_eq_true h1A) (Nat.le_of_ble_eq_true hAN)
          h1K' (Nat.le_of_ble_eq_true hKA)
          (Nat.le_of_ble_eq_true hw20) (Nat.le_of_ble_eq_true hw35) h3T' rfl rfl rfl rfl rfl hTGW'
          (shl_one_eq_pow N) (shl_one_eq_pow (Nat.add N G)) rfl rfl
          (shl_one_eq_pow _) rfl hstep
          (Nat.sub i_hi i_lo) (i_hi - 1)
          (Nat.add (Nat.add A_lo (Nat.mul (Nat.sub i_hi 1) A_step)) (Nat.sub K_step 1)) _
          (by change i_hi - i_lo ≤ (i_hi - 1) + 1; omega)
          rfl hinv hloop
        rwa [show (i_hi - 1) + 1 - Nat.sub i_hi i_lo = i_lo by
          change (i_hi - 1) + 1 - (i_hi - i_lo) = i_lo; omega,
          show (i_hi - 1) + 1 = i_hi by omega] at hres
  | @join i_lo i_mid i_hi _ _ ih1 ih2 =>
    unfold SideLDone
    intro D_cap s_lo s_step tot_j D_many h1s htot_j hR n t_sh ho hN hal hsB hsl hL hD ht1 ht2 _A _S'
      hAlo hAhi hAmod hilo hihi hslo hshi hsmod
    by_cases hm : ((riseStep n).1 - t_sh - A_lo) / A_step < i_mid
    · exact ih1 D_cap s_lo s_step tot_j D_many h1s htot_j hR n t_sh ho hN hal hsB hsl hL hD ht1 ht2
        hAlo hAhi hAmod hilo hm hslo hshi hsmod
    · exact ih2 D_cap s_lo s_step tot_j D_many h1s htot_j hR n t_sh ho hN hal hsB hsl hL hD ht1 ht2
        hAlo hAhi hAmod (by omega) hihi hslo hshi hsmod

/-! ## Part 6: High-Level Combinators for Sub-Rectangles, Dual-Decimation, & Rectangle Trees -/

theorem subRect3_of_certs {pt : R3Table}
    {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    {T G width A_lo A_hi A_step K_step s_lo s_hi s_step tot_j tot_i : ℕ}
    (hst : 1 ≤ A_step ∧ 1 ≤ s_step)
    (htot : (s_hi - s_lo) / s_step + 1 ≤ tot_j ∧ (A_hi - A_lo + (A_step - 1)) / A_step ≤ tot_i)
    (hR : CertSideR3 pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step 0 tot_j)
    (hL : CertSideL3 pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi 0 tot_i) :
    ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step s_lo s_hi s_step := by
  have sR := CertSideR3.sound hR
  have sL := CertSideL3.sound hL
  intro n t_sh ho hN hal hsB hsl hL_in hD_in ht1 ht2 A S' hAlo hAhi hAmod hslo hshi hsmod
  have hi_lt : (A - A_lo) / A_step < tot_i := by
    have h1 : ((A - A_lo) / A_step + 1) * A_step ≤ (A_hi - A_lo) + (A_step - 1) := by
      have hdm := Nat.div_add_mod (A - A_lo) A_step
      have hrem : (A - A_lo) % A_step ≤ A_step - 1 :=
        Nat.le_sub_one_of_lt (Nat.mod_lt _ hst.1)
      rw [Nat.succ_mul, mul_comm _ A_step]; omega
    exact Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hst.1).mpr h1)) htot.2
  exact sL D_cap s_lo s_step tot_j D_many hst.2 htot.1 sR n t_sh ho hN hal hsB hsl hL_in hD_in ht1 ht2
    hAlo hAhi hAmod (Nat.zero_le _) hi_lt hslo hshi hsmod

theorem ValidSubRect3.widenS {N B L_lo L_cap L_cap' : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    {T G A_hi' A_step K_step s_lo s_hi s_step : ℕ}
    (hL : (L_many = true ∧ N + 19 - s_lo ≤ L_cap') ∨
          (L_many = false ∧ min L_cap (N + 19 - s_lo) ≤ L_cap'))
    (hA : min N s_hi ≤ A_hi')
    (hsub : ValidSubRect3 N B L_lo L_cap' false D_lo D_cap D_many T G 1 A_hi' A_step K_step s_lo s_hi s_step) :
    ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G 1 N A_step K_step s_lo s_hi s_step := by
  intro n t_sh ho hN hal hsB hsl hL_in hD_in ht_le ht_lt A S' hA_lo hA_N hA_mod hs_lo hs_hi hs_mod
  obtain ⟨_, _, _, hn1_odd, _, _⟩ := riseStep_algebra ho
  obtain ⟨hb1, _, _, _, _, _⟩ := riseStep_algebra hn1_odd
  have hA_lt_S : A < S' := by dsimp only [A, S']; omega
  have hA_hi' : A < A_hi' := by
    have : A < min N s_hi := Nat.lt_min.mpr ⟨hA_N, Nat.lt_of_lt_of_le hA_lt_S hs_hi⟩
    omega
  have hl_bound : fallExp n ≤ N + 19 - s_lo := by
    have hS_le : S' ≤ (riseStep n).1 + (riseStep (riseStep n).2).1 := by dsimp only [S', A]; omega
    omega
  have hL_in' : InBucketRange L_lo L_cap' false (fallExp n) := by
    refine ⟨hL_in.1, Or.inr ?_⟩
    rcases hL with ⟨_, h1⟩ | ⟨hLm_f, h2⟩
    · omega
    · rcases hL_in.2 with hLm_t | hcap
      · rw [hLm_f] at hLm_t; cases hLm_t
      · have : fallExp n ≤ min L_cap (N + 19 - s_lo) := le_min hcap hl_bound
        omega
  exact hsub n t_sh ho hN hal hsB hsl hL_in' hD_in ht_le ht_lt hA_lo hA_hi' hA_mod hs_lo hs_hi hs_mod

theorem ValidSubRect3.joinS {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    {T G A_lo A_hi A_step K_step s_lo s_mid s_hi s_step : ℕ}
    (halign : s_lo ≤ s_mid + 1 ∧ (s_mid + 1 - s_lo) % s_step = 0)
    (h1 : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step s_lo s_mid s_step)
    (h2 : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step (s_mid + 1) s_hi s_step) :
    ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step s_lo s_hi s_step := by
  intro n t_sh ho hN hal hsB hsl hL hD ht1 ht2 A S' hAlo hAhi hAmod hslo hshi hsmod
  by_cases hm : S' ≤ s_mid
  · exact h1 n t_sh ho hN hal hsB hsl hL hD ht1 ht2 hAlo hAhi hAmod hslo hm hsmod
  · have hge : s_mid + 1 ≤ S' := by omega
    have hsmod2 : (S' - (s_mid + 1)) % s_step = 0 := by
      obtain ⟨k1, hk1⟩ := Nat.dvd_of_mod_eq_zero hsmod
      obtain ⟨k2, hk2⟩ := Nat.dvd_of_mod_eq_zero halign.2
      have hsub : S' - (s_mid + 1) = s_step * (k1 - k2) := by
        rw [Nat.mul_sub_left_distrib, ← hk1, ← hk2]; omega
      rw [hsub, Nat.mul_mod_right]
    exact h2 n t_sh ho hN hal hsB hsl hL hD ht1 ht2 hAlo hAhi hAmod hge hshi hsmod2

theorem ValidSubRect3.joinA {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    {T G A_lo A_mid A_hi A_step K_step s_lo s_hi s_step : ℕ}
    (hmid : A_lo ≤ A_mid ∧ (A_mid - A_lo) % A_step = 0)
    (h1 : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_mid A_step K_step s_lo s_hi s_step)
    (h2 : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_mid A_hi A_step K_step s_lo s_hi s_step) :
    ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step s_lo s_hi s_step := by
  intro n t_sh ho hN hal hsB hsl hL hD ht1 ht2 A S' hAlo hAhi hAmod hslo hshi hsmod
  by_cases hm : A < A_mid
  · exact h1 n t_sh ho hN hal hsB hsl hL hD ht1 ht2 hAlo hm hAmod hslo hshi hsmod
  · have hge : A_mid ≤ A := Nat.le_of_not_lt hm
    have hmod2 : (A - A_mid) % A_step < K_step := by
      obtain ⟨k2, hk2⟩ := Nat.dvd_of_mod_eq_zero hmid.2
      have hdecomp : A - A_lo = (A - A_mid) + k2 * A_step := by
        rw [mul_comm]; omega
      rwa [hdecomp, Nat.add_mul_mod_self_right] at hAmod
    exact h2 n t_sh ho hN hal hsB hsl hL hD ht1 ht2 hge hAhi hmod2 hslo hshi hsmod

def ValidRect3 (N B L_lo L_cap : ℕ) (L_many : Bool) (D_lo D_cap : ℕ) (D_many : Bool) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N →
    (riseStep n).1 + fallExp n < N →
    (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ B →
    (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n < N + 20 →
    InBucketRange L_lo L_cap L_many (fallExp n) →
    InBucketRange D_lo D_cap D_many (fallExp (riseStep n).2) →
    riseSum 3 n ≤ B

/-- Empty high-`L` rectangle (`min B (N + 19 - L_lo) < s_min`): discharged with zero tables! -/
theorem validRect3_of_empty {N B s_min L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    (hNB : N ≤ B)
    (hs_min : min B (N + 19 - L_lo) < s_min ∧ 1 ≤ s_min ∧ 3 ^ (s_min - 1) < 2 ^ (B + 3 - N)) :
    ValidRect3 N B L_lo L_cap L_many D_lo D_cap D_many := by
  intro n ho hN hal hsB hsl hL _hD
  have hab_lt : (riseStep n).1 + (riseStep (riseStep n).2).1 < s_min := by
    have : (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ min B (N + 19 - L_lo) :=
      le_min hsB (by have := hL.1; omega)
    omega
  have h3s : 3 ^ ((riseStep n).1 + (riseStep (riseStep n).2).1) < 2 ^ (B + 3 - N) :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hs_min.2.2
  exact small_s_bound_r3 hNB ho hN (by omega) h3s

/-- Algebraically empty `(D, L)` rectangle (`1585 * min B (N + 19 - L_lo) ≤ 1000 * ((B - N) + L_lo + D_lo)`):
discharged directly from `r3_alg_d_bound` with zero tables! -/
theorem validRect3_of_alg_empty {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    (hNB : N ≤ B)
    (halg : 1585 * min B (N + 19 - L_lo) ≤ 1000 * ((B - N) + L_lo + D_lo)) :
    ValidRect3 N B L_lo L_cap L_many D_lo D_cap D_many := by
  intro n ho hN hal hsB hsl hL hD
  by_contra hgt
  have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt
  obtain ⟨ha1, _, _, _, _, _⟩ := riseStep_algebra ho
  have hlt := r3_alg_d_bound (T := 0) (t_sh := 0) hNB ho hN hgeB1 hal hsB hsl hL.1 (le_rfl) ha1
  dsimp only at hlt
  have h1 : 1585 * min (min B (N + 19 - L_lo)) (((riseStep n).1 - 0 + (riseStep (riseStep n).2).1) + 0) ≤
      1585 * min B (N + 19 - L_lo) :=
    Nat.mul_le_mul_left _ (min_le_left _ _)
  have h2 : 1000 * ((B - N) + L_lo + D_lo) ≤ 1000 * ((B - N) + L_lo + fallExp (riseStep n).2) :=
    Nat.mul_le_mul_left _ (by have := hD.1; omega)
  omega

/-- Algebraically empty sub-rectangle (`1585 * min (min B (N + 19 - L_lo)) (s_hi + T) ≤ 1000 * ((B - N) + L_lo + D_lo)`). -/
theorem subRect3_of_alg_empty {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    {T G A_lo A_hi A_step K_step s_lo s_hi s_step : ℕ}
    (hNB : N ≤ B)
    (halg : 1585 * min (min B (N + 19 - L_lo)) (s_hi + T) ≤ 1000 * ((B - N) + L_lo + D_lo)) :
    ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step s_lo s_hi s_step := by
  intro n t_sh ho hN hal hsB hsl hL hD ht_le ht_lt _A S' _hAlo _hAhi _hAmod _hslo hshi _hsmod
  by_contra hgt
  have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt
  have hlt := r3_alg_d_bound hNB ho hN hgeB1 hal hsB hsl hL.1 ht_le ht_lt
  dsimp only at hlt
  have hmin_le : min (min B (N + 19 - L_lo)) (S' + T) ≤ min (min B (N + 19 - L_lo)) (s_hi + T) :=
    le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by omega))
  have h1 : 1585 * min (min B (N + 19 - L_lo)) (S' + T) ≤
      1585 * min (min B (N + 19 - L_lo)) (s_hi + T) :=
    Nat.mul_le_mul_left _ hmin_le
  have h2 : 1000 * ((B - N) + L_lo + D_lo) ≤ 1000 * ((B - N) + L_lo + fallExp (riseStep n).2) :=
    Nat.mul_le_mul_left _ (by have := hD.1; omega)
  omega

/-- Auxiliary 2-rise cap on the first valley `n₁ = (riseStep n).2` rules out `(riseStep n).1 < K`
on all rectangles with `fallExp n ≥ L_lo`. -/
theorem small_a_r3_of_r2 {N B L_lo K N1 B1 : ℕ}
    (h : 2 ≤ K ∧ 1 ≤ L_lo ∧ N ≤ (K - 1) + L_lo + N1 ∧
         3 ^ (K - 1) ≤ 2 ^ ((K - 1) + L_lo + N1 - N) ∧ (K - 1) + B1 ≤ B)
    (hR2 : CertTurboRange2 N1 B1 0 N1) :
    ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → L_lo ≤ fallExp n → (riseStep n).1 < K →
      riseSum 3 n ≤ B := by
  have hv2 : RiseCap.Valid 2 N1 B1 := validRange2_to_valid (CertTurboRange2.sound hR2)
  rcases h with ⟨h2K, h1L, hN_le, h3pow, hB_le⟩
  set am := K - 1
  intro n hn_odd hn_lt hl_lo ha_lt
  obtain ⟨ha1, _, _, hn1_odd, hn_eq, hstep1⟩ := riseStep_algebra hn_odd
  set a := (riseStep n).1
  set l := fallExp n
  set n1 := (riseStep n).2
  have ha_le : a ≤ am := by omega
  have hstep_mul : 2 ^ a * (2 ^ l * n1 + 1) ≤ 3 ^ a * 2 ^ N := by
    calc 2 ^ a * (2 ^ l * n1 + 1)
        = 2 ^ a * (3 ^ a * ((n + 1) / 2 ^ a)) := by rw [hstep1]
      _ = 3 ^ a * (2 ^ a * ((n + 1) / 2 ^ a)) := by ring
      _ = 3 ^ a * (n + 1) := by rw [← hn_eq]
      _ ≤ 3 ^ a * 2 ^ N := Nat.mul_le_mul_left _ hn_lt
  have hn1_mul : 2 ^ (am + L_lo) * n1 < 2 ^ (am + L_lo) * 2 ^ N1 := by
    calc 2 ^ (am + L_lo) * n1
        = 2 ^ (am - a) * (2 ^ a * (2 ^ L_lo * n1)) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
          congr 2; omega
      _ ≤ 2 ^ (am - a) * (2 ^ a * (2 ^ l * n1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl_lo)))
      _ < 2 ^ (am - a) * (2 ^ a * (2 ^ l * n1 + 1)) := by
          have : 0 < 2 ^ (am - a) * 2 ^ a := by positivity
          nlinarith
      _ ≤ 2 ^ (am - a) * (3 ^ a * 2 ^ N) := Nat.mul_le_mul_left _ hstep_mul
      _ ≤ 3 ^ (am - a) * (3 ^ a * 2 ^ N) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ am * 2 ^ N := by
          rw [← mul_assoc, ← pow_add, show am - a + a = am by omega]
      _ ≤ 2 ^ (am + L_lo + N1 - N) * 2 ^ N := Nat.mul_le_mul_right _ h3pow
      _ = 2 ^ (am + L_lo) * 2 ^ N1 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
  have hn1_lt : n1 < 2 ^ N1 := Nat.lt_of_mul_lt_mul_left hn1_mul
  have hr2 := hv2 n1 hn1_odd hn1_lt
  change a + riseSum 2 n1 ≤ B
  omega

/-- Unshifted `T = 0` rectangle: no clamped `S' = s_min` boundary needed! -/
theorem validRect3_of_T0 {N B s_min s_hi L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool}
    (hNB : N ≤ B) (hs_min : 1 ≤ s_min ∧ 3 ^ (s_min - 1) < 2 ^ (B + 3 - N) ∧ min B (N + 19 - L_lo) ≤ s_hi)
    (hgrid : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many 0 0 1 N 1 1 s_min s_hi 1) :
    ValidRect3 N B L_lo L_cap L_many D_lo D_cap D_many := by
  intro n ho hN hal hsB hsl hL hD
  obtain ⟨ha1, hl1, _, _, _, _⟩ := riseStep_algebra ho
  set a := (riseStep n).1
  set b := (riseStep (riseStep n).2).1
  by_cases hsm : a + b < s_min
  · have h3s : 3 ^ (a + b) < 2 ^ (B + 3 - N) :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : a + b ≤ s_min - 1)) hs_min.2.1
    exact small_s_bound_r3 hNB ho hN (by omega) h3s
  · have hshi_ab : a + b ≤ s_hi := le_trans (le_min hsB (by have := hL.1; omega)) hs_min.2.2
    exact hgrid n 0 ho hN hal hsB hsl hL hD (le_rfl) ha1
      (by omega) (by omega) (by rw [Nat.mod_one]; decide) (by omega) (by omega) (Nat.mod_one _)

/-- Shifted `T > 0` (`K = 1`) rectangle: combines `(T + 1)`-grid sub-rectangle with clamped `S' = s_min`! -/
theorem validRect3_of_shifted {N B s_min s_hi L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {T G : ℕ}
    (hNB : N ≤ B) (hs_min : 2 ≤ s_min ∧ 3 ^ (s_min - 1) < 2 ^ (B + 3 - N) ∧ min B (N + 19 - L_lo) ≤ s_hi)
    (hgrid : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G 1 N (T + 1) 1 s_min s_hi 1)
    (hclamp : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G 2 s_min 1 1 s_min s_min 1) :
    ValidRect3 N B L_lo L_cap L_many D_lo D_cap D_many := by
  intro n ho hN hal hsB hsl hL hD
  obtain ⟨ha1, hl1, _, hn1_odd, _, _⟩ := riseStep_algebra ho
  obtain ⟨hb1, _, _, _, _, _⟩ := riseStep_algebra hn1_odd
  set a := (riseStep n).1
  set b := (riseStep (riseStep n).2).1
  by_cases hsm : a + b < s_min
  · have h3s : 3 ^ (a + b) < 2 ^ (B + 3 - N) :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : a + b ≤ s_min - 1)) hs_min.2.1
    exact small_s_bound_r3 hNB ho hN (by omega) h3s
  · set t_std := (a - 1) % (T + 1)
    have ht_std_le : t_std ≤ T := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos T))
    have ht_std_lt : t_std < a := by
      have : t_std ≤ a - 1 := Nat.mod_le (a - 1) (T + 1)
      omega
    by_cases hS_std : s_min ≤ (a - t_std) + b
    · have hmod_grid : ((a - t_std) - 1) % (T + 1) < 1 := by
        have hdm := Nat.div_add_mod (a - 1) (T + 1)
        have hsub : (a - t_std) - 1 = (T + 1) * ((a - 1) / (T + 1)) := by omega
        rw [hsub, Nat.mul_mod_right]; decide
      have hshi_ab : a + b ≤ s_hi := le_trans (le_min hsB (by have := hL.1; omega)) hs_min.2.2
      exact hgrid n t_std ho hN hal hsB hsl hL hD ht_std_le ht_std_lt
        (by omega) (by omega) hmod_grid hS_std (by omega) (Nat.mod_one _)
    · set t_sh := a + b - s_min
      have ht_sh_lt_std : t_sh < t_std := by omega
      have hb_le : b ≤ s_min - 2 := by omega
      have ht_sh_lt_a : t_sh < a := by omega
      exact hclamp n t_sh ho hN hal hsB hsl hL hD (by omega) ht_sh_lt_a
        (by omega) (by omega) (by rw [Nat.mod_one]; decide) (by omega) (by omega) (Nat.mod_one _)

/-- Dual-Decimated (`K ≥ 2`, `T = M * K + (K - 2)`) shifted rectangle:
for `(riseStep n).1 ≥ K`, simultaneously places `(A - 1) % (M * K) < K` on Side L
and `(S' - s_min) % K = 0` on Side R (or clamps to `S' = s_min`). -/
theorem validRect3_of_dual_shifted {N B s_min s_hi L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {T G M K : ℕ}
    (hNB : N ≤ B)
    (hMK : 2 ≤ K ∧ 1 ≤ M ∧ T = M * K + (K - 2))
    (hs_min : 2 ≤ s_min ∧ 3 ^ (s_min - 1) < 2 ^ (B + 3 - N) ∧ min B (N + 19 - L_lo) ≤ s_hi)
    (hsmall_a : ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → L_lo ≤ fallExp n → (riseStep n).1 < K →
      riseSum 3 n ≤ B)
    (hgrid : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G 1 N (M * K) K s_min s_hi K)
    (hclamp : ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G 2 s_min 1 1 s_min s_min 1) :
    ValidRect3 N B L_lo L_cap L_many D_lo D_cap D_many := by
  rcases hMK with ⟨h2K, h1M, hT_eq⟩
  intro n ho hN hal hsB hsl hL hD
  obtain ⟨ha1, hl1, _, hn1_odd, _, _⟩ := riseStep_algebra ho
  obtain ⟨hb1, _, _, _, _, _⟩ := riseStep_algebra hn1_odd
  set a := (riseStep n).1
  set b := (riseStep (riseStep n).2).1
  by_cases ha_lt_K : a < K
  · exact hsmall_a n ho hN hL.1 ha_lt_K
  · have ha_ge_K : K ≤ a := Nat.le_of_not_lt ha_lt_K
    by_cases hsm : a + b < s_min
    · have h3s : 3 ^ (a + b) < 2 ^ (B + 3 - N) :=
        Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : a + b ≤ s_min - 1)) hs_min.2.1
      exact small_s_bound_r3 hNB ho hN (by omega) h3s
    · set stepA := M * K
      have hK_le_stepA : K ≤ stepA := by
        dsimp only [stepA]; calc K = 1 * K := (one_mul K).symm
          _ ≤ M * K := Nat.mul_le_mul_right K h1M
      have hstepA_pos : 0 < stepA := by omega
      set q := (a - 1) / stepA
      set r0 := (a - 1) % stepA
      have hr0_lt : r0 < stepA := Nat.mod_lt _ hstepA_pos
      have hdm : stepA * q + r0 = a - 1 := Nat.div_add_mod (a - 1) stepA
      have hex_ttop : ∃ t_top q' : ℕ,
          t_top + (K - 1) ≤ T ∧
          t_top + (K - 1) < a ∧
          (a - 1) - t_top = stepA * q' + (K - 1) := by
        by_cases hr0_ge : K - 1 ≤ r0
        · refine ⟨r0 - (K - 1), q, ?_, ?_, ?_⟩
          · omega
          · omega
          · omega
        · rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
          · exfalso
            rw [hq0, mul_zero, zero_add] at hdm
            omega
          · have hq_split : stepA * q = stepA * (q - 1) + stepA := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.mul_succ]
            refine ⟨r0 + stepA - (K - 1), q - 1, ?_, ?_, ?_⟩
            · omega
            · omega
            · omega
      obtain ⟨t_top, q', httop_T, httop_a, httop_eq⟩ := hex_ttop
      by_cases hStop : s_min ≤ (a - t_top) + b
      · set S_top := (a - t_top) + b
        set δ := (S_top - s_min) % K
        have hδ_lt : δ < K := Nat.mod_lt _ (by omega)
        have hδ_le_Stop : δ ≤ S_top - s_min := Nat.mod_le _ K
        set t_sh := t_top + δ
        have ht_le : t_sh ≤ T := by omega
        have ht_lt : t_sh < a := by omega
        have hA_mod : ((a - t_sh) - 1) % stepA < K := by
          have hsub : (a - t_sh) - 1 = (K - 1 - δ) + q' * stepA := by
            rw [mul_comm]; omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        have hS_ge : s_min ≤ (a - t_sh) + b := by
          dsimp only [S_top, t_sh] at hδ_le_Stop ⊢; omega
        have hS_le : (a - t_sh) + b ≤ s_hi := by
          have hab_hi : a + b ≤ s_hi := le_trans (le_min hsB (by have := hL.1; omega)) hs_min.2.2
          omega
        have hS_mod : (((a - t_sh) + b) - s_min) % K = 0 := by
          have hdmS := Nat.div_add_mod (S_top - s_min) K
          have hlhs_eq : ((a - t_sh) + b) - s_min = (S_top - s_min) - δ := by
            dsimp only [S_top, t_sh]; omega
          have hsubS : (S_top - s_min) - δ = K * ((S_top - s_min) / K) := by
            omega
          rw [hlhs_eq, hsubS, Nat.mul_mod_right]
        exact hgrid n t_sh ho hN hal hsB hsl hL hD ht_le ht_lt
          (by omega) (by omega) hA_mod hS_ge hS_le hS_mod
      · set t_sh := a + b - s_min
        have ht_lt_top : t_sh < t_top := by omega
        have ha_ttop_ge : K ≤ a - t_top := by omega
        have hb_le : b ≤ s_min - 3 := by omega
        exact hclamp n t_sh ho hN hal hsB hsl hL hD (by omega) (by omega)
          (by omega) (by omega) (by rw [Nat.mod_one]; decide) (by omega) (by omega) (Nat.mod_one _)

theorem ValidRect3.joinL {N B L_lo L_mid L_cap2 : ℕ}
    {D_lo D_cap : ℕ} {D_many : Bool} (hmid : 1 ≤ L_mid)
    (h1 : ValidRect3 N B L_lo (L_mid - 1) false D_lo D_cap D_many)
    (h2 : ValidRect3 N B L_mid L_cap2 true D_lo D_cap D_many) :
    ValidRect3 N B L_lo 1 true D_lo D_cap D_many := by
  intro n ho hN hal hsB hsl hL hD
  by_cases hm : fallExp n < L_mid
  · exact h1 n ho hN hal hsB hsl ⟨hL.1, Or.inr (by omega)⟩ hD
  · exact h2 n ho hN hal hsB hsl ⟨Nat.le_of_not_lt hm, Or.inl rfl⟩ hD

theorem ValidRect3.joinD {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_mid D_cap2 : ℕ} (hmid : 1 ≤ D_mid)
    (h1 : ValidRect3 N B L_lo L_cap L_many D_lo (D_mid - 1) false)
    (h2 : ValidRect3 N B L_lo L_cap L_many D_mid D_cap2 true) :
    ValidRect3 N B L_lo L_cap L_many D_lo 1 true := by
  intro n ho hN hal hsB hsl hL hD
  by_cases hm : fallExp (riseStep n).2 < D_mid
  · exact h1 n ho hN hal hsB hsl hL ⟨hD.1, Or.inr (by omega)⟩
  · exact h2 n ho hN hal hsB hsl hL ⟨Nat.le_of_not_lt hm, Or.inl rfl⟩

theorem validR3_of_cutoffs_and_rect {N B : ℕ}
    (hcut : CertCutoffRange3 N B 0 N)
    (hrect : ValidRect3 N B 1 1 true 1 1 true) :
    RiseCap.Valid 3 N B := by
  have hNB18 := CertCutoffRange3.nb18 hcut
  have scut := CertCutoffRange3.sound hcut
  intro n ho hN
  obtain ⟨ha1, hl1, _, hn1_odd, hn_eq, _⟩ := riseStep_algebra ho
  obtain ⟨_, hd1, _, _, _, _⟩ := riseStep_algebra hn1_odd
  have ha_le_N : (riseStep n).1 ≤ N := by
    have hdvd : 2 ^ (riseStep n).1 ∣ (n + 1) := ⟨_, hn_eq⟩
    have hle : 2 ^ (riseStep n).1 ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt : 2 ^ (riseStep n).1 < 2 ^ (N + 1) := by
      rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  by_cases hal : N ≤ (riseStep n).1 + fallExp n
  · exact scut n ho hN ha1 ha_le_N (Or.inr (Or.inl hal))
  · by_cases hsl : N + 20 ≤ (riseStep n).1 + (riseStep (riseStep n).2).1 + fallExp n
    · exact scut n ho hN ha1 ha_le_N (Or.inr (Or.inr hsl))
    · exact hrect n ho hN (Nat.lt_of_not_ge hal) (by omega) (Nat.lt_of_not_ge hsl) ⟨hl1, Or.inl rfl⟩ ⟨hd1, Or.inl rfl⟩

end Collatz.RiseCapsStaticR3
