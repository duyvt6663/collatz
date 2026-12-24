import Collatz.MCycles.SimdPyramidKernel
import Collatz.MCycles.Capacity
import Collatz.FourRise.Arithmetic

/-!
# Soundness of `Nat.rec`-Only Parity-Tree & 96-Bit SIMD Multi-Rise Verifier

Proves `CertTreeRange.sound`, connecting `Collatz.MCycles.SimdPyramidKernel.CertTreeRange`
directly to `Collatz.MCycles.RiseCap.Valid`:
1. `stateTotal`: exact conserved quantity along `T₁` steps (`j + oddStepsInBlocks rem (oddPart z)`).
2. `isNodePruned_sound`: subadditivity pruning (`L ≤ rc → oddStepsInBlocks L y + (rc - L) ≤ oddStepsInBlocks rc y`)
   and single-rise bit-length pruning (`y < 2^h → oddStepsInBlocks 1 y ≤ h`).
3. 96-bit SWAR lane projection (`lane96`) via `Nat.testBit`, carry-free addition, and 0/1-mask
   constant multiplication (`mul_bit_lane96`), establishing `simd96Loop_sound` and `walkParityTree_sound`.
-/

namespace Collatz.MCycles.SimdPyramid

set_option maxHeartbeats 800000
set_option maxRecDepth 120000

open Collatz.MCycles Collatz.MCycles.SimdPyramidKernel

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_shiftLeft_one (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n; rw [Nat.shiftLeft_eq, one_mul]
private lemma ble_eq_false_iff (a b : ℕ) : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega
private lemma blt_eq_false_iff (a b : ℕ) : Nat.blt a b = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; omega
private lemma land_lt_right {a b c : ℕ} (hb : b < c) : Nat.land a b < c :=
  lt_of_le_of_lt Nat.and_le_right hb
private lemma bit_land_mul {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : Nat.land a b = a * b := by
  change a &&& b = a * b
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> rfl

/-- Every 30-bit packed record `rc + (nc <<< 10) + (bc <<< 20)` in `packedCaps` is a valid `RiseCap`. -/
def PackedCapsValid : ℕ → ℕ → Prop
  | 0, _ => True
  | cnt + 1, packed =>
    if packed = 0 then True
    else
      RiseCap.Valid ⟨packed % 1024, (packed / 2 ^ 10) % 1024, (packed / 2 ^ 20) % 1024⟩ ∧
      PackedCapsValid cnt (packed / 2 ^ 30)

@[simp] private lemma forceB_eq (x : ℕ) (k : ℕ → Bool) : forceB x k = k x := by
  unfold forceB; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

@[simp] private lemma forceN_eq (x : ℕ) (k : ℕ → ℕ) : forceN x k = k x := by
  unfold forceN; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

/-! ## Section 1: Unique Odd-Part Factorization & `T₁` Step Invariance -/

private lemma eq_of_two_pow_mul_odd {a b q₁ q₂ : ℕ}
    (h₁ : q₁ % 2 = 1) (h₂ : q₂ % 2 = 1) (heq : 2 ^ a * q₁ = 2 ^ b * q₂) :
    a = b ∧ q₁ = q₂ := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at heq; exact ⟨rfl, heq⟩
    | succ b => rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      obtain ⟨hab, hq⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq)
      exact ⟨hab ▸ rfl, hq⟩

/-- Odd part of a positive integer `z`: `z / 2^{v₂(z)}`. -/
def oddPart (z : ℕ) : ℕ := z / 2 ^ padicValNat 2 z

private lemma two_pow_mul_oddPart {z : ℕ} (hz : 0 < z) :
    2 ^ padicValNat 2 z * oddPart z = z ∧ oddPart z % 2 = 1 :=
  Collatz.FourRise.factor hz

private lemma oddPart_odd {z : ℕ} (hz : 0 < z) : oddPart z % 2 = 1 :=
  (two_pow_mul_oddPart hz).2

private lemma oddPart_le (z : ℕ) : oddPart z ≤ z := Nat.div_le_self _ _

private lemma oddPart_of_odd {z : ℕ} (ho : z % 2 = 1) : oddPart z = z := by
  obtain ⟨hm, hodd⟩ := two_pow_mul_oddPart (by omega : 0 < z)
  have hz0 : z = 2 ^ 0 * z := by simp
  exact (eq_of_two_pow_mul_odd hodd ho (hm.trans hz0)).2

private lemma oddPart_div_two {z : ℕ} (hz : 0 < z) (he : z % 2 = 0) :
    oddPart (z / 2) = oddPart z := by
  obtain ⟨hm1, ho1⟩ := two_pow_mul_oddPart (by omega : 0 < z / 2)
  obtain ⟨hm2, ho2⟩ := two_pow_mul_oddPart hz
  have hcomb : 2 ^ (padicValNat 2 (z / 2) + 1) * oddPart (z / 2) = 2 ^ padicValNat 2 z * oddPart z := by
    rw [pow_succ', mul_assoc, hm1]; omega
  exact (eq_of_two_pow_mul_odd ho1 ho2 hcomb).2

private lemma riseLen_pos_and_factor {z : ℕ} (ho : z % 2 = 1) :
    1 ≤ riseLen z ∧
    2 ^ riseLen z * ((z + 1) / 2 ^ riseLen z) = z + 1 ∧
    ((z + 1) / 2 ^ riseLen z) % 2 = 1 := by
  obtain ⟨hm, hq⟩ := Collatz.FourRise.factor (show 0 < z + 1 by omega)
  change 2 ^ riseLen z * ((z + 1) / 2 ^ riseLen z) = z + 1 at hm
  change ((z + 1) / 2 ^ riseLen z) % 2 = 1 at hq
  have hpos : 1 ≤ riseLen z := by
    rcases Nat.eq_zero_or_pos (riseLen z) with h0 | hp
    · rw [h0] at hm hq; simp at hm hq; omega
    · exact hp
  exact ⟨hpos, hm, hq⟩

private lemma nextValley_odd {z : ℕ} (ho : z % 2 = 1) : nextValley z % 2 = 1 := by
  obtain ⟨hp, hm, hq⟩ := riseLen_pos_and_factor ho
  unfold nextValley; dsimp only
  have h3 : 3 ≤ 3 ^ riseLen z :=
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ riseLen z := Nat.pow_le_pow_right (by decide) hp
  have hq1 : 1 ≤ (z + 1) / 2 ^ riseLen z := by
    by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; rw [h0, mul_zero] at hm; omega
  have hprod : 3 ≤ 3 ^ riseLen z * ((z + 1) / 2 ^ riseLen z) := Nat.mul_le_mul h3 hq1
  exact (Collatz.FourRise.factor (by omega)).2

private lemma oddStepsInBlocks_ge_r : ∀ (r z : ℕ), z % 2 = 1 → r ≤ oddStepsInBlocks r z
  | 0, _, _ => Nat.zero_le _
  | r + 1, z, ho => by
    unfold oddStepsInBlocks
    have h1 := (riseLen_pos_and_factor ho).1
    have h2 := oddStepsInBlocks_ge_r r (nextValley z) (nextValley_odd ho)
    omega

private lemma oddStepsInBlocks_subadd :
    ∀ (L r z : ℕ), z % 2 = 1 → L ≤ r → oddStepsInBlocks L z + (r - L) ≤ oddStepsInBlocks r z
  | 0, r, z, ho, _ => by
    simp only [oddStepsInBlocks, zero_add, Nat.sub_zero]
    exact oddStepsInBlocks_ge_r r z ho
  | L + 1, 0, _, _, h => by omega
  | L + 1, r + 1, z, ho, h => by
    simp only [oddStepsInBlocks, Nat.succ_sub_succ_eq_sub]
    have ih := oddStepsInBlocks_subadd L r (nextValley z) (nextValley_odd ho) (by omega)
    omega

private lemma oddStepsInBlocks_mono {L r z : ℕ} (ho : z % 2 = 1) (hLr : L ≤ r) :
    oddStepsInBlocks L z ≤ oddStepsInBlocks r z := by
  have := oddStepsInBlocks_subadd L r z ho hLr; omega

private lemma oddStepsInBlocks_one_le {z h : ℕ} (ho : z % 2 = 1) (hlt : z < 2 ^ h) :
    oddStepsInBlocks 1 z ≤ h := by
  simp only [oddStepsInBlocks, add_zero]
  obtain ⟨_, hm, _⟩ := riseLen_pos_and_factor ho
  have hq1 : 0 < (z + 1) / 2 ^ riseLen z := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hm; omega
  have hpow : 2 ^ riseLen z ≤ 2 ^ h := by
    calc 2 ^ riseLen z ≤ 2 ^ riseLen z * ((z + 1) / 2 ^ riseLen z) :=
          Nat.le_mul_of_pos_right _ hq1
      _ = z + 1 := hm
      _ ≤ 2 ^ h := hlt
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

private lemma step_odd_blocks {r z : ℕ} (ho : z % 2 = 1) (hr : 1 ≤ r) :
    let z' := (3 * z + 1) / 2
    oddStepsInBlocks r z =
      if z' % 2 = 0 then 1 + oddStepsInBlocks (r - 1) (oddPart z')
      else 1 + oddStepsInBlocks r z' := by
  dsimp only
  set z' := (3 * z + 1) / 2
  obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 1 r₀]
  obtain ⟨hpos, hm, hq⟩ := riseLen_pos_and_factor ho
  obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le hpos
  rw [Nat.add_comm 1 a'] at ha'
  set q := (z + 1) / 2 ^ riseLen z
  have hz'1 : z' + 1 = 2 ^ a' * (3 * q) := by
    have h2 : 2 * (z' + 1) = 3 * (z + 1) := by dsimp only [z']; omega
    have h3 : 3 * (z + 1) = 2 * (2 ^ a' * (3 * q)) := by
      rw [← hm, ha', pow_succ']; ring
    omega
  obtain ⟨hm', hq'⟩ := Collatz.FourRise.factor (show 0 < z' + 1 by omega)
  change 2 ^ riseLen z' * ((z' + 1) / 2 ^ riseLen z') = z' + 1 at hm'
  change ((z' + 1) / 2 ^ riseLen z') % 2 = 1 at hq'
  have h3q : (3 * q) % 2 = 1 := by dsimp only [q]; rw [Nat.mul_mod, hq]
  obtain ⟨hlen', hq_eq⟩ := eq_of_two_pow_mul_odd hq' h3q (hm'.trans hz'1)
  by_cases hev : z' % 2 = 0
  · rw [if_pos hev, Nat.add_sub_cancel]
    have ha'0 : a' = 0 := by
      rcases Nat.eq_zero_or_pos a' with h0 | hp
      · exact h0
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hp
        rw [Nat.add_comm 1 b, pow_succ', mul_assoc] at hz'1; omega
    have hr1 : riseLen z = 1 := by omega
    have hnv : nextValley z = oddPart z' := by
      unfold nextValley oddPart; dsimp only
      change (3 ^ riseLen z * q - 1) / 2 ^ padicValNat 2 (3 ^ riseLen z * q - 1) = _
      rw [hr1, pow_one, show 3 * q - 1 = z' by rw [ha'0, pow_zero, one_mul] at hz'1; omega]
    simp only [oddStepsInBlocks, hr1, hnv]
  · rw [if_neg hev]
    have hnv : nextValley z = nextValley z' := by
      unfold nextValley; dsimp only
      change (3 ^ riseLen z * q - 1) / 2 ^ padicValNat 2 (3 ^ riseLen z * q - 1) =
        (3 ^ riseLen z' * ((z' + 1) / 2 ^ riseLen z') - 1) /
          2 ^ padicValNat 2 (3 ^ riseLen z' * ((z' + 1) / 2 ^ riseLen z') - 1)
      have hpk : 3 ^ riseLen z * q = 3 ^ riseLen z' * ((z' + 1) / 2 ^ riseLen z') := by
        rw [hq_eq, hlen', ha', pow_succ]; ring
      rw [hpk]
    conv_lhs => unfold oddStepsInBlocks
    conv_rhs => rw [oddStepsInBlocks]
    rw [hnv, ha', hlen']; omega

/-- Exact conserved quantity along `T₁` steps from odd `x`. -/
def stateTotal (Q z j k p : ℕ) : ℕ :=
  j + oddStepsInBlocks (Q - (if z % 2 = 0 then k + p else k)) (oddPart z)

private lemma stateTotal_step_odd {Q z j k p : ℕ} (hod : z % 2 = 1) (hk : k < Q) :
    stateTotal Q ((3 * z + 1) / 2) (j + 1) k 1 = stateTotal Q z j k p := by
  unfold stateTotal
  rw [if_neg (by omega : ¬(z % 2 = 0)), oddPart_of_odd hod]
  have hstep := step_odd_blocks (r := Q - k) hod (by omega)
  dsimp only at hstep
  set z' := (3 * z + 1) / 2
  by_cases hev : z' % 2 = 0
  · rw [if_pos hev] at hstep ⊢
    rw [show Q - (k + 1) = Q - k - 1 by omega, hstep]; omega
  · rw [if_neg hev] at hstep ⊢
    rw [oddPart_of_odd (by omega), hstep]; omega

private lemma stateTotal_step_even {Q z j k p : ℕ} (hz : 0 < z) (hev : z % 2 = 0) :
    stateTotal Q (z / 2) j (k + p) 0 = stateTotal Q z j k p := by
  unfold stateTotal
  rw [if_pos hev, oddPart_div_two hz hev]
  by_cases hev2 : (z / 2) % 2 = 0
  · rw [if_pos hev2, Nat.add_zero]
  · rw [if_neg hev2]

private lemma stateTotal_root {Q t : ℕ} (hQ : 1 ≤ Q) :
    stateTotal Q (2 + 3 * t) 1 0 1 = oddStepsInBlocks Q (1 + 2 * t) := by
  have hod : (1 + 2 * t) % 2 = 1 := by omega
  have h1 := stateTotal_step_odd (Q := Q) (z := 1 + 2 * t) (j := 0) (k := 0) (p := 0) hod hQ
  rw [show (3 * (1 + 2 * t) + 1) / 2 = 2 + 3 * t by omega] at h1
  rw [h1]; unfold stateTotal
  rw [if_neg (by omega), Nat.sub_zero, zero_add, oddPart_of_odd hod]

/-! ## Section 2: Soundness of `prunedByPacked` and `isNodePruned` -/

private lemma land_1023_eq (x : ℕ) : Nat.land x 1023 = x % 1024 := by
  change x &&& (2 ^ 10 - 1) = x % 2 ^ 10
  exact Nat.and_two_pow_sub_one_eq_mod x 10

private lemma prunedByPacked_sound {L vmax j B z : ℕ}
    (hz : 0 < z) (hzmax : z ≤ vmax) :
    ∀ (cnt packed : ℕ),
      PackedCapsValid cnt packed →
      prunedByPacked L vmax j B cnt packed = true →
      j + oddStepsInBlocks L (oddPart z) ≤ B
  | 0, _, _, hok => by simp [prunedByPacked] at hok
  | cnt + 1, packed, hval, hok => by
    unfold prunedByPacked at hok
    unfold PackedCapsValid at hval
    by_cases hp0 : packed = 0
    · subst hp0; simp at hok
    · have hb0 : Nat.beq packed 0 = false := by
        cases h : Nat.beq packed 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hp0
      rw [hb0] at hok; rw [if_neg hp0] at hval
      dsimp only at hok
      have hrc : Nat.land packed 1023 = packed % 1024 := land_1023_eq _
      have hnc : Nat.land (Nat.shiftRight packed 10) 1023 = (packed / 2 ^ 10) % 1024 := by
        rw [land_1023_eq]; change (packed >>> 10) % 1024 = _; rw [Nat.shiftRight_eq_div_pow]
      have hbc : Nat.land (Nat.shiftRight packed 20) 1023 = (packed / 2 ^ 20) % 1024 := by
        rw [land_1023_eq]; change (packed >>> 20) % 1024 = _; rw [Nat.shiftRight_eq_div_pow]
      have hrest : Nat.shiftRight packed 30 = packed / 2 ^ 30 := Nat.shiftRight_eq_div_pow _ _
      revert hok
      set cond := (Nat.ble L (Nat.land packed 1023) &&
        Nat.ble (Nat.add j (Nat.land (Nat.shiftRight packed 20) 1023))
          (Nat.add B (Nat.sub (Nat.land packed 1023) L)) &&
        Nat.blt vmax (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight packed 10) 1023)))
      cases hcond : cond
      · simp only [Bool.false_eq_true, ↓reduceIte, forceB_eq]
        rw [hrest]
        exact prunedByPacked_sound hz hzmax cnt (packed / 2 ^ 30) hval.2
      · intro _
        dsimp only [cond] at hcond
        rw [hrc, hnc, hbc] at hcond
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, nat_shiftLeft_one,
          nat_add_eq, nat_sub_eq] at hcond
        obtain ⟨⟨hLrc, hjbc⟩, hvlt⟩ := hcond
        have hy_odd := oddPart_odd hz
        have hy_lt : oddPart z < 2 ^ ((packed / 2 ^ 10) % 1024) :=
          lt_of_le_of_lt ((oddPart_le z).trans hzmax) hvlt
        have hrc_le : oddStepsInBlocks (packed % 1024) (oddPart z) ≤ (packed / 2 ^ 20) % 1024 :=
          hval.1 (oddPart z) hy_odd hy_lt
        have hsub := oddStepsInBlocks_subadd L (packed % 1024) (oddPart z) hy_odd hLrc
        omega

private lemma isNodePruned_sound {Q B vmax j k p z numCaps packedCaps : ℕ}
    (hz : 0 < z) (hzmax : z ≤ vmax) (hvalid : PackedCapsValid numCaps packedCaps)
    (hok : isNodePruned Q B vmax j k numCaps packedCaps = true) :
    stateTotal Q z j k p ≤ B := by
  unfold isNodePruned at hok
  by_cases hQk : Nat.ble Q k = true
  · rw [if_pos hQk] at hok
    have hle : Q ≤ k := Nat.le_of_ble_eq_true hQk
    have hjB : j ≤ B := Nat.le_of_ble_eq_true hok
    unfold stateTotal
    have hkdone : Q ≤ (if z % 2 = 0 then k + p else k) := by split_ifs <;> omega
    rw [Nat.sub_eq_zero_of_le hkdone, oddStepsInBlocks]; omega
  · rw [if_neg hQk] at hok
    dsimp only at hok
    have hmono : stateTotal Q z j k p ≤ j + oddStepsInBlocks (Q - k) (oddPart z) := by
      unfold stateTotal
      have hle_rem : Q - (if z % 2 = 0 then k + p else k) ≤ Q - k := by split_ifs <;> omega
      have hm := oddStepsInBlocks_mono (oddPart_odd hz) hle_rem
      omega
    set c1 := (Nat.beq (Nat.sub Q k) 1 && Nat.ble j B &&
      Nat.blt vmax (Nat.shiftLeft 1 (Nat.sub B j)))
    cases hc1 : c1
    · rw [hc1, if_neg (by decide)] at hok
      rw [nat_sub_eq] at hok
      exact hmono.trans (prunedByPacked_sound hz hzmax numCaps packedCaps hvalid hok)
    · dsimp only [c1] at hc1
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq,
        nat_shiftLeft_one, nat_sub_eq] at hc1
      obtain ⟨⟨hL1, hjB⟩, hvlt⟩ := hc1
      have hy_lt : oddPart z < 2 ^ (B - j) := lt_of_le_of_lt ((oddPart_le z).trans hzmax) hvlt
      have h1le := oddStepsInBlocks_one_le (oddPart_odd hz) hy_lt
      rw [hL1] at hmono; omega

/-! ## Section 3: 96-Bit SWAR Lane Algebra -/

/-- Extract 96-bit lane `i` from packed integer `S`. -/
def lane96 (S i : ℕ) : ℕ := (S / 2 ^ (96 * i)) % 2 ^ 96

private lemma lane96_lt (S i : ℕ) : lane96 S i < 2 ^ 96 :=
  Nat.mod_lt _ (by positivity)

private lemma lane96_eq_zero_of_ge {d S i : ℕ} (hS : S < 2 ^ (96 * 2 ^ d)) (hi : 2 ^ d ≤ i) :
    lane96 S i = 0 := by
  unfold lane96
  have hle : 2 ^ (96 * 2 ^ d) ≤ 2 ^ (96 * i) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 96 hi)
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hS hle), Nat.zero_mod]

private lemma testBit_lane96 (S i b : ℕ) :
    (lane96 S i).testBit b = (decide (b < 96) && S.testBit (96 * i + b)) := by
  unfold lane96
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private lemma lane96_land (A B i : ℕ) :
    lane96 (Nat.land A B) i = Nat.land (lane96 A i) (lane96 B i) := by
  change lane96 (A &&& B) i = lane96 A i &&& lane96 B i
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_lane96, Nat.testBit_and, Nat.testBit_and, testBit_lane96, testBit_lane96]
  cases decide (b < 96) <;> simp

private lemma lane96_lor (A B i : ℕ) :
    lane96 (Nat.lor A B) i = Nat.lor (lane96 A i) (lane96 B i) := by
  change lane96 (A ||| B) i = lane96 A i ||| lane96 B i
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_lane96, Nat.testBit_or, Nat.testBit_or, testBit_lane96, testBit_lane96]
  cases decide (b < 96) <;> simp

private lemma lane96_xor (A B i : ℕ) :
    lane96 (A ^^^ B) i = lane96 A i ^^^ lane96 B i := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_lane96, Nat.testBit_xor, Nat.testBit_xor, testBit_lane96, testBit_lane96]
  cases decide (b < 96) <;> simp

private lemma eq_of_lanes_eq {d A B : ℕ}
    (hA : A < 2 ^ (96 * 2 ^ d)) (hB : B < 2 ^ (96 * 2 ^ d))
    (hl : ∀ i < 2 ^ d, lane96 A i = lane96 B i) : A = B := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 96 * 2 ^ d
  · have hi : k / 96 < 2 ^ d := by omega
    have hrem : k % 96 < 96 := Nat.mod_lt _ (by decide)
    have hAk := testBit_lane96 A (k / 96) (k % 96)
    have hBk := testBit_lane96 B (k / 96) (k % 96)
    rw [decide_eq_true hrem, Bool.true_and, Nat.div_add_mod] at hAk hBk
    rw [← hAk, ← hBk, hl (k / 96) hi]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma lor_shiftLeft_eq_add {a b w : ℕ} (ha : a < 2 ^ w) :
    Nat.lor a (Nat.shiftLeft b w) = a + b * 2 ^ w := by
  change a ||| (b <<< w) = a + b * 2 ^ w
  rw [Nat.shiftLeft_eq]
  have hmod : (a + b * 2 ^ w) / 2 ^ w = b := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  have hrem : (a + b * 2 ^ w) % 2 ^ w = a := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  by_cases hk : k < w
  · have hb0 : (b * 2 ^ w).testBit k = false := by
      rw [mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(w ≤ k) by omega]
    have hsum : (a + b * 2 ^ w).testBit k = a.testBit k := by
      have := Nat.testBit_mod_two_pow (a + b * 2 ^ w) w k
      rw [hrem, decide_eq_true hk, Bool.true_and] at this; exact this.symm
    rw [hb0, Bool.or_false, hsum]
  · have ha0 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb1 : (b * 2 ^ w).testBit k = b.testBit (k - w) := by
      rw [mul_comm, Nat.testBit_two_pow_mul]; simp [show w ≤ k by omega]
    have hsum : (a + b * 2 ^ w).testBit k = b.testBit (k - w) := by
      have hk_eq : k = w + (k - w) := by omega
      conv_lhs => rw [hk_eq]
      rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, hmod]
    rw [ha0, Bool.false_or, hb1, hsum]

private lemma repMask_go :
    ∀ (d val w : ℕ), val < 2 ^ w →
      repMask d val w < 2 ^ (w * 2 ^ d) ∧
      ∀ i < 2 ^ d, (repMask d val w / 2 ^ (w * i)) % 2 ^ w = val
  | 0, val, w, hval => by
    simp only [repMask, pow_zero, mul_one]
    exact ⟨hval, fun i hi => by
      rcases (by omega : i = 0) with rfl
      simp [Nat.mod_eq_of_lt hval]⟩
  | d + 1, val, w, hval => by
    simp only [repMask, forceN_eq]
    have hsh : Nat.shiftLeft w 1 = w * 2 := by
      change w <<< 1 = w * 2; rw [Nat.shiftLeft_eq, pow_one]
    rw [hsh]
    obtain ⟨hlt2, hget2⟩ := repMask_go d (Nat.lor val (Nat.shiftLeft val w)) (w * 2) (by
      rw [lor_shiftLeft_eq_add hval]
      calc val + val * 2 ^ w < 2 ^ w + val * 2 ^ w := by omega
        _ = (val + 1) * 2 ^ w := by ring
        _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hval
        _ = 2 ^ (w * 2) := by rw [← pow_add, show w + w = w * 2 by ring])
    rw [lor_shiftLeft_eq_add hval] at hlt2 hget2 ⊢
    refine ⟨by simpa [pow_succ', show w * 2 * 2 ^ d = w * (2 * 2 ^ d) by ring] using hlt2, ?_⟩
    intro i hi
    have hi2 : i / 2 < 2 ^ d := by rw [pow_succ'] at hi; omega
    have hpair := hget2 (i / 2) hi2
    have hwi : w * i = w * 2 * (i / 2) + w * (i % 2) := by
      have := Nat.div_add_mod i 2; nlinarith
    rw [hwi, pow_add, ← Nat.div_div_eq_div_mul]
    set Q2 := repMask d (val + val * 2 ^ w) (w * 2) / 2 ^ (w * 2 * (i / 2))
    have hQ2 : Q2 = (Q2 / 2 ^ (w * 2)) * 2 ^ (w * 2) + (val + val * 2 ^ w) := by
      have := Nat.div_add_mod Q2 (2 ^ (w * 2))
      rw [hpair, mul_comm (2 ^ (w * 2))] at this; exact this.symm
    rcases Nat.mod_two_eq_zero_or_one i with hm0 | hm1
    · rw [hm0, mul_zero, pow_zero, Nat.div_one, hQ2,
        show (Q2 / 2 ^ (w * 2)) * 2 ^ (w * 2) + (val + val * 2 ^ w) =
          val + ((Q2 / 2 ^ (w * 2)) * 2 ^ w + val) * 2 ^ w by
            rw [show w * 2 = w + w by ring, pow_add]; ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hval]
    · rw [hm1, mul_one, hQ2,
        show (Q2 / 2 ^ (w * 2)) * 2 ^ (w * 2) + (val + val * 2 ^ w) =
          val + (val + (Q2 / 2 ^ (w * 2)) * 2 ^ w) * 2 ^ w by
            rw [show w * 2 = w + w by ring, pow_add]; ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hval, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hval]

private lemma lane96_repMask {d val i : ℕ} (hval : val < 2 ^ 96) (hi : i < 2 ^ d) :
    lane96 (repMask d val 96) i = val :=
  (repMask_go d val 96 hval).2 i hi

private lemma repMask_lt {d val : ℕ} (hval : val < 2 ^ 96) :
    repMask d val 96 < 2 ^ (96 * 2 ^ d) :=
  (repMask_go d val 96 hval).1

private lemma mul_bit_div_mod {X c : ℕ} (h01 : X % 2 ^ 96 ≤ 1) (hc : c < 2 ^ 96) :
    (X * c) % 2 ^ 96 = (X % 2 ^ 96) * c ∧ (X * c) / 2 ^ 96 = (X / 2 ^ 96) * c := by
  have hX := Nat.div_add_mod X (2 ^ 96)
  have hprod : X * c = (X % 2 ^ 96) * c + ((X / 2 ^ 96) * c) * 2 ^ 96 := by nlinarith
  have hlt : (X % 2 ^ 96) * c < 2 ^ 96 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hprod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [hprod, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]

private lemma mul_bit_lane96_aux (c : ℕ) (hc : c < 2 ^ 96) :
    ∀ (i X : ℕ), (∀ j ≤ i, lane96 X j ≤ 1) →
      lane96 (X * c) i = lane96 X i * c ∧
      (X * c) / 2 ^ (96 * (i + 1)) = (X / 2 ^ (96 * (i + 1))) * c
  | 0, X, h => by
    have h0 : X % 2 ^ 96 ≤ 1 := by simpa [lane96] using h 0 (le_refl 0)
    obtain ⟨hm, hd⟩ := mul_bit_div_mod h0 hc
    simpa [lane96] using And.intro hm hd
  | i + 1, X, h => by
    obtain ⟨_, hd⟩ := mul_bit_lane96_aux c hc i X (fun j hj => h j (by omega))
    have hi1 : ((X / 2 ^ (96 * (i + 1))) % 2 ^ 96) ≤ 1 := h (i + 1) (le_refl _)
    obtain ⟨hm2, hd2⟩ := mul_bit_div_mod hi1 hc
    refine ⟨?_, ?_⟩
    · unfold lane96; rw [hd]; exact hm2
    · rw [show 96 * (i + 1 + 1) = 96 * (i + 1) + 96 by ring, pow_add,
        ← Nat.div_div_eq_div_mul, hd, hd2, Nat.div_div_eq_div_mul]

private lemma mul_bit_lane96 {d X c : ℕ}
    (hX : X < 2 ^ (96 * 2 ^ d)) (h01 : ∀ j < 2 ^ d, lane96 X j ≤ 1) (hc : c < 2 ^ 96) :
    X * c < 2 ^ (96 * 2 ^ d) ∧ ∀ i < 2 ^ d, lane96 (X * c) i = lane96 X i * c := by
  have hall : ∀ j, lane96 X j ≤ 1 := fun j =>
    if hj : j < 2 ^ d then h01 j hj else by rw [lane96_eq_zero_of_ge hX (by omega)]; omega
  refine ⟨?_, fun i _ => (mul_bit_lane96_aux c hc i X (fun j _ => hall j)).1⟩
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
  rw [Nat.add_comm 1 k] at hk
  have hd := (mul_bit_lane96_aux c hc k X (fun j _ => hall j)).2
  rw [← hk] at hd
  have hXdiv : X / 2 ^ (96 * 2 ^ d) = 0 := Nat.div_eq_of_lt hX
  rw [hXdiv, zero_mul] at hd
  by_contra hge
  have : 1 ≤ (X * c) / 2 ^ (96 * 2 ^ d) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  omega

private lemma lane96_add_no_carry :
    ∀ (i A B : ℕ), (∀ j ≤ i, lane96 A j + lane96 B j < 2 ^ 96) →
      A % 2 ^ (96 * (i + 1)) + B % 2 ^ (96 * (i + 1)) < 2 ^ (96 * (i + 1)) ∧
      lane96 (A + B) i = lane96 A i + lane96 B i
  | 0, A, B, h => by
    have h0 := h 0 (le_refl 0)
    simp only [lane96, mul_zero, pow_zero, Nat.div_one, zero_add, mul_one] at h0 ⊢
    exact ⟨h0, by rw [Nat.add_mod, Nat.mod_eq_of_lt h0]⟩
  | i + 1, A, B, h => by
    obtain ⟨hlo, _⟩ := lane96_add_no_carry i A B (fun j hj => h j (by omega))
    have hi1 := h (i + 1) (le_refl _)
    set P := 2 ^ (96 * (i + 1))
    have hP : 0 < P := by positivity
    have hdiv : (A + B) / P = A / P + B / P := by
      have hA := Nat.div_add_mod A P
      have hB := Nat.div_add_mod B P
      have hsum : A + B = (A % P + B % P) + (A / P + B / P) * P := by nlinarith
      rw [hsum, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlo, zero_add]
    have hlane : lane96 (A + B) (i + 1) = lane96 A (i + 1) + lane96 B (i + 1) := by
      unfold lane96; change ((A + B) / P) % 2 ^ 96 = (A / P) % 2 ^ 96 + (B / P) % 2 ^ 96
      change (A / P) % 2 ^ 96 + (B / P) % 2 ^ 96 < 2 ^ 96 at hi1
      rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt hi1]
    refine ⟨?_, hlane⟩
    have hP2 : 2 ^ (96 * (i + 1 + 1)) = P * 2 ^ 96 := by
      dsimp only [P]; rw [← pow_add]; congr 1
    rw [hP2]
    have hsplit (X : ℕ) : X % (P * 2 ^ 96) = X % P + P * ((X / P) % 2 ^ 96) := by
      have h1 := Nat.div_add_mod X P
      have h2 := Nat.div_add_mod (X / P) (2 ^ 96)
      have h3 : X = X % P + P * ((X / P) % 2 ^ 96) + (P * 2 ^ 96) * ((X / P) / 2 ^ 96) := by
        nlinarith
      have hlt : X % P + P * ((X / P) % 2 ^ 96) < P * 2 ^ 96 := by
        have := Nat.mod_lt X hP; have := Nat.mod_lt (X / P) (by positivity : 0 < 2 ^ 96); nlinarith
      conv_lhs => rw [h3]
      rw [mul_comm (P * 2 ^ 96), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hsplit A, hsplit B]
    change (A % P + P * lane96 A (i + 1)) + (B % P + P * lane96 B (i + 1)) < P * 2 ^ 96
    nlinarith

private lemma add_lanes96 {d A B : ℕ}
    (hA : A < 2 ^ (96 * 2 ^ d)) (hB : B < 2 ^ (96 * 2 ^ d))
    (hsum : ∀ j < 2 ^ d, lane96 A j + lane96 B j < 2 ^ 96) :
    A + B < 2 ^ (96 * 2 ^ d) ∧ ∀ i < 2 ^ d, lane96 (A + B) i = lane96 A i + lane96 B i := by
  have hall : ∀ j, lane96 A j + lane96 B j < 2 ^ 96 := fun j =>
    if hj : j < 2 ^ d then hsum j hj else by
      rw [lane96_eq_zero_of_ge hA (by omega), lane96_eq_zero_of_ge hB (by omega)]; decide
  refine ⟨?_, fun i _ => (lane96_add_no_carry i A B (fun j _ => hall j)).2⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow : 1 ≤ 2 ^ d)
  rw [Nat.add_comm 1 k] at hk
  have hlt := (lane96_add_no_carry k A B (fun j _ => hall j)).1
  rw [← hk, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hlt
  exact hlt

private lemma sub_bit_lanes96 {d A B : ℕ}
    (hA : A < 2 ^ (96 * 2 ^ d)) (hB : B < 2 ^ (96 * 2 ^ d))
    (h01 : ∀ j < 2 ^ d, lane96 B j ≤ lane96 A j ∧ lane96 A j ≤ 1) :
    A - B < 2 ^ (96 * 2 ^ d) ∧ ∀ i < 2 ^ d, lane96 (A - B) i = lane96 A i - lane96 B i := by
  have hxor_lt : A ^^^ B < 2 ^ (96 * 2 ^ d) := by
    have hxor_mod : (A ^^^ B) % 2 ^ (96 * 2 ^ d) = A ^^^ B := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor]
      by_cases hk : k < 96 * 2 ^ d
      · simp [hk]
      · have hpow_le : 2 ^ (96 * 2 ^ d) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by decide) (by omega)
        simp [hk,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hA hpow_le),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hB hpow_le)]
    rw [← hxor_mod]; exact Nat.mod_lt _ (by positivity)
  have hxor_lane : ∀ j < 2 ^ d, lane96 (A ^^^ B) j = lane96 A j - lane96 B j := by
    intro j hj
    rw [lane96_xor]
    obtain ⟨hBA, hA1⟩ := h01 j hj
    rcases (by omega : (lane96 A j = 0 ∧ lane96 B j = 0) ∨
      (lane96 A j = 1 ∧ lane96 B j = 0) ∨ (lane96 A j = 1 ∧ lane96 B j = 1)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  obtain ⟨_, hadd_l⟩ := add_lanes96 hxor_lt hB (fun j hj => by
    rw [hxor_lane j hj]; obtain ⟨h1, h2⟩ := h01 j hj; omega)
  have heq : (A ^^^ B) + B = A := eq_of_lanes_eq
    (add_lanes96 hxor_lt hB (fun j hj => by rw [hxor_lane j hj]; obtain ⟨h1, h2⟩ := h01 j hj; omega)).1
    hA (fun i hi => by rw [hadd_l i hi, hxor_lane i hi]; obtain ⟨h1, _⟩ := h01 i hi; omega)
  have hsub_eq : A - B = A ^^^ B := Nat.sub_eq_of_eq_add heq.symm
  rw [hsub_eq]
  exact ⟨hxor_lt, hxor_lane⟩

private lemma lane96_shr_land_repMask {d S s c i : ℕ}
    (hs : s ≤ 96) (hc : c < 2 ^ (96 - s)) (hi : i < 2 ^ d) :
    lane96 (Nat.land (Nat.shiftRight S s) (repMask d c 96)) i =
      Nat.land (Nat.shiftRight (lane96 S i) s) c := by
  have hc96 : c < 2 ^ 96 := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  rw [lane96_land, lane96_repMask hc96 hi]
  change lane96 (S >>> s) i &&& c = (lane96 S i >>> s) &&& c
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and, Nat.testBit_and, testBit_lane96, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, testBit_lane96]
  by_cases hb : b < 96 - s
  · have hb96 : b < 96 := by omega
    have hbs96 : s + b < 96 := by omega
    rw [decide_eq_true hb96, decide_eq_true hbs96, Bool.true_and, Bool.true_and,
      show s + (96 * i + b) = 96 * i + (s + b) by ring]
  · have hc0 : c.testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hc0, Bool.and_false, Bool.and_false]

/-! ## Section 4: Soundness of `buildCyl96`, `simd96Loop`, and `CertTreeRange` -/

private lemma buildCyl96_go :
    ∀ (d k : ℕ) (lane0 p3j : ℕ),
      lane0 + p3j * (2 ^ (k + d) - 1) < 2 ^ 96 →
      ∀ (lo : ℕ),
        lo < 2 ^ (96 * 2 ^ k) →
        (∀ i < 2 ^ k, lane96 lo i = lane0 + p3j * i) →
        let res := buildCyl96 d lo (repMask k 1 96) (p3j * 2 ^ k) (96 * 2 ^ k)
        res < 2 ^ (96 * 2 ^ (k + d)) ∧
        ∀ i < 2 ^ (k + d), lane96 res i = lane0 + p3j * i
  | 0, k, lane0, p3j, _, lo, hlo, hlanes => by
    simpa [buildCyl96] using And.intro hlo hlanes
  | d + 1, k, lane0, p3j, hmax, lo, hlo, hlanes => by
    simp only [buildCyl96, forceN_eq, nat_mul_eq, nat_add_eq]
    set w := 96 * 2 ^ k
    have hstep_lt : p3j * 2 ^ k < 2 ^ 96 := by
      have : 2 ^ k ≤ 2 ^ (k + (d + 1)) - 1 := by
        have h1 : 2 * 2 ^ k ≤ 2 ^ (k + (d + 1)) := by
          calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (k + (d + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have : p3j * 2 ^ k ≤ p3j * (2 ^ (k + (d + 1)) - 1) := Nat.mul_le_mul_left _ this
      omega
    have hm1_lt : repMask k 1 96 < 2 ^ w := repMask_lt (by decide)
    have hm1_01 : ∀ j < 2 ^ k, lane96 (repMask k 1 96) j ≤ 1 := fun j hj => by
      rw [lane96_repMask (by decide) hj]
    have hmul_comm : (p3j * 2 ^ k) * repMask k 1 96 = repMask k 1 96 * (p3j * 2 ^ k) :=
      Nat.mul_comm _ _
    obtain ⟨hsm_lt, hsm_lane⟩ := mul_bit_lane96 hm1_lt hm1_01 hstep_lt
    obtain ⟨hhi_lt, hhi_lane⟩ := add_lanes96 (B := (p3j * 2 ^ k) * repMask k 1 96)
      hlo (by rw [hmul_comm]; exact hsm_lt) (fun j hj => by
      rw [hmul_comm, hlanes j hj, hsm_lane j hj, lane96_repMask (by decide) hj, one_mul]
      have : j + 2 ^ k ≤ 2 ^ (k + (d + 1)) - 1 := by
        have : 2 * 2 ^ k ≤ 2 ^ (k + (d + 1)) := by
          calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (k + (d + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have : p3j * (j + 2 ^ k) ≤ p3j * (2 ^ (k + (d + 1)) - 1) := Nat.mul_le_mul_left _ this
      nlinarith)
    set hi := lo + (p3j * 2 ^ k) * repMask k 1 96
    have hlo2_eq : Nat.lor lo (Nat.shiftLeft hi w) = lo + hi * 2 ^ w := lor_shiftLeft_eq_add hlo
    have hlo2_lt : lo + hi * 2 ^ w < 2 ^ (96 * 2 ^ (k + 1)) := by
      have hw2 : 96 * 2 ^ (k + 1) = w + w := by dsimp only [w]; rw [pow_succ']; ring
      rw [hw2, pow_add]
      calc lo + hi * 2 ^ w < 2 ^ w + hi * 2 ^ w := by omega
        _ = (hi + 1) * 2 ^ w := by ring
        _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hhi_lt
    have hlo2_lanes : ∀ i < 2 ^ (k + 1), lane96 (lo + hi * 2 ^ w) i = lane0 + p3j * i := by
      intro i hi_bd
      by_cases hik : i < 2 ^ k
      · unfold lane96
        obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2 ^ k - i by omega)
        have hw_split : 2 ^ w = 2 ^ (96 * i) * (2 ^ 96 * 2 ^ (96 * rem)) := by
          dsimp only [w]
          rw [← pow_add, ← pow_add]; congr 1
          have : 2 ^ k = i + (1 + rem) := by omega
          rw [this]; ring
        rw [hw_split, show lo + hi * (2 ^ (96 * i) * (2 ^ 96 * 2 ^ (96 * rem))) =
          lo + (hi * 2 ^ (96 * rem) * 2 ^ 96) * 2 ^ (96 * i) by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
        exact hlanes i hik
      · have hj : i - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hi_bd; omega
        have hi_eq : 96 * i = w + 96 * (i - 2 ^ k) := by dsimp only [w]; omega
        unfold lane96
        rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
        change lane96 hi (i - 2 ^ k) = _
        rw [hhi_lane (i - 2 ^ k) hj, hlanes (i - 2 ^ k) hj, hmul_comm,
          hsm_lane (i - 2 ^ k) hj, lane96_repMask (by decide) hj, one_mul]
        have : (i - 2 ^ k) + 2 ^ k = i := by omega
        nlinarith
    have hrep2 : Nat.lor (repMask k 1 96) (Nat.shiftLeft (repMask k 1 96) w) = repMask (k + 1) 1 96 := by
      rw [lor_shiftLeft_eq_add hm1_lt]
      have hlt_lhs : repMask k 1 96 + repMask k 1 96 * 2 ^ w < 2 ^ (96 * 2 ^ (k + 1)) := by
        have hw2 : 96 * 2 ^ (k + 1) = w + w := by dsimp only [w]; rw [pow_succ']; ring
        rw [hw2, pow_add]
        calc repMask k 1 96 + repMask k 1 96 * 2 ^ w < 2 ^ w + repMask k 1 96 * 2 ^ w := by omega
          _ = (repMask k 1 96 + 1) * 2 ^ w := by ring
          _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hm1_lt
      apply eq_of_lanes_eq hlt_lhs (repMask_lt (by decide))
      intro i hi_bd
      rw [lane96_repMask (by decide) hi_bd]
      by_cases hik : i < 2 ^ k
      · unfold lane96
        obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2 ^ k - i by omega)
        have hw_split : 2 ^ w = 2 ^ (96 * i) * (2 ^ 96 * 2 ^ (96 * rem)) := by
          dsimp only [w]; rw [← pow_add, ← pow_add]; congr 1
          have : 2 ^ k = i + (1 + rem) := by omega
          rw [this]; ring
        rw [hw_split, show repMask k 1 96 + repMask k 1 96 * (2 ^ (96 * i) * (2 ^ 96 * 2 ^ (96 * rem))) =
          repMask k 1 96 + (repMask k 1 96 * 2 ^ (96 * rem) * 2 ^ 96) * 2 ^ (96 * i) by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
        exact lane96_repMask (by decide) hik
      · have hj : i - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hi_bd; omega
        have hi_eq : 96 * i = w + 96 * (i - 2 ^ k) := by dsimp only [w]; omega
        unfold lane96
        rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hm1_lt, zero_add]
        exact lane96_repMask (by decide) hj
    have hstep2 : Nat.shiftLeft (p3j * 2 ^ k) 1 = p3j * 2 ^ (k + 1) := by
      change (p3j * 2 ^ k) <<< 1 = _; rw [Nat.shiftLeft_eq, pow_one, pow_succ']; ring
    have hw2_sh : Nat.shiftLeft w 1 = 96 * 2 ^ (k + 1) := by
      change w <<< 1 = _; dsimp only [w]; rw [Nat.shiftLeft_eq, pow_one, pow_succ']; ring
    rw [hlo2_eq, hrep2, hstep2, hw2_sh]
    have hkd : k + (d + 1) = (k + 1) + d := by ring
    rw [hkd] at hmax ⊢
    exact buildCyl96_go d (k + 1) lane0 p3j hmax (lo + hi * 2 ^ w) hlo2_lt hlo2_lanes

/-- Range invariant across all `2^bBits` lanes during `simd96Loop`. -/
private def LaneWF (fuel u : ℕ) : Prop :=
  u / 2 ^ 88 ≤ 128 ∧ ((u / 2 ^ 79) % 512) + fuel < 512

/-- Target-lane semantic invariant tracking `stateTotal` for lane `t < 2^bBits`. -/
private def TargetLaneInv (Q B total u : ℕ) : Prop :=
  ∃ z p j k,
    (k < Q → 0 < z) ∧ p ≤ 1 ∧ k ≤ Q ∧ B ≤ 255 + j ∧ (k = Q → p = 0) ∧
    stateTotal Q z j k p = total ∧
    u = z + p * 2 ^ 78 + (255 + j - B) * 2 ^ 79 + (128 + k - Q) * 2 ^ 88 ∧
    z < 2 ^ 78 ∧ 255 + j - B < 512

private lemma pack_lt_96 {z c78 c79 c88 : ℕ}
    (hz : z < 2 ^ 78) (h : c78 + 2 * c79 + 1024 * c88 < 2 ^ 18) :
    z + c78 * 2 ^ 78 + c79 * 2 ^ 79 + c88 * 2 ^ 88 < 2 ^ 96 := by
  have h1 : z + c78 * 2 ^ 78 + c79 * 2 ^ 79 + c88 * 2 ^ 88 =
      z + (c78 + 2 * c79 + 1024 * c88) * 2 ^ 78 := by ring
  have h2 : (2 ^ 96 : ℕ) = 2 ^ 18 * 2 ^ 78 := by decide
  rw [h1, h2]
  have hle : c78 + 2 * c79 + 1024 * c88 + 1 ≤ 2 ^ 18 := h
  calc z + (c78 + 2 * c79 + 1024 * c88) * 2 ^ 78
      < 2 ^ 78 + (c78 + 2 * c79 + 1024 * c88) * 2 ^ 78 := by omega
    _ = (c78 + 2 * c79 + 1024 * c88 + 1) * 2 ^ 78 := by ring
    _ ≤ 2 ^ 18 * 2 ^ 78 := Nat.mul_le_mul_right _ hle

private lemma unpack_lane {u z p jb kb : ℕ}
    (hz : z < 2 ^ 78) (hp : p ≤ 1) (hjb : jb < 512) (_hkb : kb ≤ 128)
    (hu : u = z + p * 2 ^ 78 + jb * 2 ^ 79 + kb * 2 ^ 88) :
    u % 2 ^ 78 = z ∧ (u / 2 ^ 78) % 2 = p ∧ (u / 2 ^ 79) % 512 = jb ∧ u / 2 ^ 88 = kb := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : u = z + (p + jb * 2 + kb * 1024) * 2 ^ 78 := by rw [hu]; ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
  · have : u = z + (p + (jb + kb * 512) * 2) * 2 ^ 78 := by rw [hu]; ring
    rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hz, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · have : u = (z + p * 2 ^ 78) + (jb + kb * 512) * 2 ^ 79 := by rw [hu]; ring
    have hlt79 : z + p * 2 ^ 78 < 2 ^ 79 := by omega
    rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt79, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjb]
  · have hlt88 : z + p * 2 ^ 78 + jb * 2 ^ 79 < 2 ^ 88 := by omega
    rw [hu, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt88, zero_add]

private lemma and_mask_79_96 {u : ℕ} (hu : u < 2 ^ 96) :
    Nat.land u ((2 ^ 17 - 1) * 2 ^ 79) =
      ((u / 2 ^ 79) % 512) * 2 ^ 79 + (u / 2 ^ 88) * 2 ^ 88 := by
  change u &&& ((2 ^ 17 - 1) * 2 ^ 79) = _
  set q := u / 2 ^ 79
  have hq_lt : q < 2 ^ 17 :=
    Nat.div_lt_of_lt_mul (by simpa [← pow_add] using hu)
  have h1 : u &&& ((2 ^ 17 - 1) * 2 ^ 79) = 2 ^ 79 * q := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, mul_comm (2 ^ 17 - 1), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
    by_cases hb : 79 ≤ b
    · simp only [decide_eq_true hb, Bool.true_and]
      have hqb : u.testBit b = q.testBit (b - 79) := by
        dsimp only [q]; rw [← Nat.shiftRight_eq_div_pow, show b = 79 + (b - 79) by omega,
          ← Nat.testBit_shiftRight, Nat.add_sub_cancel_left]
      rw [hqb]
      by_cases hd : b - 79 < 17
      · rw [Nat.testBit_two_pow_sub_one, decide_eq_true hd, Bool.and_true]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide) (by omega))),
          Bool.false_and]
    · simp only [decide_eq_false hb, Bool.false_and, Bool.and_false]
  rw [h1]
  have h2 := Nat.div_add_mod q 512
  have h3 : q / 512 = u / 2 ^ 88 := by
    dsimp only [q]; rw [Nat.div_div_eq_div_mul]; rfl
  rw [h3] at h2
  calc 2 ^ 79 * q = 2 ^ 79 * (512 * (u / 2 ^ 88) + q % 512) := by rw [h2]
    _ = (q % 512) * 2 ^ 79 + (u / 2 ^ 88) * 2 ^ 88 := by ring

private lemma guard_zero_imp_z_lt76 {u : ℕ}
    (hg : Nat.land u (3 * 2 ^ 76) = 0) : u % 2 ^ 78 < 2 ^ 76 := by
  change u &&& (3 * 2 ^ 76) = 0 at hg
  by_contra hge
  have hq : 1 ≤ (u % 2 ^ 78) / 2 ^ 76 ∧ (u % 2 ^ 78) / 2 ^ 76 < 4 :=
    ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (by omega),
     Nat.div_lt_of_lt_mul (by simpa [← pow_add] using Nat.mod_lt u (by positivity : 0 < 2 ^ 78))⟩
  set q := (u % 2 ^ 78) / 2 ^ 76
  have hbit : u.testBit 76 = true ∨ u.testBit 77 = true := by
    have h76 : u.testBit 76 = (decide (76 < 78) && u.testBit 76) := by simp
    have h77 : u.testBit 77 = (decide (77 < 78) && u.testBit 77) := by simp
    rw [← Nat.testBit_mod_two_pow] at h76 h77
    have hq0 : (u % 2 ^ 78).testBit 76 = q.testBit 0 := by
      dsimp only [q]; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    have hq1 : (u % 2 ^ 78).testBit 77 = q.testBit 1 := by
      dsimp only [q]; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rw [hq0] at h76; rw [hq1] at h77
    rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3) with h1 | h2 | h3
    · left; rw [h76, h1]; rfl
    · right; rw [h77, h2]; rfl
    · left; rw [h76, h3]; rfl
  rcases hbit with hb76 | hb77
  · have h := congrArg (fun x => x.testBit 76) hg
    simp only [Nat.testBit_and, hb76, Bool.true_and, Nat.zero_testBit] at h
    have : (3 * 2 ^ 76).testBit 76 = true := by decide
    rw [this] at h; exact Bool.noConfusion h
  · have h := congrArg (fun x => x.testBit 77) hg
    simp only [Nat.testBit_and, hb77, Bool.true_and, Nat.zero_testBit] at h
    have : (3 * 2 ^ 76).testBit 77 = true := by decide
    rw [this] at h; exact Bool.noConfusion h

private lemma simd96Loop_sound {bBits Q B total t : ℕ}
    (hQ128 : Q ≤ 128) (ht : t < 2 ^ bBits) :
    let m1 := repMask bBits 1 96
    let mHalf := Nat.mul m1 (Nat.sub (Nat.shiftLeft 1 75) 1)
    let mGuard := Nat.mul 3 (Nat.shiftLeft m1 76)
    let mJK := Nat.mul m1 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 17) 1) 79)
    let mJOver := Nat.shiftLeft m1 87
    ∀ (fuel S : ℕ),
      S < 2 ^ (96 * 2 ^ bBits) →
      (∀ i < 2 ^ bBits, LaneWF fuel (lane96 S i)) →
      TargetLaneInv Q B total (lane96 S t) →
      simd96Loop m1 mHalf mGuard mJK mJOver fuel S = true →
      total ≤ B := by
  intro m1 mHalf mGuard mJK mJOver
  have hm1_lt : m1 < 2 ^ (96 * 2 ^ bBits) := repMask_lt (by decide)
  have hm1_01 : ∀ j < 2 ^ bBits, lane96 m1 j ≤ 1 := fun j hj => by
    dsimp only [m1]; rw [lane96_repMask (by decide) hj]
  have hmHalf_eq : mHalf = repMask bBits (2 ^ 75 - 1) 96 := by
    dsimp only [mHalf, m1]
    have hmul := (mul_bit_lane96 hm1_lt hm1_01 (by decide : 2 ^ 75 - 1 < 2 ^ 96))
    apply eq_of_lanes_eq (by simpa [Nat.shiftLeft_eq] using hmul.1) (repMask_lt (by decide))
    intro i hi; rw [show Nat.mul (repMask bBits 1 96) (Nat.sub (Nat.shiftLeft 1 75) 1) =
      repMask bBits 1 96 * (2 ^ 75 - 1) by rfl, hmul.2 i hi,
      lane96_repMask (by decide) hi, lane96_repMask (by decide) hi, one_mul]
  have hmGuard_eq : mGuard = repMask bBits (3 * 2 ^ 76) 96 := by
    dsimp only [mGuard, m1]
    have hsh : Nat.mul 3 (Nat.shiftLeft (repMask bBits 1 96) 76) =
        repMask bBits 1 96 * (3 * 2 ^ 76) := by
      change 3 * ((repMask bBits 1 96) <<< 76) = _; rw [Nat.shiftLeft_eq]; ring
    rw [hsh]
    have hmul := mul_bit_lane96 hm1_lt hm1_01 (by decide : 3 * 2 ^ 76 < 2 ^ 96)
    apply eq_of_lanes_eq hmul.1 (repMask_lt (by decide))
    intro i hi; rw [hmul.2 i hi, lane96_repMask (by decide) hi, lane96_repMask (by decide) hi, one_mul]
  have hmJK_eq : mJK = repMask bBits ((2 ^ 17 - 1) * 2 ^ 79) 96 := by
    dsimp only [mJK, m1]
    have hsh : Nat.mul (repMask bBits 1 96) (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 17) 1) 79) =
        repMask bBits 1 96 * ((2 ^ 17 - 1) * 2 ^ 79) := by
      change repMask bBits 1 96 * (((1 <<< 17) - 1) <<< 79) = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    rw [hsh]
    have hmul := mul_bit_lane96 hm1_lt hm1_01 (by decide : (2 ^ 17 - 1) * 2 ^ 79 < 2 ^ 96)
    apply eq_of_lanes_eq hmul.1 (repMask_lt (by decide))
    intro i hi; rw [hmul.2 i hi, lane96_repMask (by decide) hi, lane96_repMask (by decide) hi, one_mul]
  have hmJOver_eq : mJOver = repMask bBits (2 ^ 87) 96 := by
    dsimp only [mJOver, m1]
    have hsh : Nat.shiftLeft (repMask bBits 1 96) 87 = repMask bBits 1 96 * 2 ^ 87 := by
      change (repMask bBits 1 96) <<< 87 = _; rw [Nat.shiftLeft_eq]
    rw [hsh]
    have hmul := mul_bit_lane96 hm1_lt hm1_01 (by decide : 2 ^ 87 < 2 ^ 96)
    apply eq_of_lanes_eq hmul.1 (repMask_lt (by decide))
    intro i hi; rw [hmul.2 i hi, lane96_repMask (by decide) hi, lane96_repMask (by decide) hi, one_mul]
  have hfinish : ∀ (S : ℕ),
      TargetLaneInv Q B total (lane96 S t) →
      Nat.land (Nat.shiftRight S 95) m1 = m1 →
      Nat.land S mJOver = 0 →
      total ≤ B := by
    intro S hinv hdone hjover
    obtain ⟨z, p, j, k, _, hp, hkQ, hBj, hkQp, htot, hu, hz78, hjb512⟩ := hinv
    have hdt := congrArg (fun X => lane96 X t) hdone
    dsimp only [m1] at hdt
    rw [lane96_shr_land_repMask (by decide) (by decide) ht, lane96_repMask (by decide) ht] at hdt
    have hjt := congrArg (fun X => lane96 X t) hjover
    rw [hmJOver_eq, lane96_land, lane96_repMask (by decide) ht, show lane96 0 t = 0 by simp [lane96]] at hjt
    obtain ⟨_, _, hjb_eq, hkb_eq⟩ := unpack_lane hz78 hp hjb512 (by omega) hu
    have hk_eq_Q : k = Q := by
      change ((lane96 S t >>> 95) &&& 1) = 1 at hdt
      rw [Nat.shiftRight_eq_div_pow] at hdt
      have hdiv95 : lane96 S t / 2 ^ 95 = (lane96 S t / 2 ^ 88) / 128 := by
        rw [Nat.div_div_eq_div_mul]; rfl
      rw [hdiv95, hkb_eq] at hdt
      by_contra hne
      have : (128 + k - Q) / 128 = 0 := Nat.div_eq_of_lt (by omega)
      rw [this] at hdt; exact absurd hdt (by decide)
    have hp0 : p = 0 := hkQp hk_eq_Q
    have hj_le_B : j ≤ B := by
      change lane96 S t &&& 2 ^ 87 = 0 at hjt
      by_contra hgt
      have hjb_ge : 256 ≤ 255 + j - B := by omega
      have hdiv87 : (lane96 S t / 2 ^ 87) % 2 = 1 := by
        set r := (255 + j - B) - 256
        have hr_lt : r < 256 := by omega
        have hlo87 : z + p * 2 ^ 78 + r * 2 ^ 79 < 2 ^ 87 := by omega
        have hsplit87 : lane96 S t =
            (z + p * 2 ^ 78 + r * 2 ^ 79) + (1 + 2 * (128 + k - Q)) * 2 ^ 87 := by
          have : 255 + j - B = 256 + r := by omega
          rw [hu, this]; ring
        rw [hsplit87, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo87, zero_add]
        omega
      have hbit87 : (lane96 S t).testBit 87 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv87]; rfl
      have h2 := congrArg (fun X => X.testBit 87) hjt
      simp only [Nat.testBit_and, hbit87, Bool.true_and, Nat.zero_testBit] at h2
      have : (2 ^ 87 : ℕ).testBit 87 = true := by decide
      rw [this] at h2; exact Bool.noConfusion h2
    rw [← htot]; unfold stateTotal
    have : (if z % 2 = 0 then k + p else k) = Q := by rw [hk_eq_Q, hp0, Nat.add_zero]; split_ifs <;> rfl
    rw [this, Nat.sub_self, oddStepsInBlocks]; omega
  intro fuel
  induction fuel with
  | zero =>
    intro S _ _ hinv hok
    unfold simd96Loop at hok
    simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    exact hfinish S hinv hok.1 hok.2
  | succ fuel ih =>
    intro S hS hwf hinv hok
    unfold simd96Loop at hok
    by_cases hg : Nat.beq (Nat.land S mGuard) 0 = true
    · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hguard0 : Nat.land S mGuard = 0 := Nat.eq_of_beq_eq_true hg
      have hz76 : ∀ i < 2 ^ bBits, (lane96 S i) % 2 ^ 78 < 2 ^ 76 := by
        intro i hi
        have hgi := congrArg (fun X => lane96 X i) hguard0
        rw [hmGuard_eq, lane96_land, lane96_repMask (by decide) hi,
          show lane96 0 i = 0 by simp [lane96]] at hgi
        exact guard_zero_imp_z_lt76 hgi
      set done := Nat.land (Nat.shiftRight S 95) m1
      by_cases hd : Nat.beq done m1 = true
      · rw [if_pos hd] at hok
        exact hfinish S hinv (Nat.eq_of_beq_eq_true hd) (Nat.eq_of_beq_eq_true hok)
      · rw [if_neg hd] at hok
        simp only [forceB_eq] at hok
        have hdone_lt : done < 2 ^ (96 * 2 ^ bBits) := land_lt_right hm1_lt
        have hdone_lane : ∀ i < 2 ^ bBits, lane96 done i = (lane96 S i / 2 ^ 88) / 128 := by
          intro i hi
          dsimp only [done, m1]
          rw [lane96_shr_land_repMask (by decide) (by decide) hi]
          have hkb128 : (lane96 S i) / 2 ^ 88 ≤ 128 := (hwf i hi).1
          change ((lane96 S i >>> 95) &&& 1) = _
          rw [Nat.shiftRight_eq_div_pow, show (95 : ℕ) = 88 + 7 by rfl, pow_add,
            ← Nat.div_div_eq_div_mul]
          have hlt2 : (lane96 S i / 2 ^ 88) / 128 < 2 := by omega
          change ((lane96 S i / 2 ^ 88) / 128) &&& (2 ^ 1 - 1) = _
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt2]
        have hdone_01 : ∀ i < 2 ^ bBits, lane96 done i ≤ lane96 m1 i ∧ lane96 m1 i ≤ 1 := by
          intro i hi
          have h1 : lane96 m1 i = 1 := lane96_repMask (by decide) hi
          have h2 : lane96 done i ≤ 1 := by
            rw [hdone_lane i hi]; have := (hwf i hi).1; omega
          exact ⟨by omega, by omega⟩
        set active := Nat.sub m1 done
        obtain ⟨hact_lt_sub, hact_lane_sub⟩ := sub_bit_lanes96 hm1_lt hdone_lt hdone_01
        have hact_lt : active < 2 ^ (96 * 2 ^ bBits) := hact_lt_sub
        have hact_lane : ∀ i < 2 ^ bBits, lane96 active i = lane96 m1 i - lane96 done i :=
          hact_lane_sub
        have hact_01 : ∀ i < 2 ^ bBits, lane96 active i ≤ 1 := by
          intro i hi; rw [hact_lane i hi]; have := hdone_01 i hi; omega
        set actOdd := Nat.land (Nat.land S m1) active
        have hao_lt : actOdd < 2 ^ (96 * 2 ^ bBits) := land_lt_right hact_lt
        have hao_lane : ∀ i < 2 ^ bBits, lane96 actOdd i = (lane96 S i % 2) * lane96 active i := by
          intro i hi
          dsimp only [actOdd]
          rw [lane96_land, lane96_land, show lane96 m1 i = 1 from lane96_repMask (by decide) hi]
          have hm2 : Nat.land (lane96 S i) 1 = lane96 S i % 2 := by
            change lane96 S i &&& (2 ^ 1 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod _ 1
          rw [hm2]
          exact bit_land_mul (by omega) (hact_01 i hi)
        have hao_01 : ∀ i < 2 ^ bBits, lane96 actOdd i ≤ 1 := by
          intro i hi; rw [hao_lane i hi]
          have := hact_01 i hi; have : lane96 S i % 2 ≤ 1 := by omega
          nlinarith
        set tHalf := Nat.land (Nat.shiftRight S 1) mHalf
        have htHalf_lt : tHalf < 2 ^ (96 * 2 ^ bBits) := by
          dsimp only [tHalf]; rw [hmHalf_eq]
          exact land_lt_right (repMask_lt (by decide))
        have htHalf_lane : ∀ i < 2 ^ bBits, lane96 tHalf i = ((lane96 S i) % 2 ^ 78) / 2 := by
          intro i hi; dsimp only [tHalf]; rw [hmHalf_eq, lane96_shr_land_repMask (by decide) (by decide) hi]
          change ((lane96 S i >>> 1) &&& (2 ^ 75 - 1)) = _
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_one]
          have hu_div := Nat.div_add_mod (lane96 S i) (2 ^ 78)
          have hz_lt := hz76 i hi
          have hdiv2 : lane96 S i / 2 = (lane96 S i / 2 ^ 78) * 2 ^ 77 + (lane96 S i % 2 ^ 78) / 2 := by
            have : 2 ^ 78 * (lane96 S i / 2 ^ 78) = 2 * ((lane96 S i / 2 ^ 78) * 2 ^ 77) := by ring
            omega
          rw [hdiv2, show (lane96 S i / 2 ^ 78) * 2 ^ 77 = ((lane96 S i / 2 ^ 78) * 4) * 2 ^ 75 by ring,
            Nat.add_comm _ ((lane96 S i % 2 ^ 78) / 2), Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        have hmaskAdd_eq : Nat.sub (Nat.shiftLeft actOdd 77) actOdd = actOdd * (2 ^ 77 - 1) := by
          change (actOdd <<< 77) - actOdd = _; rw [Nat.shiftLeft_eq]
          rw [Nat.mul_sub_left_distrib, mul_one]
        obtain ⟨hmaskAdd_lt, hmaskAdd_lane⟩ := mul_bit_lane96 hao_lt hao_01 (by decide : 2 ^ 77 - 1 < 2 ^ 96)
        obtain ⟨hSao_lt, hSao_lane⟩ := add_lanes96 hS hao_lt (fun i hi => by
          have h1 := (hwf i hi).1; have h2 := hao_01 i hi
          have : lane96 S i < 129 * 2 ^ 88 := by
            have := Nat.div_add_mod (lane96 S i) (2 ^ 88)
            have := Nat.mod_lt (lane96 S i) (by positivity : 0 < 2 ^ 88); nlinarith
          omega)
        set tAdd := Nat.land (Nat.add S actOdd) (Nat.sub (Nat.shiftLeft actOdd 77) actOdd)
        have htAdd_lt : tAdd < 2 ^ (96 * 2 ^ bBits) := by
          dsimp only [tAdd]; rw [hmaskAdd_eq]
          exact land_lt_right hmaskAdd_lt
        have htAdd_lane : ∀ i < 2 ^ bBits, lane96 tAdd i =
            if lane96 actOdd i = 1 then (lane96 S i % 2 ^ 78) + 1 else 0 := by
          intro i hi; dsimp only [tAdd]
          rw [hmaskAdd_eq, nat_add_eq, lane96_land, hSao_lane i hi, hmaskAdd_lane i hi]
          rcases (by have := hao_01 i hi; omega : lane96 actOdd i = 0 ∨ lane96 actOdd i = 1) with h0 | h1
          · rw [h0, if_neg (by decide), zero_mul]; exact Nat.and_zero _
          · rw [h1, if_pos rfl, one_mul]
            change ((lane96 S i + 1) &&& (2 ^ 77 - 1)) = _
            rw [Nat.and_two_pow_sub_one_eq_mod]
            have hu_div := Nat.div_add_mod (lane96 S i) (2 ^ 78)
            have hz_lt := hz76 i hi
            rw [show lane96 S i + 1 = ((lane96 S i % 2 ^ 78) + 1) + ((lane96 S i / 2 ^ 78) * 2) * 2 ^ 77 by
              have : 2 ^ 78 * (lane96 S i / 2 ^ 78) = ((lane96 S i / 2 ^ 78) * 2) * 2 ^ 77 := by ring
              omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        set tJK := Nat.land S mJK
        have htJK_lt : tJK < 2 ^ (96 * 2 ^ bBits) := by
          dsimp only [tJK]; rw [hmJK_eq]
          exact land_lt_right (repMask_lt (by decide))
        have htJK_lane : ∀ i < 2 ^ bBits, lane96 tJK i =
            ((lane96 S i / 2 ^ 79) % 512) * 2 ^ 79 + (lane96 S i / 2 ^ 88) * 2 ^ 88 := by
          intro i hi; dsimp only [tJK]
          rw [hmJK_eq, lane96_land, lane96_repMask (by decide) hi]
          exact and_mask_79_96 (lane96_lt S i)
        set tPJ := Nat.mul 3 (Nat.shiftLeft actOdd 78)
        have htPJ_eq : tPJ = actOdd * (3 * 2 ^ 78) := by
          dsimp only [tPJ]; change 3 * (actOdd <<< 78) = _; rw [Nat.shiftLeft_eq]; ring
        obtain ⟨htPJ_lt, htPJ_lane⟩ := mul_bit_lane96 hao_lt hao_01 (by decide : 3 * 2 ^ 78 < 2 ^ 96)
        obtain ⟨hactEven_lt_sub, hactEven_lane_sub⟩ := sub_bit_lanes96 hact_lt hao_lt (fun i hi => by
          refine ⟨?_, hact_01 i hi⟩
          rw [hao_lane i hi]
          rcases Nat.mod_two_eq_zero_or_one (lane96 S i) with h0 | h1
          · simp [h0]
          · simp [h1])
        have hactEven_lt : Nat.sub active actOdd < 2 ^ (96 * 2 ^ bBits) := hactEven_lt_sub
        have hactEven_lane : ∀ i < 2 ^ bBits, lane96 (Nat.sub active actOdd) i =
            lane96 active i - lane96 actOdd i := hactEven_lane_sub
        have hactEven_01 : ∀ i < 2 ^ bBits, lane96 (Nat.sub active actOdd) i ≤ 1 := by
          intro i hi; rw [hactEven_lane i hi]; have := hact_01 i hi; omega
        set pActEven := Nat.land (Nat.shiftRight S 78) (Nat.sub active actOdd)
        have hpAE_eq : pActEven = Nat.land (Nat.land (Nat.shiftRight S 78) m1) (Nat.sub active actOdd) := by
          dsimp only [pActEven]
          have hsub_m1 : Nat.land m1 (Nat.sub active actOdd) = Nat.sub active actOdd := by
            apply eq_of_lanes_eq (land_lt_right hactEven_lt) hactEven_lt
            intro i hi
            have hae1 : lane96 (Nat.sub active actOdd) i ≤ 1 := hactEven_01 i hi
            rw [lane96_land, show lane96 m1 i = 1 from lane96_repMask (by decide) hi,
              bit_land_mul (le_refl 1) hae1, one_mul]
          change (S >>> 78) &&& (Nat.sub active actOdd) = ((S >>> 78) &&& m1) &&& (Nat.sub active actOdd)
          rw [Nat.and_assoc, show m1 &&& (Nat.sub active actOdd) = Nat.land m1 (Nat.sub active actOdd) from rfl, hsub_m1]
        have hpAE_lt : pActEven < 2 ^ (96 * 2 ^ bBits) := land_lt_right hactEven_lt
        have hpAE_lane : ∀ i < 2 ^ bBits, lane96 pActEven i =
            ((lane96 S i / 2 ^ 78) % 2) * (lane96 active i - lane96 actOdd i) := by
          intro i hi; rw [hpAE_eq, lane96_land, hactEven_lane i hi]
          dsimp only [m1]
          rw [lane96_shr_land_repMask (by decide) (by decide) hi]
          have hpbit : Nat.land (Nat.shiftRight (lane96 S i) 78) 1 = (lane96 S i / 2 ^ 78) % 2 := by
            change (lane96 S i >>> 78) &&& (2 ^ 1 - 1) = _
            rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
          rw [hpbit]
          exact bit_land_mul (by omega) (by have := hact_01 i hi; omega)
        have hpAE_01 : ∀ i < 2 ^ bBits, lane96 pActEven i ≤ 1 := by
          intro i hi; rw [hpAE_lane i hi]
          have h1 : (lane96 S i / 2 ^ 78) % 2 ≤ 1 := by omega
          have h2 : lane96 active i - lane96 actOdd i ≤ 1 := by have := hact_01 i hi; omega
          nlinarith
        set tK := Nat.shiftLeft pActEven 88
        have htK_eq : tK = pActEven * 2 ^ 88 := by
          dsimp only [tK]; change pActEven <<< 88 = _; rw [Nat.shiftLeft_eq]
        obtain ⟨htK_lt, htK_lane⟩ := mul_bit_lane96 hpAE_lt hpAE_01 (by decide : 2 ^ 88 < 2 ^ 96)
        obtain ⟨h12_lt, h12_lane⟩ := add_lanes96 htHalf_lt htAdd_lt (fun i hi => by
          rw [htHalf_lane i hi, htAdd_lane i hi]
          have hzi : (lane96 S i % 2 ^ 78) / 2 +
              (if lane96 actOdd i = 1 then (lane96 S i % 2 ^ 78) + 1 else 0) < 2 ^ 78 := by
            have := hz76 i hi; split_ifs <;> omega
          have := pack_lt_96 (c78 := 0) (c79 := 0) (c88 := 0) hzi (by decide)
          simpa using this)
        obtain ⟨h45_lt, h45_lane⟩ := add_lanes96 (A := tPJ) (B := tK)
          (by rw [htPJ_eq]; exact htPJ_lt) (by rw [htK_eq]; exact htK_lt) (fun i hi => by
          rw [htPJ_eq, htK_eq, htPJ_lane i hi, htK_lane i hi]
          have h1 := hao_01 i hi; have h2 := hpAE_01 i hi
          have := pack_lt_96 (z := 0) (c78 := 3 * lane96 actOdd i) (c79 := 0) (c88 := lane96 pActEven i)
            (by positivity) (by omega)
          linarith)
        obtain ⟨h345_lt, h345_lane⟩ := add_lanes96 htJK_lt h45_lt (fun i hi => by
          rw [htJK_lane i hi, h45_lane i hi, htPJ_eq, htK_eq, htPJ_lane i hi, htK_lane i hi]
          obtain ⟨hkb_le, hjb_lt⟩ := hwf i hi
          have hae := hpAE_lane i hi
          have hact := hact_lane i hi
          have hdn := hdone_lane i hi
          have hao := hao_lane i hi
          by_cases hkb128 : lane96 S i / 2 ^ 88 = 128
          · have hdn1 : lane96 done i = 1 := by rw [hdn, hkb128]
            have hact0 : lane96 active i = 0 := by
              rw [hact, show lane96 m1 i = 1 from lane96_repMask (by decide) hi, hdn1]
            have hao0 : lane96 actOdd i = 0 := by rw [hao, hact0, mul_zero]
            have hae0 : lane96 pActEven i = 0 := by rw [hae, hact0, hao0]; simp
            rw [hao0, hae0, hkb128]
            have := pack_lt_96 (z := 0) (c78 := 0) (c79 := (lane96 S i / 2 ^ 79) % 512) (c88 := 128)
              (by positivity) (by omega)
            linarith
          · have hkb127 : lane96 S i / 2 ^ 88 ≤ 127 := by omega
            have h1 := hao_01 i hi; have h2 := hpAE_01 i hi
            have := pack_lt_96 (z := 0) (c78 := 3 * lane96 actOdd i)
              (c79 := (lane96 S i / 2 ^ 79) % 512) (c88 := lane96 S i / 2 ^ 88 + lane96 pActEven i)
              (by positivity) (by omega)
            linarith)
        obtain ⟨hS'_lt, hS'_lane⟩ := add_lanes96 h12_lt h345_lt (fun i hi => by
          rw [h12_lane i hi, htHalf_lane i hi, htAdd_lane i hi,
            h345_lane i hi, htJK_lane i hi, h45_lane i hi,
            htPJ_eq, htK_eq, htPJ_lane i hi, htK_lane i hi]
          obtain ⟨hkb_le, hjb_lt⟩ := hwf i hi
          have hz_lt := hz76 i hi
          have hzi : (lane96 S i % 2 ^ 78) / 2 +
              (if lane96 actOdd i = 1 then (lane96 S i % 2 ^ 78) + 1 else 0) < 2 ^ 78 := by
            split_ifs <;> omega
          have hae := hpAE_lane i hi
          have hact := hact_lane i hi
          have hdn := hdone_lane i hi
          have hao := hao_lane i hi
          by_cases hkb128 : lane96 S i / 2 ^ 88 = 128
          · have hdn1 : lane96 done i = 1 := by rw [hdn, hkb128]
            have hact0 : lane96 active i = 0 := by
              rw [hact, show lane96 m1 i = 1 from lane96_repMask (by decide) hi, hdn1]
            have hao0 : lane96 actOdd i = 0 := by rw [hao, hact0, mul_zero]
            have hae0 : lane96 pActEven i = 0 := by rw [hae, hact0, hao0]; simp
            rw [hao0, hae0, hkb128]
            have hzi0 : (lane96 S i % 2 ^ 78) / 2 +
                (if (0 : ℕ) = 1 then (lane96 S i % 2 ^ 78) + 1 else 0) < 2 ^ 78 := by
              simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero]; omega
            have := pack_lt_96 (z := (lane96 S i % 2 ^ 78) / 2 +
                (if (0 : ℕ) = 1 then (lane96 S i % 2 ^ 78) + 1 else 0))
              (c78 := 0) (c79 := (lane96 S i / 2 ^ 79) % 512) (c88 := 128)
              hzi0 (by omega)
            linarith
          · have hkb127 : lane96 S i / 2 ^ 88 ≤ 127 := by omega
            have h1 := hao_01 i hi; have h2 := hpAE_01 i hi
            have := pack_lt_96
              (z := (lane96 S i % 2 ^ 78) / 2 +
                (if lane96 actOdd i = 1 then (lane96 S i % 2 ^ 78) + 1 else 0))
              (c78 := 3 * lane96 actOdd i)
              (c79 := (lane96 S i / 2 ^ 79) % 512)
              (c88 := lane96 S i / 2 ^ 88 + lane96 pActEven i)
              hzi (by omega)
            linarith)
        set S' := Nat.add (Nat.add tHalf tAdd) (Nat.add tJK (Nat.add tPJ tK))
        apply ih S' hS'_lt
        · intro i hi
          have hu' : lane96 S' i =
              (((lane96 S i % 2 ^ 78) / 2) +
                (if lane96 actOdd i = 1 then (lane96 S i % 2 ^ 78) + 1 else 0)) +
              (lane96 actOdd i) * 2 ^ 78 +
              (((lane96 S i / 2 ^ 79) % 512) + lane96 actOdd i) * 2 ^ 79 +
              ((lane96 S i / 2 ^ 88) + lane96 pActEven i) * 2 ^ 88 := by
            change lane96 ((tHalf + tAdd) + (tJK + (tPJ + tK))) i = _
            rw [hS'_lane i hi, h12_lane i hi, htHalf_lane i hi, htAdd_lane i hi,
              h345_lane i hi, htJK_lane i hi, h45_lane i hi,
              htPJ_eq, htK_eq, htPJ_lane i hi, htK_lane i hi]
            ring
          obtain ⟨hkb_le, hjb_lt⟩ := hwf i hi
          have hz_lt := hz76 i hi
          have hz'_lt78 : ((lane96 S i % 2 ^ 78) / 2) +
              (if lane96 actOdd i = 1 then (lane96 S i % 2 ^ 78) + 1 else 0) < 2 ^ 78 := by
            split_ifs <;> omega
          have hao1 := hao_01 i hi
          have hjb'_lt : ((lane96 S i / 2 ^ 79) % 512) + lane96 actOdd i < 512 := by omega
          have hkb'_le : (lane96 S i / 2 ^ 88) + lane96 pActEven i ≤ 128 := by
            by_cases hkb128 : lane96 S i / 2 ^ 88 = 128
            · have hdn1 : lane96 done i = 1 := by rw [hdone_lane i hi, hkb128]
              have hact0 : lane96 active i = 0 := by
                rw [hact_lane i hi, show lane96 m1 i = 1 from lane96_repMask (by decide) hi, hdn1]
              have hao0 : lane96 actOdd i = 0 := by rw [hao_lane i hi, hact0, mul_zero]
              have hae0 : lane96 pActEven i = 0 := by rw [hpAE_lane i hi, hact0, hao0]; simp
              omega
            · have := hpAE_01 i hi; omega
          obtain ⟨_, _, hjb_u', hkb_u'⟩ := unpack_lane hz'_lt78 hao1 hjb'_lt hkb'_le hu'
          exact ⟨by rw [hkb_u']; exact hkb'_le, by rw [hjb_u']; omega⟩
        · obtain ⟨z, p, j, k, hz_pos, hp, hkQ, hBj, hkQp, htot, hu, hz78, hjb512⟩ := hinv
          obtain ⟨hu_z, hu_p, hu_jb, hu_kb⟩ := unpack_lane hz78 hp hjb512 (by omega) hu
          have hz_lt76 : z < 2 ^ 76 := by rw [← hu_z]; exact hz76 t ht
          have hjb_step : (255 + j - B) + 1 < 512 := by
            have := (hwf t ht).2; rw [hu_jb] at this; omega
          have hu_mod2 : lane96 S t % 2 = z % 2 := by
            have : lane96 S t = z + 2 * (p * 2 ^ 77 + (255 + j - B) * 2 ^ 78 + (128 + k - Q) * 2 ^ 87) := by
              rw [hu]; ring
            omega
          have hu' : lane96 S' t =
              ((z / 2) + (if lane96 actOdd t = 1 then z + 1 else 0)) +
              (lane96 actOdd t) * 2 ^ 78 +
              ((255 + j - B) + lane96 actOdd t) * 2 ^ 79 +
              ((128 + k - Q) + lane96 pActEven t) * 2 ^ 88 := by
            change lane96 ((tHalf + tAdd) + (tJK + (tPJ + tK))) t = _
            rw [hS'_lane t ht, h12_lane t ht, htHalf_lane t ht, htAdd_lane t ht,
              h345_lane t ht, htJK_lane t ht, h45_lane t ht,
              htPJ_eq, htK_eq, htPJ_lane t ht, htK_lane t ht, hu_z, hu_jb, hu_kb]
            ring
          by_cases hk_done : k = Q
          · have hp0 : p = 0 := hkQp hk_done
            have hdn1 : lane96 done t = 1 := by rw [hdone_lane t ht, hu_kb, hk_done]; simp
            have hact0 : lane96 active t = 0 := by
              rw [hact_lane t ht, show lane96 m1 t = 1 from lane96_repMask (by decide) ht, hdn1]
            have hao0 : lane96 actOdd t = 0 := by rw [hao_lane t ht, hact0, mul_zero]
            have hae0 : lane96 pActEven t = 0 := by rw [hpAE_lane t ht, hact0, hao0]; simp
            refine ⟨z / 2, 0, j, Q, fun hlt => by omega, by decide, le_refl Q, hBj, fun _ => rfl, ?_, ?_, by omega, hjb512⟩
            · rw [← htot, hk_done, hp0]; unfold stateTotal
              have h1 : (if (z / 2) % 2 = 0 then Q + 0 else Q) = Q := by split_ifs <;> rfl
              have h2 : (if z % 2 = 0 then Q + 0 else Q) = Q := by split_ifs <;> rfl
              simp only [h1, h2, Nat.sub_self, oddStepsInBlocks]
            · rw [hu', hao0, hae0, hk_done]; simp
          · have hk_lt : k < Q := by omega
            have hz : 0 < z := hz_pos hk_lt
            have hdn0 : lane96 done t = 0 := by
              rw [hdone_lane t ht, hu_kb]; exact Nat.div_eq_of_lt (by omega)
            have hact1 : lane96 active t = 1 := by
              rw [hact_lane t ht, show lane96 m1 t = 1 from lane96_repMask (by decide) ht, hdn0]
            rcases Nat.mod_two_eq_zero_or_one z with hev | hod
            · have hao0 : lane96 actOdd t = 0 := by rw [hao_lane t ht, hu_mod2, hev, zero_mul]
              have hae_p : lane96 pActEven t = p := by
                rw [hpAE_lane t ht, hu_p, hact1, hao0]; omega
              refine ⟨z / 2, 0, j, k + p, fun _ => by omega, by decide, by omega, hBj, fun _ => rfl, ?_, ?_, by omega, hjb512⟩
              · rw [stateTotal_step_even hz hev, htot]
              · rw [hu', hao0, hae_p, if_neg (by decide : ¬(0 = 1)),
                  show (128 + k - Q) + p = 128 + (k + p) - Q by omega]; ring
            · have hao1 : lane96 actOdd t = 1 := by rw [hao_lane t ht, hu_mod2, hod, hact1, one_mul]
              have hae0 : lane96 pActEven t = 0 := by rw [hpAE_lane t ht, hact1, hao1]; simp
              refine ⟨(3 * z + 1) / 2, 1, j + 1, k, fun _ => by omega, le_refl 1, hkQ, by omega, fun _ => by omega, ?_, ?_, by omega, by omega⟩
              · rw [stateTotal_step_odd hod hk_lt, htot]
              · rw [hu', hao1, hae0, if_pos rfl,
                  show (z / 2) + (z + 1) = (3 * z + 1) / 2 by omega,
                  show (255 + j - B) + 1 = 255 + (j + 1) - B by omega]; ring
        · exact hok
    · have hgf : Nat.beq (Nat.land S mGuard) 0 = false := Bool.eq_false_iff.mpr hg
      rw [hgf] at hok; exact Bool.noConfusion hok

/-- Map trajectory index `t < 2^(bBits + rem)` to its leaf cylinder index in `[cLo, cLo + 2^rem)`. -/
private def cylOf : ℕ → ℕ → ℕ → ℕ
  | 0, cLo, _ => cLo
  | rem + 1, cLo, t =>
    if t % 2 = 0 then cylOf rem cLo (t / 2)
    else cylOf rem (cLo + 2 ^ rem) (t / 2)

private lemma cylOf_bounds : ∀ (rem cLo t : ℕ), cLo ≤ cylOf rem cLo t ∧ cylOf rem cLo t < cLo + 2 ^ rem
  | 0, cLo, _ => by simp [cylOf]
  | rem + 1, cLo, t => by
    unfold cylOf
    by_cases hev : t % 2 = 0
    · rw [if_pos hev]
      obtain ⟨h1, h2⟩ := cylOf_bounds rem cLo (t / 2)
      exact ⟨h1, by rw [pow_succ']; omega⟩
    · rw [if_neg hev]
      obtain ⟨h1, h2⟩ := cylOf_bounds rem (cLo + 2 ^ rem) (t / 2)
      exact ⟨by omega, by rw [pow_succ']; omega⟩

private lemma walkParityTree_false_of_over
    {bBits Q B fuel qLo qHi twoPow76 m1 mHalf mGuard mJK mJOver numCaps packedCaps : ℕ} :
    ∀ (rem cLo twoPowNi v p3j j k p c : ℕ),
      Q ≤ k → B < j →
      cLo ≤ c → c < cLo + 2 ^ rem →
      qLo ≤ c → c < qHi →
      walkParityTree bBits Q B fuel qLo qHi twoPow76 m1 mHalf mGuard mJK mJOver numCaps packedCaps
        rem cLo twoPowNi v p3j j k p = false
  | 0, cLo, twoPowNi, v, p3j, j, k, p, c, hQk, hBj, hc1, hc2, hq1, hq2 => by
    have hc : c = cLo := by simp at hc2; omega
    subst hc
    unfold walkParityTree
    have hdisj : (Nat.ble qHi c || Nat.ble (Nat.add c 1) qLo) = false := by
      simp only [Bool.or_eq_false_iff, ble_eq_false_iff, nat_add_eq]; omega
    rw [hdisj, if_neg (by decide)]; simp only [forceB_eq]
    have hpr : isNodePruned Q B (Nat.add v (Nat.mul p3j (Nat.sub twoPowNi 1))) j k numCaps packedCaps = false := by
      unfold isNodePruned
      rw [if_pos (Nat.ble_eq.mpr hQk), ble_eq_false_iff]; omega
    rw [hpr, if_neg (by decide)]
    have hlt : Nat.blt k Q = false := by rw [blt_eq_false_iff]; omega
    simp [hlt]
  | rem + 1, cLo, twoPowNi, v, p3j, j, k, p, c, hQk, hBj, hc1, hc2, hq1, hq2 => by
    unfold walkParityTree; simp only [forceB_eq]
    have hsh1 : Nat.add cLo (Nat.shiftLeft 1 (Nat.add rem 1)) = cLo + 2 ^ (rem + 1) := by
      rw [nat_add_eq, nat_add_eq, nat_shiftLeft_one]
    have hsh0 : Nat.add cLo (Nat.shiftLeft 1 rem) = cLo + 2 ^ rem := by
      rw [nat_add_eq, nat_shiftLeft_one]
    rw [hsh1, hsh0]
    have hdisj : (Nat.ble qHi cLo || Nat.ble (cLo + 2 ^ (rem + 1)) qLo) = false := by
      simp only [Bool.or_eq_false_iff, ble_eq_false_iff]; omega
    rw [hdisj, if_neg (by decide)]
    have hpr : isNodePruned Q B (Nat.add v (Nat.mul p3j (Nat.sub twoPowNi 1))) j k numCaps packedCaps = false := by
      unfold isNodePruned
      rw [if_pos (Nat.ble_eq.mpr hQk), ble_eq_false_iff]; omega
    rw [hpr, if_neg (by decide)]
    by_cases hcm : c < cLo + 2 ^ rem
    · have hl : (if Nat.beq (Nat.land v 1) 1 then
          walkParityTree bBits Q B fuel qLo qHi twoPow76 m1 mHalf mGuard mJK mJOver numCaps packedCaps
            rem cLo (Nat.shiftRight twoPowNi 1) (Nat.shiftRight (Nat.add (Nat.mul 3 v) 1) 1)
            (Nat.mul 3 p3j) (Nat.add j 1) k 1
        else
          walkParityTree bBits Q B fuel qLo qHi twoPow76 m1 mHalf mGuard mJK mJOver numCaps packedCaps
            rem cLo (Nat.shiftRight twoPowNi 1) (Nat.shiftRight v 1)
            p3j j (Nat.add k p) 0) = false := by
        split_ifs
        · exact walkParityTree_false_of_over rem cLo _ _ _ (Nat.add j 1) k 1 c
            hQk (by change B < j + 1; omega) hc1 hcm hq1 hq2
        · exact walkParityTree_false_of_over rem cLo _ _ _ j (Nat.add k p) 0 c
            (by change Q ≤ k + p; omega) hBj hc1 hcm hq1 hq2
      rw [hl, Bool.false_and]
    · have hr : (if Nat.beq (Nat.land (Nat.add v p3j) 1) 1 then
          walkParityTree bBits Q B fuel qLo qHi twoPow76 m1 mHalf mGuard mJK mJOver numCaps packedCaps
            rem (cLo + 2 ^ rem) (Nat.shiftRight twoPowNi 1)
            (Nat.shiftRight (Nat.add (Nat.mul 3 (Nat.add v p3j)) 1) 1)
            (Nat.mul 3 p3j) (Nat.add j 1) k 1
        else
          walkParityTree bBits Q B fuel qLo qHi twoPow76 m1 mHalf mGuard mJK mJOver numCaps packedCaps
            rem (cLo + 2 ^ rem) (Nat.shiftRight twoPowNi 1)
            (Nat.shiftRight (Nat.add v p3j) 1)
            p3j j (Nat.add k p) 0) = false := by
        have hc2' : c < (cLo + 2 ^ rem) + 2 ^ rem := by rw [pow_succ'] at hc2; omega
        split_ifs
        · exact walkParityTree_false_of_over rem (cLo + 2 ^ rem) _ _ _ (Nat.add j 1) k 1 c
            hQk (by change B < j + 1; omega) (by omega) hc2' hq1 hq2
        · exact walkParityTree_false_of_over rem (cLo + 2 ^ rem) _ _ _ j (Nat.add k p) 0 c
            (by change Q ≤ k + p; omega) hBj (by omega) hc2' hq1 hq2
      rw [hr, Bool.and_false]

private lemma walkParityTree_sound
    {bBits Q B fuel qLo qHi numCaps packedCaps : ℕ}
    (hQ128 : Q ≤ 128) (hB255 : B ≤ 255)
    (hvalid : PackedCapsValid numCaps packedCaps) :
    let m1 := repMask bBits 1 96
    let mHalf := Nat.mul m1 (Nat.sub (Nat.shiftLeft 1 75) 1)
    let mGuard := Nat.mul 3 (Nat.shiftLeft m1 76)
    let mJK := Nat.mul m1 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 17) 1) 79)
    let mJOver := Nat.shiftLeft m1 87
    ∀ (rem cLo twoPowNi v p3j j k p t : ℕ),
      twoPowNi = 2 ^ (bBits + rem) →
      0 < v → p3j % 2 = 1 → p ≤ 1 →
      t < 2 ^ (bBits + rem) →
      qLo ≤ cylOf rem cLo t → cylOf rem cLo t < qHi →
      walkParityTree bBits Q B fuel qLo qHi (2 ^ 76) m1 mHalf mGuard mJK mJOver numCaps packedCaps
        rem cLo twoPowNi v p3j j k p = true →
      stateTotal Q (v + p3j * t) j k p ≤ B := by
  intro m1 mHalf mGuard mJK mJOver rem
  induction rem with
  | zero =>
    intro cLo twoPowNi v p3j j k p t hpow hv hp3j hp ht hq1 hq2 hok
    simp only [cylOf] at hq1 hq2
    rw [Nat.add_zero] at hpow ht
    unfold walkParityTree at hok
    have hdisj : (Nat.ble qHi cLo || Nat.ble (Nat.add cLo 1) qLo) = false := by
      simp only [Bool.or_eq_false_iff, ble_eq_false_iff, nat_add_eq]; omega
    rw [hdisj, if_neg (by decide)] at hok; simp only [forceB_eq] at hok
    set vmax := Nat.add v (Nat.mul p3j (Nat.sub twoPowNi 1))
    have hz_pos : 0 < v + p3j * t := by omega
    have hz_max : v + p3j * t ≤ vmax := by
      dsimp only [vmax]; change v + p3j * t ≤ v + p3j * (twoPowNi - 1)
      have : t ≤ twoPowNi - 1 := by omega
      have := Nat.mul_le_mul_left p3j this; omega
    by_cases hpr : isNodePruned Q B vmax j k numCaps packedCaps = true
    · exact isNodePruned_sound hz_pos hz_max hvalid hpr
    · rw [if_neg hpr] at hok
      set g := (Nat.blt k Q && Nat.ble j B && Nat.ble fuel 255 && Nat.blt vmax (2 ^ 76))
      by_cases hg : g = true
      · rw [if_pos hg] at hok
        dsimp only [g] at hg
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hg
        obtain ⟨⟨⟨hkQ, hjB⟩, hfuel255⟩, hv76⟩ := hg
        set lane0 := Nat.add v
          (Nat.add (Nat.shiftLeft p 78)
            (Nat.add (Nat.shiftLeft (Nat.sub (Nat.add 255 j) B) 79)
                     (Nat.shiftLeft (Nat.sub (Nat.add 128 k) Q) 88)))
        have hlane0_eq : lane0 = v + p * 2 ^ 78 + (255 + j - B) * 2 ^ 79 + (128 + k - Q) * 2 ^ 88 := by
          dsimp only [lane0]
          change v + ((p <<< 78) + (((255 + j - B) <<< 79) + ((128 + k - Q) <<< 88))) = _
          simp only [Nat.shiftLeft_eq]; ring
        have hmax96 : lane0 + p3j * (2 ^ (0 + bBits) - 1) < 2 ^ 96 := by
          rw [zero_add, ← hpow, hlane0_eq]
          have hvmax_eq : vmax = v + p3j * (twoPowNi - 1) := rfl
          omega
        have hlane0_lt : lane0 < 2 ^ (96 * 2 ^ 0) := by omega
        have hlane0_lt96 : lane0 < 2 ^ 96 := hlane0_lt
        obtain ⟨hcyl_lt, hcyl_lanes⟩ := buildCyl96_go bBits 0 lane0 p3j hmax96 lane0 hlane0_lt
          (fun i hi => by
            rcases (by omega : i = 0) with rfl
            unfold lane96
            rw [mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlane0_lt96, mul_zero, add_zero])
        simp only [zero_add, repMask, pow_zero, mul_one] at hcyl_lt hcyl_lanes
        apply simd96Loop_sound hQ128 ht fuel (buildCyl96 bBits lane0 1 p3j 96) hcyl_lt
        · intro i hi
          have hli : lane96 (buildCyl96 bBits lane0 1 p3j 96) i =
              (v + p3j * i) + p * 2 ^ 78 + (255 + j - B) * 2 ^ 79 + (128 + k - Q) * 2 ^ 88 := by
            rw [hcyl_lanes i hi, hlane0_eq]; ring
          have hzi78 : v + p3j * i < 2 ^ 78 := by
            have : i ≤ twoPowNi - 1 := by omega
            have : p3j * i ≤ p3j * (twoPowNi - 1) := Nat.mul_le_mul_left _ this
            have hvmax_eq : vmax = v + p3j * (twoPowNi - 1) := rfl
            omega
          obtain ⟨_, _, hjb, hkb⟩ := unpack_lane hzi78 hp (by omega) (by omega) hli
          exact ⟨by rw [hkb]; omega, by rw [hjb]; omega⟩
        · refine ⟨v + p3j * t, p, j, k, fun _ => hz_pos, hp, by omega, by omega, fun _ => by omega,
            rfl, ?_, by omega, by omega⟩
          rw [hcyl_lanes t ht, hlane0_eq]; ring
        · exact hok
      · rw [if_neg hg] at hok; exact Bool.noConfusion hok
  | succ rem ih =>
    intro cLo twoPowNi v p3j j k p t hpow hv hp3j hp ht hq1 hq2 hok
    by_cases hk : k < Q
    · unfold walkParityTree at hok; simp only [forceB_eq] at hok
      obtain ⟨hc1, hc2⟩ := cylOf_bounds (rem + 1) cLo t
      have hsh1 : Nat.add cLo (Nat.shiftLeft 1 (Nat.add rem 1)) = cLo + 2 ^ (rem + 1) := by
        rw [nat_add_eq, nat_add_eq, nat_shiftLeft_one]
      have hsh0 : Nat.add cLo (Nat.shiftLeft 1 rem) = cLo + 2 ^ rem := by
        rw [nat_add_eq, nat_shiftLeft_one]
      have hdisj : (Nat.ble qHi cLo || Nat.ble (Nat.add cLo (Nat.shiftLeft 1 (Nat.add rem 1))) qLo) = false := by
        rw [hsh1]; simp only [Bool.or_eq_false_iff, ble_eq_false_iff]; omega
      rw [hdisj, if_neg (by decide)] at hok
      set vmax := Nat.add v (Nat.mul p3j (Nat.sub twoPowNi 1))
      have hz_pos : 0 < v + p3j * t := by omega
      have hz_max : v + p3j * t ≤ vmax := by
        dsimp only [vmax]; change v + p3j * t ≤ v + p3j * (twoPowNi - 1)
        have : t ≤ twoPowNi - 1 := by omega
        have := Nat.mul_le_mul_left p3j this; omega
      by_cases hpr : isNodePruned Q B vmax j k numCaps packedCaps = true
      · exact isNodePruned_sound hz_pos hz_max hvalid hpr
      · rw [if_neg hpr] at hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hokL, hokR⟩ := hok
        have hnextPow : Nat.shiftRight twoPowNi 1 = 2 ^ (bBits + rem) := by
          change twoPowNi >>> 1 = _; rw [hpow, Nat.shiftRight_eq_div_pow, pow_one,
            show bBits + (rem + 1) = (bBits + rem) + 1 by ring, pow_succ',
            Nat.mul_div_right _ (by decide)]
        have ht2 : t / 2 < 2 ^ (bBits + rem) := by
          rw [show bBits + (rem + 1) = (bBits + rem) + 1 by ring, pow_succ'] at ht; omega
        have hland1 (x : ℕ) : Nat.beq (Nat.land x 1) 1 = decide (x % 2 = 1) := by
          have : Nat.land x 1 = x % 2 := by
            change x &&& (2 ^ 1 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod x 1
          rw [this]
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · rw [h0]; rfl
          · rw [h1]; rfl
        rcases Nat.mod_two_eq_zero_or_one t with htev | htod
        · -- Left branch (`t = 2 * (t / 2)`)
          have hcyl : cylOf (rem + 1) cLo t = cylOf rem cLo (t / 2) := by simp [cylOf, htev]
          rw [hcyl] at hq1 hq2
          set k2 := t / 2
          have ht_eq : t = 2 * k2 := by dsimp only [k2]; omega
          have hsum0 : v + p3j * t = v + 2 * (p3j * k2) := by rw [ht_eq]; ring
          rw [hland1 v] at hokL
          rcases Nat.mod_two_eq_zero_or_one v with hvev | hvod
          · simp only [decide_eq_false (by omega : ¬(v % 2 = 1)), Bool.false_eq_true, ↓reduceIte] at hokL
            have hv0 : Nat.shiftRight v 1 = v / 2 := by
              change v >>> 1 = _; rw [Nat.shiftRight_eq_div_pow, pow_one]
            rw [hv0, nat_add_eq] at hokL
            have hstep := ih cLo (Nat.shiftRight twoPowNi 1) (v / 2) p3j j (k + p) 0 k2
              hnextPow (by omega) hp3j (by decide) ht2 hq1 hq2 hokL
            have hzeq : v / 2 + p3j * k2 = (v + p3j * t) / 2 := by rw [hsum0]; omega
            have hzev : (v + p3j * t) % 2 = 0 := by rw [hsum0]; omega
            rw [hzeq, stateTotal_step_even hz_pos hzev] at hstep
            exact hstep
          · simp only [decide_eq_true hvod, ↓reduceIte] at hokL
            have hv0 : Nat.shiftRight (Nat.add (Nat.mul 3 v) 1) 1 = (3 * v + 1) / 2 := by
              change (3 * v + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow, pow_one]
            rw [hv0, nat_mul_eq, nat_add_eq] at hokL
            have hstep := ih cLo (Nat.shiftRight twoPowNi 1) ((3 * v + 1) / 2) (3 * p3j) (j + 1) k 1 k2
              hnextPow (by omega) (by omega) (le_refl 1) ht2 hq1 hq2 hokL
            have h3_0 : 3 * (v + p3j * t) + 1 = (3 * v + 1) + 2 * (3 * p3j * k2) := by
              rw [hsum0]; ring
            have hzeq : (3 * v + 1) / 2 + (3 * p3j) * k2 = (3 * (v + p3j * t) + 1) / 2 := by
              rw [h3_0, mul_assoc]; omega
            have hzod : (v + p3j * t) % 2 = 1 := by rw [hsum0]; omega
            rw [hzeq, stateTotal_step_odd hzod hk] at hstep
            exact hstep
        · -- Right branch (`t = 2 * (t / 2) + 1`)
          have hcyl : cylOf (rem + 1) cLo t = cylOf rem (cLo + 2 ^ rem) (t / 2) := by
            conv_lhs => unfold cylOf
            rw [if_neg (by omega)]
          rw [hcyl] at hq1 hq2
          rw [hsh0, show Nat.add v p3j = v + p3j from rfl] at hokR
          set k2 := t / 2
          have ht_eq : t = 2 * k2 + 1 := by dsimp only [k2]; omega
          set z1 := v + p3j
          rw [hland1 z1] at hokR
          rcases Nat.mod_two_eq_zero_or_one z1 with hz1ev | hz1od
          · simp only [decide_eq_false (by omega : ¬(z1 % 2 = 1)), Bool.false_eq_true, ↓reduceIte] at hokR
            have hv1 : Nat.shiftRight z1 1 = z1 / 2 := by
              change z1 >>> 1 = _; rw [Nat.shiftRight_eq_div_pow, pow_one]
            rw [hv1, nat_add_eq] at hokR
            have hstep := ih (cLo + 2 ^ rem) (Nat.shiftRight twoPowNi 1) (z1 / 2) p3j j (k + p) 0 k2
              hnextPow (by dsimp only [z1] at hz1ev ⊢; omega) hp3j (by decide) ht2 hq1 hq2 hokR
            have hsum_ev : v + p3j * t = z1 + 2 * (p3j * k2) := by
              dsimp only [z1]; rw [ht_eq]; ring
            have hzeq : z1 / 2 + p3j * k2 = (v + p3j * t) / 2 := by
              rw [hsum_ev]; omega
            have hzev : (v + p3j * t) % 2 = 0 := by rw [hsum_ev]; omega
            rw [hzeq, stateTotal_step_even hz_pos hzev] at hstep
            exact hstep
          · simp only [decide_eq_true hz1od, ↓reduceIte] at hokR
            have hv1 : Nat.shiftRight (Nat.add (Nat.mul 3 z1) 1) 1 = (3 * z1 + 1) / 2 := by
              change (3 * z1 + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow, pow_one]
            rw [hv1, nat_mul_eq, nat_add_eq] at hokR
            have hstep := ih (cLo + 2 ^ rem) (Nat.shiftRight twoPowNi 1) ((3 * z1 + 1) / 2) (3 * p3j) (j + 1) k 1 k2
              hnextPow (by omega) (by omega) (le_refl 1) ht2 hq1 hq2 hokR
            have hsum_od : v + p3j * t = z1 + 2 * (p3j * k2) := by
              dsimp only [z1]; rw [ht_eq]; ring
            have h3_od : 3 * (v + p3j * t) + 1 = (3 * z1 + 1) + 2 * (3 * p3j * k2) := by
              rw [hsum_od]; ring
            have hzeq : (3 * z1 + 1) / 2 + (3 * p3j) * k2 = (3 * (v + p3j * t) + 1) / 2 := by
              rw [h3_od, mul_assoc]; omega
            have hzod : (v + p3j * t) % 2 = 1 := by rw [hsum_od]; omega
            rw [hzeq, stateTotal_step_odd hzod hk] at hstep
            exact hstep
    · -- Case `Q ≤ k`: if `j ≤ B` immediate, else `walkParityTree` evaluates to `false`!
      by_cases hjB : j ≤ B
      · unfold stateTotal
        have : Q ≤ (if (v + p3j * t) % 2 = 0 then k + p else k) := by split_ifs <;> omega
        rw [Nat.sub_eq_zero_of_le this, oddStepsInBlocks]; omega
      · obtain ⟨hc1, hc2⟩ := cylOf_bounds (rem + 1) cLo t
        have hQk : Q ≤ k := by omega
        have hBj : B < j := by omega
        have hfalse := walkParityTree_false_of_over
          (bBits := bBits) (Q := Q) (B := B) (fuel := fuel) (qLo := qLo) (qHi := qHi)
          (twoPow76 := 2 ^ 76) (m1 := m1) (mHalf := mHalf) (mGuard := mGuard)
          (mJK := mJK) (mJOver := mJOver) (numCaps := numCaps) (packedCaps := packedCaps)
          (rem + 1) cLo twoPowNi v p3j j k p
          (cylOf (rem + 1) cLo t) hQk hBj hc1 hc2 hq1 hq2
        rw [hfalse] at hok; exact Bool.noConfusion hok

private lemma certTreeRange_check_point
    {N bBits Q B fuel numCaps packedCaps lo hi c : ℕ}
    (hcert : CertTreeRange N bBits Q B fuel numCaps packedCaps lo hi)
    (hlo : lo ≤ c) (hhi : c < hi) :
    ∃ a b, a ≤ c ∧ c < b ∧ checkTreeRange N bBits Q B fuel a b numCaps packedCaps = true := by
  induction hcert with
  | leaf h => exact ⟨_, _, hlo, hhi, h⟩
  | @join lo mid hi _ _ ihl ihr =>
    by_cases hcm : c < mid
    · exact ihl hlo hcm
    · exact ihr (by omega) hhi

/-- Top-level soundness theorem: any complete `CertTreeRange` from `0` to `2^(N - 1 - bBits)`
whose `packedCaps` entries are valid proves `RiseCap.Valid ⟨Q, N, B⟩`. -/
theorem CertTreeRange.sound
    {N bBits Q B fuel numCaps packedCaps : ℕ}
    (hN : 1 + bBits ≤ N)
    (hvalid : PackedCapsValid numCaps packedCaps)
    (hcert : CertTreeRange N bBits Q B fuel numCaps packedCaps 0 (2 ^ (N - (1 + bBits)))) :
    RiseCap.Valid ⟨Q, N, B⟩ := by
  intro x hodd hxlt
  have ht_lt : x / 2 < 2 ^ (N - 1) := by
    have hN1 : N = (N - 1) + 1 := by omega
    rw [hN1, pow_succ'] at hxlt; omega
  have hx_eq : x = 1 + 2 * (x / 2) := by omega
  set remDepth := N - (1 + bBits)
  obtain ⟨_, hc_lt⟩ := cylOf_bounds remDepth 0 (x / 2)
  rw [zero_add] at hc_lt
  obtain ⟨a, b, hac, hcb, hchk⟩ := certTreeRange_check_point hcert (Nat.zero_le _) hc_lt
  unfold checkTreeRange at hchk
  set g := (Nat.ble 1 Q && Nat.ble (Nat.add 1 bBits) N &&
    Nat.ble Q 64 && Nat.ble B 255 && Nat.ble fuel 255)
  by_cases hg : g = true
  · rw [if_pos hg] at hchk
    simp only [forceB_eq] at hchk
    dsimp only [g] at hg
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hg
    obtain ⟨⟨⟨⟨hQ1, _⟩, hQ64⟩, hB255⟩, _⟩ := hg
    have hshN1 : Nat.shiftLeft 1 (Nat.sub N 1) = 2 ^ (bBits + remDepth) := by
      change 1 <<< (N - 1) = _; rw [Nat.shiftLeft_eq, one_mul]
      congr 1; dsimp only [remDepth]; omega
    have hsh76 : Nat.shiftLeft 1 76 = 2 ^ 76 := by
      change 1 <<< 76 = _; rw [Nat.shiftLeft_eq, one_mul]
    rw [hsh76] at hchk
    have ht_brem : x / 2 < 2 ^ (bBits + remDepth) := by
      have : bBits + remDepth = N - 1 := by dsimp only [remDepth]; omega
      rwa [this]
    have htot := walkParityTree_sound (by omega : Q ≤ 128) hB255 hvalid
      remDepth 0 (Nat.shiftLeft 1 (Nat.sub N 1)) 2 3 1 0 1 (x / 2)
      hshN1 (by decide) (by decide) (le_refl 1) ht_brem hac hcb hchk
    rw [stateTotal_root hQ1, ← hx_eq] at htot
    exact htot
  · rw [if_neg hg] at hchk; exact Bool.noConfusion hchk

end Collatz.MCycles.SimdPyramid
