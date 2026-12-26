import Collatz.FourRise.PureKernel
import Collatz.FourRise.Size532.Grid
import Collatz.FourRise.StreamSound
import Collatz.RiseCaps

/-!
# Soundness Bridge from Zero-Mathlib `PureKernel` to `FourRise.Cap`

Connects pure-`Std` `PureDone` certificates produced by `Collatz.FourRise.PureBuilder` directly
to `BandMin` (`s ≥ sMin`) and combines `BandMin` with an analytical 2-rise upper bound for
small `a + c < sMin` (`steps 4 x ≤ a + c + steps 2 z ≤ B`), keeping all heavy certificate
modules `Mathlib`-free and resonance-free.
-/

namespace Collatz.FourRise.PureBridge

open Collatz.FourRise Collatz.FourRise.PureKernel
open Collatz.FourRise.Dyadic Collatz.FourRise.Dyadic.Windows Collatz.FourRise.Stream

/-- Lower-cutoff normalized window band (`s ≥ sMin`), covering both standard `(T + 1)`-grid
representatives `(a - 1) % (T + 1) = 0` with `s ≥ sMin` and the `sMin - 1` clamped boundary
pairs `(a, sMin)` (`1 ≤ a < sMin`) reached when `A_std + c < sMin ≤ a_orig + c`. -/
def BandMin (sMin N B P k L U T G : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ (a s l : ℕ), 1 ≤ a → a < s → sMin ≤ s →
    ((a - 1) % (T + 1) = 0 ∨ s = sMin) →
    1 ≤ l → l < U → s + l < N →
    let M := Windows.width N G s l
    let m := k - T
    let Z := base P (u a) (u s) l
    (M - s < U → Dyadic.restore N B T (Z % 2 ^ M) = true) ∧
    ∀ f, l < f → L ≤ f → f < U → s + f < M →
      ∀ C, Key m u C →
        let r := candidate P m Z (u s) f C
        r < 2 ^ M → Dyadic.restore N B T r = true

private theorem nat_land_mask (x n : Nat) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 n) 1) = x % 2 ^ n := by
  change x &&& (1 <<< n - 1) = x % 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_shl_one (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem minPure_eq (a b : ℕ) : minPure a b = min a b := by
  unfold minPure
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos rfl, Nat.min_eq_left h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.le_of_ble_eq_true hb)
    rw [hf, if_neg Bool.false_ne_true, Nat.min_eq_right (by omega)]

private theorem maxPure_eq (a b : ℕ) : maxPure a b = max a b := by
  unfold maxPure
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos rfl, Nat.max_eq_right h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.le_of_ble_eq_true hb)
    rw [hf, if_neg Bool.false_ne_true, Nat.max_eq_left (by omega)]

private theorem widthPure_eq (N G s l : ℕ) : widthPure N G s l = Windows.width N G s l := by
  unfold widthPure Windows.width
  rw [minPure_eq]
  rfl

private theorem restorePure_eq (N B : ℕ) :
    ∀ T z, restorePure (2 ^ N) B T z = Dyadic.restore N B T z
  | 0, z => rfl
  | T + 1, z => by
    unfold restorePure Dyadic.restore
    rw [restorePure_eq N B T]
    rfl

private theorem decodePure_eq {t top : Data} {P m b e : ℕ}
    (hinv : t.inv = top.inv) (hb3 : 3 ≤ b) (hbm : b < m) (hm10 : m ≤ 1023) :
    decodePure t P (Nat.sub (Nat.shiftLeft 1 m) 1) (Nat.add b (Nat.shiftLeft e 10)) =
      tailKey m (top.get P b) e := by
  have hget : t.get P b = top.get P b := by unfold Data.get; rw [hinv]
  have hcode : Nat.add b (Nat.shiftLeft e 10) = b + 1024 * e := by
    change b + (e <<< 10) = b + 1024 * e
    rw [Nat.shiftLeft_eq]; omega
  unfold decodePure
  rw [hcode]
  have hnz : Nat.beq (b + 1024 * e) 0 = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
  rw [hnz, if_neg Bool.false_ne_true]
  have hb_mod : Nat.land (b + 1024 * e) 1023 = b := by
    change (b + 1024 * e) &&& (2 ^ 10 - 1) = b
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have he_div : Nat.shiftRight (b + 1024 * e) 10 = e := by
    change (b + 1024 * e) >>> 10 = e
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 10 = 1024 by decide,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [hb_mod, he_div]
  simp only [show Nat.add 1 b = b + 1 from Nat.add_comm 1 b,
    show Nat.add 1 e = e + 1 from Nat.add_comm 1 e]
  rw [nat_land_mask, hget]
  change (top.get P b * ((1 <<< e) - 1)) % 2 ^ m = tailKey m (top.get P b) e
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  rfl

private theorem checkPureEntry_sound {pt : PureTable} {r w_tag w m C code : ℕ}
    (hrw : r + w = m) (hC : C < 2 ^ m)
    (hok : checkPureEntry (Nat.sub (Nat.shiftLeft 1 16384) 1)
      pt.dat.present pt.pres2 pt.pres3 pt.dat.offsets pt.dat.values pt.dat.drop pt.bmask
      r w_tag (Nat.sub (Nat.shiftLeft 1 w) 1) C code = true) :
    ∀ u, u ≤ 2 →
      pt.contains3 ((C / 2 ^ r + u) % 2 ^ w) w_tag
        ((C / 2 ^ r) * 1048576 + code) = true := by
  have hact_eq : ∀ sl, activeFast3 (Nat.sub (Nat.shiftLeft 1 16384) 1)
      pt.dat.present pt.pres2 pt.pres3 pt.bmask sl w_tag = pt.active3 sl w_tag := fun _ => rfl
  have hrun_eq : ∀ b f, runFast52 (Nat.sub (Nat.shiftLeft 1 16384) 1)
      pt.dat.offsets pt.dat.values pt.dat.drop b f = pt.dat.run 52 b f := fun _ _ => rfl
  have hrun_row : ∀ {x y f}, Nat.shiftRight x pt.dat.drop = Nat.shiftRight y pt.dat.drop →
      pt.dat.run 52 x f = pt.dat.run 52 y f := by
    intro x y f hrow
    unfold Data.run Data.slot
    rw [hrow]
  simp only [checkPureEntry, valB_eq, hact_eq, hrun_eq, Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨ha0, hr0⟩, ha1⟩, hr1⟩, ha2⟩, hr2⟩ := hok
  have hshr : ∀ x y : Nat, x.shiftRight y = x / 2 ^ y := fun x y => Nat.shiftRight_eq_div_pow x y
  have hshl : ∀ x y : Nat, x.shiftLeft y = x * 2 ^ y := fun x y => Nat.shiftLeft_eq x y
  have hadd : ∀ x y : Nat, x.add y = x + y := fun _ _ => rfl
  have _hcw_lt : C / 2 ^ r < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← pow_add, show w + r = m by omega]; exact hC
  have hentry : Nat.add (Nat.shiftLeft (Nat.shiftRight C r) 20) code =
      (C / 2 ^ r) * 1048576 + code := by
    rw [hadd, hshl, hshr]; ring
  rw [hentry] at hr0 hr1 hr2
  have hsl0 : Nat.land (Nat.shiftRight C r) (Nat.sub (Nat.shiftLeft 1 w) 1) =
      (C / 2 ^ r + 0) % 2 ^ w := by rw [nat_land_mask, hshr, Nat.add_zero]
  have hsl1 : Nat.land (Nat.add (Nat.shiftRight C r) 1) (Nat.sub (Nat.shiftLeft 1 w) 1) =
      (C / 2 ^ r + 1) % 2 ^ w := by rw [nat_land_mask, hadd, hshr]
  have hsl2 : Nat.land (Nat.add (Nat.shiftRight C r) 2) (Nat.sub (Nat.shiftLeft 1 w) 1) =
      (C / 2 ^ r + 2) % 2 ^ w := by rw [nat_land_mask, hadd, hshr]
  rw [hsl0] at ha0 hr0 hr1
  rw [hsl1] at ha1 hr1 hr2
  rw [hsl2] at ha2 hr2
  have hrun1 : (!pt.dat.run 52 (Nat.shiftRight ((C / 2 ^ r + 1) % 2 ^ w) w_tag)
      fun a => !Nat.beq a ((C / 2 ^ r) * 1048576 + code)) = true := by
    rcases hr1 with heq | h1'
    · rwa [hrun_row (Nat.eq_of_beq_eq_true heq)]
    · exact h1'
  have hrun2 : (!pt.dat.run 52 (Nat.shiftRight ((C / 2 ^ r + 2) % 2 ^ w) w_tag)
      fun a => !Nat.beq a ((C / 2 ^ r) * 1048576 + code)) = true := by
    rcases hr2 with heq | h2'
    · rwa [hrun_row (Nat.eq_of_beq_eq_true heq)]
    · exact h2'
  intro u hu
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
  · exact (Bool.and_eq_true _ _).mpr ⟨ha0, hr0⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨ha1, hrun1⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨ha2, hrun2⟩

private theorem tailKey_step_pure (m u e : ℕ) :
    (2 * tailKey m u e + u % 2 ^ m) % 2 ^ m = tailKey m u (e + 1) := by
  unfold tailKey
  rw [Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  rw [pow_succ]
  calc 2 * (u * (2 ^ e - 1)) + u
      = u * (2 * (2 ^ e - 1) + 1) := by ring
    _ = u * (2 ^ e * 2 - 1) := by congr 1; omega

private theorem checkPureKeyLoop_at {pt : PureTable} {r w_tag w m b u cnt e0 cur k_off : ℕ}
    (hcur : cur = tailKey m u e0)
    (hok : checkPureKeyLoop (Nat.sub (Nat.shiftLeft 1 16384) 1)
      pt.dat.present pt.pres2 pt.pres3 pt.dat.offsets pt.dat.values pt.dat.drop pt.bmask
      r w_tag (Nat.sub (Nat.shiftLeft 1 w) 1)
      (Nat.sub (Nat.shiftLeft 1 m) 1) b (u % 2 ^ m) cnt e0 cur = true)
    (hk : k_off < cnt) :
    checkPureEntry (Nat.sub (Nat.shiftLeft 1 16384) 1)
      pt.dat.present pt.pres2 pt.pres3 pt.dat.offsets pt.dat.values pt.dat.drop pt.bmask
      r w_tag (Nat.sub (Nat.shiftLeft 1 w) 1)
      (tailKey m u (e0 + k_off)) (Nat.add b (Nat.shiftLeft (e0 + k_off) 10)) = true := by
  induction cnt generalizing e0 cur k_off with
  | zero => omega
  | succ cnt ih =>
    simp only [checkPureKeyLoop, valB_eq, Bool.and_eq_true] at hok
    cases k_off with
    | zero =>
      rw [Nat.add_zero, ← hcur]; exact hok.1
    | succ k' =>
      have hnext : Nat.land (Nat.add (Nat.shiftLeft cur 1) (u % 2 ^ m))
          (Nat.sub (Nat.shiftLeft 1 m) 1) = tailKey m u (e0 + 1) := by
        rw [nat_land_mask]
        change ((cur <<< 1) + u % 2 ^ m) % 2 ^ m = _
        rw [Nat.shiftLeft_eq, pow_one, Nat.mul_comm cur 2, hcur]
        exact tailKey_step_pure m u e0
      have hres := ih (k_off := k') hnext hok.2 (by omega)
      rwa [show e0 + 1 + k' = e0 + (k' + 1) by omega] at hres

private theorem word_mod_pure {z j w : ℕ} (h : j + w ≤ 62) :
    ((z % 2 ^ 62) >>> j) % 2 ^ w = (z >>> j) % 2 ^ w := by
  have hd : 2 ^ j * 2 ^ w ∣ 2 ^ 62 := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 h
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z,
    Nat.mod_mod_of_dvd _ hd]

private theorem sweepFast_at {pt : PureTable}
    {twoN B P T w_tag two_w mask_w two_m mask_m bound Z W_neg v cnt word start j : ℕ}
    (h : sweepFast pt.dat.present pt.pres2 pt.bmask w_tag v mask_w
      (Nat.sub (Nat.shiftLeft 1 16384) 1)
      (slowHitSlot pt pt.pres3 pt.bmask (Nat.sub (Nat.shiftLeft 1 16384) 1)
        twoN B P T w_tag two_w mask_w two_m mask_m bound Z W_neg)
      cnt word start = true)
    (hj : j < cnt) :
    testPureSlot pt twoN B P T w_tag two_w mask_w two_m mask_m bound Z W_neg
      (Nat.land (Nat.add (word >>> j) v) mask_w) (start + j) = true := by
  induction cnt generalizing word start j with
  | zero => omega
  | succ cnt ih =>
    simp only [sweepFast, Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [Nat.shiftRight_zero, Nat.add_zero]
      have h1 := h.1
      set sl := Nat.land (Nat.add word v) mask_w
      change (if Nat.beq (Nat.land (slab pt.dat.present (Nat.shiftRight sl w_tag)) 1) 1 = true then
        if Nat.beq (Nat.land (slab pt.pres2 (bloomH2 pt.bmask sl)) 1) 1 = true then
          slowHitSlot pt pt.pres3 pt.bmask (Nat.sub (Nat.shiftLeft 1 16384) 1)
            twoN B P T w_tag two_w mask_w two_m mask_m bound Z W_neg sl start
        else true
      else true) = true at h1
      unfold testPureSlot PureTable.active3 Data.active
      cases hp1 : Nat.beq (Nat.land (slab pt.dat.present (Nat.shiftRight sl w_tag)) 1) 1
      · simp
      · cases hp2 : Nat.beq (Nat.land (slab pt.pres2 (bloomH2 pt.bmask sl)) 1) 1
        · simp
        · rw [hp1, if_pos rfl, hp2, if_pos rfl] at h1
          unfold slowHitSlot PureTable.active3Fast at h1
          change (!Nat.beq (Nat.land (slab pt.pres3 (bloomH3 pt.bmask sl)) 1) 1 || _) = true at h1
          simpa [hp1, hp2] using h1
    | succ j' =>
      have hi := ih h.2 (j := j') (by omega)
      have hw_sh : Nat.shiftRight word 1 >>> j' = word >>> (j' + 1) := by
        change (word >>> 1) >>> j' = word >>> (j' + 1)
        rw [← Nat.shiftRight_add, Nat.add_comm 1 j']
      have hf_sh : Nat.add start 1 + j' = start + (j' + 1) := by
        change (start + 1) + j' = start + (j' + 1); omega
      rwa [hw_sh, hf_sh] at hi

private theorem piecesFastLoop_at {pt : PureTable}
    {twoN B P T r w w_tag two_w two_m mask_m bound Z W_neg span : ℕ}
    (hw62 : w < 62) (hspan : span = 62 - w) :
    ∀ k start rem j,
    j < rem → rem ≤ k * span →
    piecesFastLoop pt.dat.present pt.pres2 pt.bmask w_tag r span
      (Nat.land (Nat.add (Nat.shiftRight W_neg r) 1) (Nat.sub (Nat.shiftLeft 1 w) 1))
      (Nat.sub (Nat.shiftLeft 1 w) 1) (Nat.sub (Nat.shiftLeft 1 16384) 1) Z
      (slowHitSlot pt pt.pres3 pt.bmask (Nat.sub (Nat.shiftLeft 1 16384) 1)
        twoN B P T w_tag two_w (Nat.sub (Nat.shiftLeft 1 w) 1) two_m mask_m bound Z W_neg)
      k start rem = true →
    testPureSlot pt twoN B P T w_tag two_w (Nat.sub (Nat.shiftLeft 1 w) 1) two_m mask_m bound Z W_neg
      (Stream.slot r w Z W_neg (start + j)) (start + j) = true := by
  intro k
  induction k with
  | zero => intro start rem j hj hrem _; simp at hrem; omega
  | succ k ih =>
    intro start rem j hj hrem hok
    simp only [piecesFastLoop, valB_eq, Bool.and_eq_true] at hok
    by_cases hjs : j < span
    · rw [minPure_eq] at hok
      have hmin : j < min span rem := Nat.lt_min.mpr ⟨hjs, hj⟩
      have hsw := sweepFast_at hok.1 hmin
      have hsl_eq : Nat.land (Nat.add
          ((Nat.land (Nat.shiftRight Z (Nat.add start r)) m62Pure) >>> j)
          (Nat.land (Nat.add (Nat.shiftRight W_neg r) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)))
          (Nat.sub (Nat.shiftLeft 1 w) 1) =
          Stream.slot r w Z W_neg (start + j) := by
        rw [nat_land_mask, nat_land_mask]
        have hm62 : Nat.land (Nat.shiftRight Z (Nat.add start r)) m62Pure =
            (Z >>> (start + r)) % 2 ^ 62 := by
          change (Z >>> (start + r)) &&& (2 ^ 62 - 1) = _
          exact Nat.and_two_pow_sub_one_eq_mod _ 62
        rw [hm62]
        change (((Z >>> (start + r)) % 2 ^ 62) >>> j + ((W_neg >>> r) + 1) % 2 ^ w) % 2 ^ w =
          ((Z >>> (start + j + r)) + ((W_neg >>> r) + 1)) % 2 ^ w
        rw [Nat.add_mod, word_mod_pure (j := j) (by omega), Nat.mod_mod, ← Nat.add_mod,
          ← Nat.shiftRight_add, show start + r + j = start + j + r by omega]
      rwa [hsl_eq] at hsw
    · have hrem' : rem - span ≤ k * span := by
        rw [Nat.succ_mul] at hrem; omega
      have hres := ih (Nat.add start span) (Nat.sub rem span) (j - span)
        (by change j - span < rem - span; omega) hrem' hok.2
      rwa [show Nat.add start span + (j - span) = start + j by
        change (start + span) + (j - span) = start + j; omega] at hres

private theorem piecesFast_at {pt : PureTable}
    {twoN B P T r w w_tag two_w two_m mask_m bound Z W_neg start n j : ℕ}
    (hw62 : w < 62)
    (hok : piecesFast pt.dat.present pt.pres2 pt.bmask w_tag r w
      (Nat.land (Nat.add (Nat.shiftRight W_neg r) 1) (Nat.sub (Nat.shiftLeft 1 w) 1))
      (Nat.sub (Nat.shiftLeft 1 w) 1) (Nat.sub (Nat.shiftLeft 1 16384) 1) Z start n
      (slowHitSlot pt pt.pres3 pt.bmask (Nat.sub (Nat.shiftLeft 1 16384) 1)
        twoN B P T w_tag two_w (Nat.sub (Nat.shiftLeft 1 w) 1) two_m mask_m bound Z W_neg) = true)
    (hj : j < n) :
    testPureSlot pt twoN B P T w_tag two_w (Nat.sub (Nat.shiftLeft 1 w) 1) two_m mask_m bound Z W_neg
      (Stream.slot r w Z W_neg (start + j)) (start + j) = true := by
  unfold piecesFast at hok
  simp only [valB_eq] at hok
  let span := 62 - w
  have hsp_pos : 0 < span := by unfold span; omega
  have hdiv_le : n ≤ ((n + span - 1) / span) * span := by
    have h1 := Nat.div_add_mod (n + span - 1) span
    have h2 := Nat.mod_lt (n + span - 1) hsp_pos
    have h3 : span * ((n + span - 1) / span) = ((n + span - 1) / span) * span := Nat.mul_comm _ _
    omega
  exact piecesFastLoop_at hw62 rfl ((n + span - 1) / span) start n j hj hdiv_le hok

private theorem divided_add_pure {a b r : ℕ} :
    (a + b) / 2 ^ r = a / 2 ^ r + b / 2 ^ r ∨
      (a + b) / 2 ^ r = a / 2 ^ r + b / 2 ^ r + 1 := by
  have hp : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  have hs : (a % 2 ^ r + b % 2 ^ r) / 2 ^ r < 2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr; rw [Nat.two_mul]; omega
  have hh : (a + b) / 2 ^ r = (a % 2 ^ r + b % 2 ^ r) / 2 ^ r + (a / 2 ^ r + b / 2 ^ r) := by
    rw [← Nat.add_mul_div_left _ _ hp, Nat.mul_add]; congr 1
    have h₁ := Nat.mod_add_div a (2 ^ r)
    have h₂ := Nat.mod_add_div b (2 ^ r)
    omega
  generalize (a % 2 ^ r + b % 2 ^ r) / 2 ^ r = z at hh hs
  rcases (show z = 0 ∨ z = 1 by omega) with h | h
  · left; rw [hh, h, Nat.zero_add]
  · right; rw [hh, h, Nat.add_comm 1]

private theorem residue_pure {P m Z S f C : ℕ} (hc : C < 2 ^ m) :
    candidate P m Z S f C + 2 ^ f * C ≡ Z + 2 ^ f * (2 ^ P - S) [MOD 2 ^ f * 2 ^ m] := by
  unfold candidate
  rw [Nat.mul_comm (2 ^ m)]
  apply ((Nat.mod_modEq _ _).add_right _).trans
  rw [show Z + (2 ^ P - S + (2 ^ m - C)) * 2 ^ f + 2 ^ f * C =
      Z + 2 ^ f * (2 ^ P - S) + 2 ^ f * ((2 ^ m - C) + C) by ring, Nat.sub_add_cancel hc.le]
  exact Nat.add_mod_right _ _

private theorem hitPure {P m r w_dir w_tag chunkE N B T M Z S f C : ℕ} {pt : PureTable} {top : Data}
    (hinv : pt.dat.inv = top.inv) (hce : 0 < chunkE) (hm3 : 3 ≤ m) (hm10 : m ≤ 1023)
    (hrw : r + (w_dir + w_tag) = m) (hw2 : 2 ≤ w_dir + w_tag)
    (hdir : PureDone (pureCodeChunk pt P m r w_dir w_tag chunkE) 0 (codeChunkVol m chunkE))
    (hs : M ≤ r + f)
    (hp : testPureSlot pt (2 ^ N) B P T w_tag
      (Nat.shiftLeft 1 (w_dir + w_tag)) (Nat.sub (Nat.shiftLeft 1 (w_dir + w_tag)) 1)
      (Nat.shiftLeft 1 m) (Nat.sub (Nat.shiftLeft 1 m) 1)
      (Nat.shiftLeft 1 M) Z (2 ^ P - S)
      (Stream.slot r (w_dir + w_tag) Z (2 ^ P - S) f) f = true)
    (hc : Key m (top.get P) C) (hx : candidate P m Z S f C < 2 ^ M) :
    Dyadic.restore N B T (candidate P m Z S f C) = true := by
  set w := w_dir + w_tag
  let nchE := codeChunksPerRow m chunkE
  have hnchE_pos : 0 < nchE := by
    unfold nchE codeChunksPerRow
    change 0 < (m + (chunkE - 1)) / chunkE
    exact Nat.div_pos (by omega) hce
  have hcode_ex : ∃ code, code < 1048576 ∧
      decodePure pt.dat P (Nat.sub (Nat.shiftLeft 1 m) 1) code = C ∧
      ∀ u, u ≤ 2 →
        pt.contains3 ((C / 2 ^ r + u) % 2 ^ w) w_tag
          ((C / 2 ^ r) * 1048576 + code) = true := by
    rcases hc with rfl | ⟨b, e, hb, hbm, he, hle, rfl⟩
    · refine ⟨0, by decide, rfl, ?_⟩
      have h0_lt : 0 < codeChunkVol m chunkE := by
        unfold codeChunkVol; change 0 < (m - 2) * nchE; exact Nat.mul_pos (by omega) hnchE_pos
      have h0 := hdir 0 (Nat.zero_le _) h0_lt
      simp only [pureCodeChunk, valB_eq] at h0
      have hd0 : Nat.div 0 (codeChunksPerRow m chunkE) = 0 := Nat.zero_div _
      have hm0 : Nat.mod 0 (codeChunksPerRow m chunkE) = 0 := Nat.zero_mod _
      rw [hd0, hm0] at h0
      have hb0 : Nat.beq 0 0 = true := rfl
      simp only [hb0, ↓reduceIte] at h0
      exact checkPureEntry_sound hrw (Nat.pow_pos (by decide)) h0
    · refine ⟨Nat.add b (Nat.shiftLeft e 10), ?_, ?_, ?_⟩
      · change b + (e <<< 10) < 1048576; rw [Nat.shiftLeft_eq]; omega
      · exact decodePure_eq hinv hb hbm hm10
      · let j := b - 2
        let cE := (e - 1) / chunkE
        let k_off := (e - 1) % chunkE
        have hk_csz : k_off < chunkE := Nat.mod_lt (e - 1) hce
        have he_decomp : cE * chunkE + k_off = e - 1 := by
          unfold cE k_off; rw [Nat.mul_comm, Nat.add_comm]; exact Nat.mod_add_div (e - 1) chunkE
        have hcE_lt : cE < nchE := by
          unfold nchE codeChunksPerRow
          change cE < (m + (chunkE - 1)) / chunkE
          have hmul_le : (cE + 1) * chunkE ≤ m + (chunkE - 1) := by
            rw [Nat.succ_mul]; omega
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self cE) ((Nat.le_div_iff_mul_le hce).mpr hmul_le)
        have hj_lt : j < m - 2 := by unfold j; omega
        have hkIdx_lt : j * nchE + cE < codeChunkVol m chunkE := by
          unfold codeChunkVol
          have := Nat.mul_le_mul_right nchE hj_lt
          rw [Nat.succ_mul] at this
          change j * nchE + cE < (m - 2) * nchE; omega
        have hj_ok := hdir (j * nchE + cE) (Nat.zero_le _) hkIdx_lt
        have hcoordsE : (j * nchE + cE) / nchE = j ∧ (j * nchE + cE) % nchE = cE := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnchE_pos, Nat.div_eq_of_lt hcE_lt, zero_add,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcE_lt]
          exact ⟨rfl, rfl⟩
        simp only [pureCodeChunk, valB_eq] at hj_ok
        have hdivE : Nat.div (j * nchE + cE) (codeChunksPerRow m chunkE) = j := hcoordsE.1
        have hmodE : Nat.mod (j * nchE + cE) (codeChunksPerRow m chunkE) = cE := hcoordsE.2
        rw [hdivE, hmodE] at hj_ok
        have hnz : Nat.beq j 0 = false :=
          Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; unfold j at this; omega
        have hadd2 : Nat.add j 2 = b := by change (b - 2) + 2 = b; omega
        rw [hnz, if_neg Bool.false_ne_true, hadd2] at hj_ok
        have hble_ehi : Nat.ble (Nat.sub (Nat.add m 1) b) (Nat.add 1 (Nat.mul cE chunkE)) = false :=
          Bool.eq_false_iff.mpr fun h => by
            have := Nat.le_of_ble_eq_true h
            change m + 1 - b ≤ 1 + cE * chunkE at this; omega
        rw [hble_ehi, Bool.false_or, minPure_eq] at hj_ok
        have hget_b : pt.dat.get P b = top.get P b := by unfold Data.get; rw [hinv]
        rw [hget_b] at hj_ok
        have hum_mod : Nat.land (top.get P b) (Nat.sub (Nat.shiftLeft 1 m) 1) =
            (top.get P b) % 2 ^ m := nat_land_mask _ _
        have hcur0_eq : Nat.land (Nat.mul (top.get P b)
            (Nat.sub (Nat.shiftLeft 1 (Nat.add 1 (Nat.mul cE chunkE))) 1))
            (Nat.sub (Nat.shiftLeft 1 m) 1) =
            tailKey m (top.get P b) (1 + cE * chunkE) := by
          rw [nat_land_mask, nat_shl_one]; rfl
        have he0_eq : Nat.add 1 (Nat.mul cE chunkE) = 1 + cE * chunkE := rfl
        rw [hum_mod, hcur0_eq, he0_eq] at hj_ok
        have hk_lt_cnt : k_off < min chunkE (Nat.sub (Nat.add m 1) b - (1 + cE * chunkE)) := by
          change k_off < min chunkE ((m + 1 - b) - (1 + cE * chunkE)); omega
        have hloop := checkPureKeyLoop_at (u := top.get P b) (e0 := 1 + cE * chunkE) (k_off := k_off)
          rfl hj_ok hk_lt_cnt
        rw [show (1 + cE * chunkE) + k_off = e by omega] at hloop
        exact checkPureEntry_sound hrw (Nat.mod_lt _ (Nat.pow_pos (by decide))) hloop
  obtain ⟨code, hcode_lt, hdec, hbins⟩ := hcode_ex
  have hj := residue_pure (P := P) (Z := Z) (S := S) (f := f) hc.bound
  have hm_pos : 0 < 2 ^ f := Nat.pow_pos (by decide)
  have hl : (Z / 2 ^ f + (2 ^ P - S)) % 2 ^ m = (C + candidate P m Z S f C / 2 ^ f) % 2 ^ m := by
    have hh := congrArg (fun a => a / 2 ^ f) (show _ % (2 ^ f * 2 ^ m) = _ from hj.symm)
    simp only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hm_pos] at hh
    rw [Nat.add_comm C]; exact hh
  have hr_le : r ≤ m := by omega
  have he : ((Z / 2 ^ f + (2 ^ P - S)) / 2 ^ r) % 2 ^ w =
      ((C + candidate P m Z S f C / 2 ^ f) / 2 ^ r) % 2 ^ w := by
    have hmw : m - r = w := by omega
    rw [← hmw, ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_div_self (C + candidate P m Z S f C / 2 ^ f),
      ← pow_add, Nat.add_sub_of_le hr_le, hl]
  have hlow : candidate P m Z S f C / 2 ^ f < 2 ^ r := by
    apply (Nat.div_lt_iff_lt_mul hm_pos).mpr
    rw [← pow_add]; exact hx.trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hslot_u : ∃ u, u ≤ 2 ∧
      Stream.slot r w Z (2 ^ P - S) f = (C / 2 ^ r + u) % 2 ^ w := by
    have hv := divided_add_pure (a := Z / 2 ^ f) (b := 2 ^ P - S) (r := r)
    have hy := divided_add_pure (a := C) (b := candidate P m Z S f C / 2 ^ f) (r := r)
    rw [Nat.div_eq_of_lt hlow, Nat.add_zero] at hy
    unfold Stream.slot
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    rcases hv with h1 | h1
    · have h1' : Z / 2 ^ f / 2 ^ r + ((2 ^ P - S) / 2 ^ r + 1) =
          (Z / 2 ^ f + (2 ^ P - S)) / 2 ^ r + 1 := by omega
      rw [h1', ← Nat.mod_add_mod, he, Nat.mod_add_mod]
      rcases hy with h2 | h2 <;> rw [h2]
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, by rw [Nat.add_assoc]⟩
    · have h1' : Z / 2 ^ f / 2 ^ r + ((2 ^ P - S) / 2 ^ r + 1) =
          (Z / 2 ^ f + (2 ^ P - S)) / 2 ^ r := by omega
      rw [h1', he]
      rcases hy with h2 | h2 <;> rw [h2]
      · exact ⟨0, by decide, by rw [Nat.add_zero]⟩
      · exact ⟨1, by decide, rfl⟩
  obtain ⟨u, hu2, hsl_eq⟩ := hslot_u
  set entry := (C / 2 ^ r) * 1048576 + code
  have hhas := hbins u hu2
  unfold testPureSlot at hp
  simp only [valB_eq] at hp
  rw [hsl_eq] at hp
  have hent := PureTable.run_sound3 hhas hp
  have hent_hi : Nat.shiftRight entry 20 = C / 2 ^ r := by
    change ((C / 2 ^ r) * 1048576 + code) >>> 20 = C / 2 ^ r
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 20 = 1048576 by decide,
      Nat.mul_comm (C / 2 ^ r), Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hcode_lt, Nat.add_zero]
  have hent_lo : Nat.land entry 1048575 = code := by
    change ((C / 2 ^ r) * 1048576 + code) &&& (2 ^ 20 - 1) = code
    rw [Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 20 = 1048576 by decide,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcode_lt]
  have hble_true : Nat.ble (Nat.land (Nat.sub (Nat.add ((C / 2 ^ r + u) % 2 ^ w)
      (Nat.shiftLeft 1 w)) (Nat.shiftRight entry 20))
      (Nat.sub (Nat.shiftLeft 1 w) 1)) 2 = true := by
    rw [hent_hi, nat_land_mask, nat_shl_one]
    have h4 : 4 ≤ 2 ^ w := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw2
    have hmod_u : (Nat.sub (Nat.add ((C / 2 ^ r + u) % 2 ^ w) (2 ^ w)) (C / 2 ^ r)) % 2 ^ w = u := by
      change (((C / 2 ^ r + u) % 2 ^ w + 2 ^ w) - C / 2 ^ r) % 2 ^ w = u
      have hcw_lt : C / 2 ^ r < 2 ^ w := by
        apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
        rw [← pow_add, show w + r = m by omega]; exact hc.bound
      have hsub_eq : ((C / 2 ^ r + u) % 2 ^ w + 2 ^ w) - C / 2 ^ r =
          (C / 2 ^ r + u) % 2 ^ w + (2 ^ w - C / 2 ^ r) := by omega
      rw [hsub_eq, Nat.mod_add_mod, show C / 2 ^ r + u + (2 ^ w - C / 2 ^ r) = u + 2 ^ w by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_u]
    exact Nat.ble_eq.mpr hu2
  simp only [hble_true, ↓reduceIte] at hent
  rw [hent_lo, hdec, nat_shl_one, nat_shl_one, restorePure_eq] at hent
  have hcand_eq : Nat.land (Nat.add Z (Nat.shiftLeft
      (Nat.add (2 ^ P - S) (Nat.sub (2 ^ m) C)) f)) (Nat.sub (Nat.shiftLeft (2 ^ m) f) 1) =
      candidate P m Z S f C := by
    change (Z + ((2 ^ P - S + (2 ^ m - C)) <<< f)) &&& (((2 ^ m) <<< f) - 1) = _
    have hpow_mf : (2 ^ m) <<< f = 2 ^ (m + f) := by rw [Nat.shiftLeft_eq, pow_add]
    rw [hpow_mf, Nat.and_two_pow_sub_one_eq_mod, ← hpow_mf, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    rfl
  rw [hcand_eq] at hent
  rcases (Bool.or_eq_true _ _).mp hent with bad | good
  · exact False.elim (hx.not_ge (Nat.le_of_ble_eq_true bad))
  · exact good

private theorem pureLoopL_at {pt : PureTable}
    {N B P L U T G r w_tag w two_w mask_w two_m mask_m s A S cnt l0 shStep off : ℕ}
    (hmw_eq : mask_w = Nat.sub (Nat.shiftLeft 1 w) 1)
    (hsh : shStep = 2 ^ l0 * (2 ^ P - A + S))
    (hok : pureLoopL pt pt.dat.present pt.pres2 pt.pres3 pt.bmask
      (Nat.sub (Nat.shiftLeft 1 16384) 1) (2 ^ N) N B P L U T G r w_tag w two_w mask_w
      (Nat.land (Nat.add (Nat.shiftRight (Nat.sub (2 ^ P) S) r) 1) mask_w)
      two_m mask_m s (Nat.sub (2 ^ P) S) (Nat.add A (Nat.sub (2 ^ P) 1)) cnt l0 shStep = true)
    (hoff : off < cnt) :
    let l := l0 + off
    let Z := base P A S l
    let M := Windows.width N G s l
    let bound := Nat.shiftLeft 1 M
    (Nat.ble U (M - s) || Dyadic.restore N B T (Nat.land Z (Nat.sub bound 1))) = true ∧
      piecesFast pt.dat.present pt.pres2 pt.bmask w_tag r w
        (Nat.land (Nat.add (Nat.shiftRight (2 ^ P - S) r) 1) (Nat.sub (Nat.shiftLeft 1 w) 1))
        (Nat.sub (Nat.shiftLeft 1 w) 1) (Nat.sub (Nat.shiftLeft 1 16384) 1) Z
        (max (l + 1) L) (min U (M - s) - max (l + 1) L)
        (slowHitSlot pt pt.pres3 pt.bmask (Nat.sub (Nat.shiftLeft 1 16384) 1)
          (2 ^ N) B P T w_tag two_w (Nat.sub (Nat.shiftLeft 1 w) 1) two_m mask_m bound Z (2 ^ P - S))
        = true := by
  induction cnt generalizing l0 shStep off with
  | zero => omega
  | succ cnt ih =>
    simp only [pureLoopL, valB_eq, Bool.and_eq_true] at hok
    cases off with
    | zero =>
      simp only [Nat.add_zero]
      have hZ : Nat.add (Nat.add A (Nat.sub (2 ^ P) 1)) shStep = base P A S l0 := by
        change (A + (2 ^ P - 1)) + shStep = _; rw [hsh]; rfl
      have hW : Nat.sub (2 ^ P) S = 2 ^ P - S := rfl
      have h1 := hok.1
      subst hmw_eq
      rw [widthPure_eq, maxPure_eq, minPure_eq, restorePure_eq] at h1
      have hM_sub : Nat.sub (Windows.width N G s l0) s = Windows.width N G s l0 - s := rfl
      have hL1 : Nat.add l0 1 = l0 + 1 := rfl
      have hfsub : Nat.sub (min U (Windows.width N G s l0 - s)) (max (l0 + 1) L) =
          min U (Windows.width N G s l0 - s) - max (l0 + 1) L := rfl
      rw [hZ, hW, hM_sub, hL1, hfsub] at h1
      exact h1
    | succ off' =>
      have hsh' : Nat.shiftLeft shStep 1 = 2 ^ (l0 + 1) * (2 ^ P - A + S) := by
        change shStep <<< 1 = _; rw [Nat.shiftLeft_eq, pow_one, hsh, pow_succ]; ring
      have hres := ih (off := off') hsh' hok.2 (by omega)
      simpa only [show l0 + 1 + off' = l0 + (off' + 1) by omega] using hres

private theorem coords_pure {x y n : Nat} (h : y < n) :
    (x * n + y) / n = x ∧ (x * n + y) % n = y := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem pureFinishMin {sMin N B P k L U T G w_dir w_tag chunkE chunkSz : ℕ} {pt : PureTable} {top : Data}
    (hinv : pt.dat.inv = top.inv)
    (hce : 0 < chunkE)
    (hcsz : 0 < chunkSz)
    (hk10 : k - T ≤ 1023) (hk3 : 3 ≤ k - T)
    (hw_le : w_dir + w_tag ≤ k - T)
    (hw2 : 2 ≤ w_dir + w_tag) (hw62 : w_dir + w_tag < 62)
    (hn : N + G ≤ (k - T - (w_dir + w_tag)) + L)
    (dir : PureDone (pureCodeChunk pt P (k - T) (k - T - (w_dir + w_tag)) w_dir w_tag chunkE) 0
      (codeChunkVol (k - T) chunkE))
    (body : PureDone (pureChunk pt N B P k L U T G w_dir w_tag sMin chunkSz) 0
      (chunkVolMin N T U sMin chunkSz)) :
    BandMin sMin N B P k L U T G (top.get P) := by
  intro a s l ha hs hsMin hkind hl hl' hsl
  have hsn : s < N := by omega
  let nch := chunksPerPair N U chunkSz
  let cIdx := (l - 1) / chunkSz
  let off := (l - 1) % chunkSz
  have hoff_csz : off < chunkSz := Nat.mod_lt (l - 1) hcsz
  have hl_decomp : cIdx * chunkSz + off = l - 1 := by
    unfold cIdx off
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div (l - 1) chunkSz
  have hcIdx_lt : cIdx < nch := by
    unfold nch chunksPerPair
    rw [minPure_eq]
    change cIdx < (min U N - 1 + (chunkSz - 1)) / chunkSz
    have hmul_le : (cIdx + 1) * chunkSz ≤ min U N - 1 + (chunkSz - 1) := by
      have h1 : cIdx * chunkSz ≤ l - 1 := by omega
      have h2 : l < min U N := by omega
      rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self cIdx) ((Nat.le_div_iff_mul_le hcsz).mpr hmul_le)
  have hreps : repsPure N T = Windows.representatives N T := rfl
  let stdPairs := repsPure N T * N
  have hq_ex : ∃ q, q < pairCountMin N T sMin ∧
      (if Nat.blt q stdPairs then Nat.mod q N else sMin) = s ∧
      (if Nat.blt q stdPairs then Nat.add 1 (Nat.mul (Nat.add T 1) (Nat.div q N))
        else Nat.sub q stdPairs) = a := by
    rcases hkind with ha_mod | hs_eq
    · let i := (a - 1) / (T + 1)
      have he : (T + 1) * i = a - 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha_mod)
      have hi : i < Windows.representatives N T := by
        unfold Windows.representatives
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos T)).mpr
        rw [Nat.succ_mul, Nat.mul_comm i, show T.succ * i = a - 1 from he]; omega
      let q := i * N + s
      have hq_std : q < stdPairs := by
        unfold stdPairs; rw [hreps]
        have := Nat.mul_le_mul_right N hi
        rw [Nat.succ_mul] at this; omega
      have hblt : Nat.blt q stdPairs = true := Nat.ble_eq.mpr hq_std
      obtain ⟨eq₁, eq₂⟩ := coords_pure (x := i) hsn
      refine ⟨q, ?_, ?_, ?_⟩
      · unfold pairCountMin; change q < stdPairs + sMin; omega
      · rw [hblt, if_pos rfl]; exact eq₂
      · rw [hblt, if_pos rfl]
        have hdiv : Nat.div q N = i := eq₁
        rw [hdiv]; change 1 + (T + 1) * i = a; omega
    · cases hs_eq
      let q := stdPairs + a
      have hq_lt : q < pairCountMin N T sMin := by
        unfold pairCountMin; change stdPairs + a < stdPairs + sMin; omega
      have hblt : Nat.blt q stdPairs = false :=
        Bool.eq_false_iff.mpr fun h => by
          have := Nat.le_of_ble_eq_true h; change (stdPairs + a) + 1 ≤ stdPairs at this; omega
      refine ⟨q, hq_lt, ?_, ?_⟩
      · rw [hblt, if_neg Bool.false_ne_true]
      · rw [hblt, if_neg Bool.false_ne_true]
        change (stdPairs + a) - stdPairs = a; omega
  obtain ⟨q, hq_lt, hq_s, hq_a⟩ := hq_ex
  have hidx : q * nch + cIdx < chunkVolMin N T U sMin chunkSz := by
    unfold chunkVolMin
    have := Nat.mul_le_mul_right nch hq_lt
    rw [Nat.succ_mul] at this
    change q * nch + cIdx < pairCountMin N T sMin * nch
    omega
  have ok := body (q * nch + cIdx) (Nat.zero_le _) hidx
  obtain ⟨ec₁, ec₂⟩ := coords_pure (x := q) hcIdx_lt
  simp only [pureChunk, valB_eq] at ok
  have hdiv_nch : Nat.div (q * nch + cIdx) (chunksPerPair N U chunkSz) = q := ec₁
  have hmod_nch : Nat.mod (q * nch + cIdx) (chunksPerPair N U chunkSz) = cIdx := ec₂
  rw [hdiv_nch, hmod_nch] at ok
  change (if q.blt stdPairs = true then q.mod N else sMin) = s at hq_s
  change (if q.blt stdPairs = true then Nat.add 1 ((T.add 1).mul (q.div N))
    else q.sub stdPairs) = a at hq_a
  have hstd_eq : (repsPure N T).mul N = stdPairs := rfl
  rw [hstd_eq, hq_s, hq_a] at ok
  have ha_nz : Nat.beq a 0 = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
  have hsMin_ble : Nat.ble sMin s = true := Nat.ble_eq.mpr hsMin
  have has_ble : Nat.ble (Nat.add a 1) s = true := Nat.ble_eq.mpr hs
  have hl_hi_eq : minPure U (Nat.sub N s) = min U (N - s) := by rw [minPure_eq]; rfl
  rw [hl_hi_eq] at ok
  have hble_lhi : Nat.ble (min U (N - s)) (Nat.add 1 (Nat.mul cIdx chunkSz)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      have := Nat.le_of_ble_eq_true h
      change min U (N - s) ≤ 1 + cIdx * chunkSz at this; omega
  rw [ha_nz, Bool.false_or, hsMin_ble, Bool.not_true, Bool.false_or,
    has_ble, Bool.not_true, Bool.false_or, hble_lhi, Bool.false_or] at ok
  have hA_eq : pt.dat.get P a = top.get P a := by unfold Data.get; rw [hinv]
  have hS_eq : pt.dat.get P s = top.get P s := by unfold Data.get; rw [hinv]
  have h2N_eq : Nat.shiftLeft 1 N = 2 ^ N := nat_shl_one N
  have h2P_eq : Nat.shiftLeft 1 P = 2 ^ P := nat_shl_one P
  rw [h2N_eq, h2P_eq, hA_eq, hS_eq, minPure_eq] at ok
  have hl0_eq : Nat.add 1 (Nat.mul cIdx chunkSz) = 1 + cIdx * chunkSz := rfl
  rw [hl0_eq] at ok
  have hstep0 : Nat.shiftLeft (Nat.add (Nat.sub (2 ^ P) (top.get P a)) (top.get P s))
      (1 + cIdx * chunkSz) =
      2 ^ (1 + cIdx * chunkSz) * (2 ^ P - top.get P a + top.get P s) := by
    change ((2 ^ P - top.get P a) + top.get P s) <<< (1 + cIdx * chunkSz) = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have hoff_cnt : off < min chunkSz (Nat.sub (min U (N - s)) (1 + cIdx * chunkSz)) := by
    change off < min chunkSz (min U (N - s) - (1 + cIdx * chunkSz)); omega
  have hcell := pureLoopL_at (P := P) (A := top.get P a) (S := top.get P s) (off := off)
    rfl hstep0 ok hoff_cnt
  rw [show (1 + cIdx * chunkSz) + off = l by omega] at hcell
  constructor
  · intro hh
    rcases (Bool.or_eq_true _ _).mp hcell.1 with bad | good
    · exact False.elim (hh.not_ge (Nat.le_of_ble_eq_true bad))
    · rwa [nat_land_mask] at good
  · intro f hlf hLf hUf hsf C hc z hz
    have hf_in : f - max (l + 1) L < min U (Windows.width N G s l - s) - max (l + 1) L := by omega
    have hp := piecesFast_at hw62 hcell.2 (j := f - max (l + 1) L) hf_in
    rw [show max (l + 1) L + (f - max (l + 1) L) = f by omega] at hp
    have hM_le : Windows.width N G s l ≤ N + G := by unfold Windows.width; omega
    exact hitPure hinv hce hk3 hk10 (by omega) hw2 dir (by omega) hp hc hz

/-! ## Bridge from `RiseCaps.RiseCap.Valid 2 N2 B2` + `BandMin` to `FourRise.Cap N B` -/

private theorem padicVal2_eq_ctz {x : ℕ} (hx : 0 < x) :
    padicValNat 2 x = Collatz.RiseCaps.ctz x := by
  have h1 := Collatz.RiseCaps.two_pow_ctz_dvd x
  have h2 := Collatz.RiseCaps.div_two_pow_ctz_odd hx
  have hmul : 2 ^ Collatz.RiseCaps.ctz x * (x / 2 ^ Collatz.RiseCaps.ctz x) = x :=
    Nat.mul_div_cancel' h1
  have hfact := Collatz.FourRise.factor hx
  -- By Collatz.RiseCaps.ctz_unique applied to FourRise.factor:
  exact ((Collatz.RiseCaps.ctz_unique hfact.2 hfact.1).1).symm

private theorem steps_eq_riseSum :
    ∀ (r : ℕ) {n : ℕ}, n % 2 = 1 → steps r n = Collatz.RiseCaps.riseSum r n
  | 0, _, _ => rfl
  | r + 1, n, hn => by
    simp only [steps, Collatz.RiseCaps.riseSum]
    have hrise : rise n = (Collatz.RiseCaps.riseStep n).1 := by
      unfold rise Collatz.RiseCaps.riseStep
      exact padicVal2_eq_ctz (Nat.succ_pos n)
    have hnext : next n = (Collatz.RiseCaps.riseStep n).2 := by
      unfold next Collatz.RiseCaps.riseStep
      dsimp only
      have hr' : rise n = Collatz.RiseCaps.ctz (n + 1) := padicVal2_eq_ctz (Nat.succ_pos n)
      rw [hr']
      set k := Collatz.RiseCaps.ctz (n + 1)
      set q := (n + 1) / 2 ^ k
      have hk_pos : 0 < k := (Collatz.RiseCaps.riseStep_spec hn).1
      have hq_odd : q % 2 = 1 := Collatz.RiseCaps.div_two_pow_ctz_odd (Nat.succ_pos n)
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq_odd
      have h3_ge : 3 ≤ 3 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk_pos
      have h3q : 3 ≤ 3 ^ k * q := by nlinarith
      rw [padicVal2_eq_ctz (show 0 < 3 ^ k * q - 1 by omega)]
    rw [hrise, hnext]
    exact congrArg ((Collatz.RiseCaps.riseStep n).1 + ·)
      (steps_eq_riseSum r (Collatz.RiseCaps.riseStep_spec hn).2.2.1)

theorem steps2_of_riseCap {N2 B2 : ℕ} (h : Collatz.RiseCaps.RiseCap.Valid 2 N2 B2) :
    ∀ z : ℕ, z % 2 = 1 → z < 2 ^ N2 → steps 2 z ≤ B2 := by
  intro z hz hlt
  rw [steps_eq_riseSum 2 hz]
  exact h z hz hlt

private theorem two_blocks_bound {N x y z a l c d : ℕ}
    (hx : x < 2 ^ N) (b₁ : Block x y a l) (b₂ : Block y z c d)
    (hac2 : a + c + 2 ≤ N) :
    z < 3 ^ (a + c) * 2 ^ (N - 2 - (a + c)) := by
  have ha := b₁.up
  have hl := b₁.down
  have hc := b₂.up
  have hd := b₂.down
  obtain ⟨m₁, hm₁⟩ := b₁.div
  have hx1_ne : x + 1 ≠ 2 ^ N := by
    intro heq
    have hlink := b₁.link
    rw [heq, show 2 ^ N = 2 ^ a * 2 ^ (N - a) by rw [← pow_add]; congr 1; omega] at hlink
    have hmul : 2 ^ a * (3 ^ a * 2 ^ (N - a)) = 2 ^ a * (1 + 2 ^ l * y) := by
      calc 2 ^ a * (3 ^ a * 2 ^ (N - a)) = 3 ^ a * (2 ^ a * 2 ^ (N - a)) := by ring
        _ = 2 ^ a * (1 + 2 ^ l * y) := hlink
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hmul
    have hev : (3 ^ a * 2 ^ (N - a)) % 2 = 0 := by
      rw [show N - a = (N - a - 1) + 1 by omega, pow_succ, ← mul_assoc]
      exact Nat.mul_mod_left _ 2
    have hodd : (1 + 2 ^ l * y) % 2 = 1 := by
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      have : 1 + 2 ^ (l' + 1) * y = 1 + 2 * (2 ^ l' * y) := by rw [pow_succ]; ring
      rw [this]; omega
    omega
  have hm₁_le : m₁ + 1 ≤ 2 ^ (N - a) := by
    have hlt : 2 ^ a * m₁ < 2 ^ a * 2 ^ (N - a) := by
      rw [← hm₁, ← pow_add, show a + (N - a) = N by omega]; omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have h1_eq : 1 + 2 ^ l * y = 3 ^ a * m₁ := by
    have hlink := b₁.link
    rw [hm₁] at hlink
    have hmul : 2 ^ a * (1 + 2 ^ l * y) = 2 ^ a * (3 ^ a * m₁) := by
      calc 2 ^ a * (1 + 2 ^ l * y) = 3 ^ a * (2 ^ a * m₁) := hlink.symm
        _ = 2 ^ a * (3 ^ a * m₁) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hmul
  have h2l : 2 * y ≤ 2 ^ l * y :=
    Nat.mul_le_mul_right y (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl)
  have h3a : 3 ≤ 3 ^ a := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) ha
  have hy1_lt : 2 * (y + 1) < 3 ^ a * 2 ^ (N - a) := by
    calc 2 * (y + 1) = 2 * y + 2 := by ring
      _ ≤ (1 + 2 ^ l * y) + 1 := by omega
      _ = 3 ^ a * m₁ + 1 := by rw [h1_eq]
      _ < 3 ^ a * (m₁ + 1) := by nlinarith
      _ ≤ 3 ^ a * 2 ^ (N - a) := Nat.mul_le_mul_left _ hm₁_le
  have hmul_c : 2 * (3 ^ c * (y + 1)) < 3 ^ (a + c) * 2 ^ (N - a) := by
    have h := Nat.mul_lt_mul_of_pos_left hy1_lt (Nat.pow_pos (by decide : 0 < 3) (n := c))
    calc 2 * (3 ^ c * (y + 1)) = 3 ^ c * (2 * (y + 1)) := by ring
      _ < 3 ^ c * (3 ^ a * 2 ^ (N - a)) := h
      _ = 3 ^ (a + c) * 2 ^ (N - a) := by rw [pow_add]; ring
  rw [b₂.link] at hmul_c
  have h2d : 2 * z < 1 + 2 ^ d * z := by
    have : 2 * z ≤ 2 ^ d * z :=
      Nat.mul_le_mul_right z (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd)
    omega
  have hz_mul : (2 ^ c * 4) * z < (2 ^ c * 4) * (3 ^ (a + c) * 2 ^ (N - 2 - (a + c))) := by
    have hpow_split : 2 ^ (N - a) = 2 ^ c * 4 * 2 ^ (N - 2 - (a + c)) := by
      have : 4 = 2 ^ 2 := rfl
      rw [this, ← pow_add, ← pow_add]; congr 1; omega
    calc (2 ^ c * 4) * z = 2 * (2 ^ c * (2 * z)) := by ring
      _ < 2 * (2 ^ c * (1 + 2 ^ d * z)) := by nlinarith [Nat.pow_pos (by decide : 0 < 2) (n := c)]
      _ < 3 ^ (a + c) * 2 ^ (N - a) := hmul_c
      _ = (2 ^ c * 4) * (3 ^ (a + c) * 2 ^ (N - 2 - (a + c))) := by rw [hpow_split]; ring
  exact Nat.lt_of_mul_lt_mul_left hz_mul

private theorem shortGrowth_p (t : ℕ) : 3 ^ t ≤ 2 ^ (t + (3 * t + 4) / 5) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < 5
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, t = j + 5 := ⟨t - 5, by omega⟩
    rw [pow_add, show j + 5 + (3 * (j + 5) + 4) / 5 = (j + (3 * j + 4) / 5) + 8 by omega, pow_add]
    exact Nat.mul_le_mul (ih j (by omega)) (by decide)

private theorem size_p {N G T x z t s l : ℕ} (h : Moved x z t) (hx : x < 2 ^ N)
    (ht : t ≤ T) (room : s + t + l < N) (growth : 3 ^ T ≤ 2 ^ (T + G)) :
    z < 2 ^ (Windows.width N G s l) := by
  have h₁ : 3 ^ t ≤ 2 ^ (t + G) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (T - t) from Nat.pow_pos (by decide))
    calc 3 ^ t * 2 ^ (T - t)
        ≤ 3 ^ t * 3 ^ (T - t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ T := by rw [← pow_add, Nat.add_sub_of_le ht]
      _ ≤ 2 ^ (t + G) * 2 ^ (T - t) := by rwa [← pow_add, show t + G + (T - t) = T + G by omega]
  have h₂ : 3 ^ t ≤ 2 ^ (t + (3 * (N - (s + l + 1)) + 4) / 5) :=
    le_trans (shortGrowth_p t) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : 3 ^ t ≤ 2 ^ (t + min G ((3 * (N - (s + l + 1)) + 4) / 5)) := by
    rcases min_choice G ((3 * (N - (s + l + 1)) + 4) / 5) with h' | h'
    · rw [h']; exact h₁
    · rw [h']; exact h₂
  change z + 1 ≤ 2 ^ (Windows.width N G s l)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ t from Nat.pow_pos (by decide))
  rw [← show 3 ^ t * (x + 1) = 2 ^ t * (z + 1) from h]
  have hh := Nat.mul_le_mul hm hx
  rwa [← pow_add, show t + min G ((3 * (N - (s + l + 1)) + 4) / 5) + N =
    t + Windows.width N G s l by unfold Windows.width; omega, pow_add] at hh

private theorem edge_p {P k M x y z a l c d : ℕ} {u : ℕ → ℕ}
    (tab : Inverses P k u) (hk : k ≤ P) (hm : M ≤ P)
    (hx : x < 2 ^ M) (b₁ : Block x y a l) (b₂ : Block y z c d)
    (hs : a + c < k) (h : M ≤ a + c + (l + d)) :
    x = base P (u a) (u (a + c)) l % 2 ^ M := by
  have hv : 2 ^ (l + d) * (u (a + c) * z) ≡ 0 [MOD 2 ^ M] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_trans (Nat.pow_dvd_pow 2 (show M ≤ (l + d) + (a + c) by omega))
    rw [pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left (tab.div hk hs) z)
  have ht := ((tab.second b₁ b₂ hs).of_dvd (Nat.pow_dvd_pow 2 hm)).trans (hv.add_left _)
  rw [Nat.add_zero] at ht
  exact (Nat.mod_eq_of_lt hx).symm.trans ht

private theorem recover_p {P k M C Z S f x : ℕ}
    (hc : C < 2 ^ k) (hx : x < 2 ^ M) (hm : M ≤ f + k)
    (hj : x + 2 ^ f * C ≡ Z + 2 ^ f * (2 ^ P - S) [MOD 2 ^ f * 2 ^ k]) :
    candidate P k Z S f C = x := by
  have hi := hj.symm.add_right (2 ^ f * (2 ^ k - C))
  rw [Nat.add_assoc x, ← Nat.mul_add (2 ^ f) C, Nat.add_sub_of_le hc.le] at hi
  rw [show Z + 2 ^ f * (2 ^ P - S) + 2 ^ f * (2 ^ k - C) =
      Z + (2 ^ P - S + (2 ^ k - C)) * 2 ^ f by ring] at hi
  have hxx : x < 2 ^ f * 2 ^ k := hx.trans_le (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hm)
  unfold Nat.ModEq at hi
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxx] at hi
  unfold candidate
  rwa [Nat.mul_comm (2 ^ k)]

private theorem reduceMin {sMin N B P k L U T G x y z v w a l c d p e q h : ℕ} {u : ℕ → ℕ}
    (tab : Inverses P k u) (hp : k + N ≤ P) (hn : N < k)
    (hx : x < 2 ^ N) (b₁ : Block x y a l) (b₂ : Block y z c d)
    (b₃ : Block z v p e) (b₄ : Block v w q h)
    (hsMin : sMin ≤ a + c)
    (hl : a + c + l < N) (many : k ≤ a + c + p + q + 1)
    (lim : Windows.Limits N k L T G) (lo : L ≤ l + d)
    (hi : l + d < U ∨ N + G < U)
    (rows : BandMin sMin N B P k L U T G u) : steps 4 x ≤ B := by
  let W := T + 1
  have hw : 0 < W := Nat.succ_pos _
  let t_std := (a - 1) % W
  let A_std := a - t_std
  have ha := b₁.up
  have hc := b₂.up
  have hd := b₂.down
  have hₗ := b₁.down
  have ht_std_lt_W : t_std < W := Nat.mod_lt _ hw
  have ht_std_lt_a : t_std < a := by have : t_std ≤ a - 1 := Nat.mod_le _ _; omega
  have hA_std_pos : 1 ≤ A_std := by unfold A_std; omega
  have hA_std_mod : (A_std - 1) % W = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have hv : t_std + W * ((a - 1) / W) = a - 1 := Nat.mod_add_div _ _
    exact ⟨(a - 1) / W, by omega⟩
  -- Choose (A, t): standard representative if sMin ≤ A_std + c, otherwise clamp A + c = sMin!
  have hAt_ex : ∃ A t, 1 ≤ A ∧ t < a ∧ t ≤ T ∧ A + t = a ∧ sMin ≤ A + c ∧
      ((A - 1) % (T + 1) = 0 ∨ A + c = sMin) := by
    by_cases hbig : sMin ≤ A_std + c
    · exact ⟨A_std, t_std, hA_std_pos, ht_std_lt_a, by unfold W at ht_std_lt_W; omega,
        Nat.sub_add_cancel ht_std_lt_a.le, hbig, Or.inl hA_std_mod⟩
    · refine ⟨sMin - c, a + c - sMin, by omega, by omega, ?_, by omega, by omega, Or.inr (by omega)⟩
      have : A_std + t_std = a := Nat.sub_add_cancel ht_std_lt_a.le
      unfold W at ht_std_lt_W
      omega
  obtain ⟨A, t, ha', ht', htT, he, hsA_min, hkind⟩ := hAt_ex
  obtain ⟨x', hm, b₁'⟩ := move b₁ ht'
  rw [show a - t = A by omega] at b₁'
  let M := Windows.width N G (A + c) l
  have hM : M ≤ N + G := by unfold M Windows.width; omega
  have hx' : x' < 2 ^ M := size_p hm hx htT (by omega) lim.growth
  have hsl : l < U := by omega
  have checks := rows A (A + c) l ha' (by omega) hsA_min hkind hₗ hsl (by omega)
  have hG := lim.cost
  have hT := lim.shift
  have hf := lim.precision
  apply restore_sound (T := T) hx hm htT
  by_cases hcut : M ≤ A + c + (l + d)
  · have hu : M - (A + c) < U := by omega
    have hh := checks.1 hu
    have eq := edge_p tab (by omega) (show M ≤ P by omega)
      hx' b₁' b₂ (by omega) hcut
    rw [eq]; exact hh
  have htK : k - T ≤ k := Nat.sub_le _ _
  have tab' : Inverses P (k - T) u :=
    ⟨fun i h => tab.small i (h.trans_le htK), fun i h => tab.inv i (h.trans_le htK)⟩
  obtain ⟨C, hC, hj⟩ := tab'.join (N := M) (by omega)
    b₁' b₂ b₃ b₄ (by omega) (by omega) (by omega)
  have hr := recover_p hC.bound hx' (by omega) hj
  have chk := checks.2 (l + d) (by omega) lo (by omega) (by omega) C hC
  rw [← hr] at hx' ⊢
  exact chk hx'

theorem soundMin {sMin N2 B2 N B P k : ℕ} {u : ℕ → ℕ}
    (tab : Inverses P k u) (hp : k + N ≤ P) (hn : N < k) (hb : k ≤ B + 2)
    (hsN : sMin + 2 ≤ N)
    (cap2 : Collatz.RiseCaps.RiseCap.Valid 2 N2 B2)
    (hsmall : ∀ s, 2 ≤ s → s < sMin → 3 ^ s * 2 ^ (N - 2 - s) ≤ 2 ^ N2 ∧ s + B2 ≤ B)
    (front : Front N B P u)
    (bands : ∀ f : ℕ, 2 ≤ f → ∃ L U T G, L ≤ f ∧ (f < U ∨ N + G < U) ∧
      Windows.Limits N k L T G ∧ BandMin sMin N B P k L U T G u) :
    Cap N B := by
  intro x ho hx
  obtain ⟨l, b₁, hy⟩ := block ho
  obtain ⟨d, b₂, hz⟩ := block hy
  obtain ⟨e, b₃, hv⟩ := block hz
  obtain ⟨h, b₄, _⟩ := block hv
  let a := rise x
  let c := rise (next x)
  have ha₁ : 1 ≤ a := b₁.up
  have hc₁ : 1 ≤ c := b₂.up
  by_cases hsm : a + c < sMin
  · have hz_bound := two_blocks_bound hx b₁ b₂ (by omega)
    obtain ⟨hpow_le, hB_le⟩ := hsmall (a + c) (by omega) hsm
    have hz_lt : next (next x) < 2 ^ N2 := lt_of_lt_of_le hz_bound hpow_le
    have hst2 := steps2_of_riseCap cap2 (next (next x)) hz hz_lt
    change a + (c + steps 2 (next (next x))) ≤ B
    omega
  have haN : a ≤ N := by
    have h' : 2 ^ a ≤ x + 1 := Nat.le_of_dvd (by omega) b₁.div
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (h'.trans hx)
  have ha : a < k := haN.trans_lt hn
  have hf := front a ha₁ haN
  by_cases h₁ : N ≤ a + l
  · rw [tab.endOne (by omega) hn.le hx b₁ ha h₁]
    exact replay_sound hf.1
  by_cases h₂ : N ≤ a + l + c
  · rw [tab.endLow (by omega) hn.le hx b₁ b₂ ha h₂]
    exact replay_sound (hf.2 l b₁.down (by omega))
  obtain ⟨L, U, T, G, lo, hi, lim, rows⟩ := bands (l + d) (by have := b₁.down; have := b₂.down; omega)
  by_cases ok : steps 4 x ≤ B
  · exact ok
  change ¬ a + (c + (rise (next (next x)) + (rise (next (next (next x))) + 0))) ≤ B at ok
  refine reduceMin tab hp hn hx b₁ b₂ b₃ b₄ (by omega) ?_ ?_ lim lo hi rows
  · change a + c + l < N; omega
  · change k ≤ a + c + rise (next (next x)) + rise (next (next (next x))) + 1; omega

end Collatz.FourRise.PureBridge
