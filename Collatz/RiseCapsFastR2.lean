import Collatz.RiseCaps

/-!
# Fast 28-Bit Flat-SWAR 2-Rise and 3-Rise Table Certificate Engines

Provides high-throughput kernel-certified (`decide +kernel`) range checkers
importing `Collatz.RiseCaps`:
1. `checkR2Fast28Range`: 28-bit flat Shift-And SWAR 2-rise range checker with modular
   binary exponentiation `powModAux`.
2. `checkTablesR3Fast28Range`: decoupled 28-bit SWAR 3-rise table range checker
   establishing `ValidTablesRange3`.
-/

namespace Collatz.RiseCapsFastR2

open Collatz Collatz.Cycles Collatz.RiseCaps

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

@[simp] private lemma bindN_eq (x : ℕ) (f : ℕ → ℕ) : bindN x f = f x := by
  unfold bindN; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

private lemma bindB_true_iff {x : ℕ} {f : ℕ → Bool} :
    bindB x f = true ↔ ∃ y, y = x ∧ f y = true :=
  ⟨fun h => ⟨x, rfl, by rwa [bindB_eq] at h⟩, fun ⟨_, hy, hf⟩ => by rw [bindB_eq, ← hy]; exact hf⟩

private lemma land_mask_eq_mod (x w : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1) = x % 2 ^ w := by
  change x &&& (1 <<< w - 1) = x % 2 ^ w
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 :=
  land_mask_eq_mod x 1

private lemma m64_eq : (18446744073709551615 : ℕ) = 2 ^ 64 - 1 := by decide
private lemma m32_eq : (4294967295 : ℕ) = 2 ^ 32 - 1 := by decide

private lemma land_m64_eq_mod (x : ℕ) : Nat.land x 18446744073709551615 = x % 2 ^ 64 := by
  have : (18446744073709551615 : ℕ) = Nat.sub (Nat.shiftLeft 1 64) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_m32_eq_mod (x : ℕ) : Nat.land x 4294967295 = x % 2 ^ 32 := by
  have : (4294967295 : ℕ) = Nat.sub (Nat.shiftLeft 1 32) 1 := by decide
  rw [this, land_mask_eq_mod]

/-- Binary modular exponentiation modulo `2^P` (`maskP = 2^P - 1`), returning `0` if fuel expires. -/
def powModAux (maskP : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, exp, acc => if Nat.beq exp 0 then acc else 0
  | fuel + 1, base, exp, acc =>
    if Nat.beq exp 0 then acc
    else
      bindN (if Nat.beq (Nat.land exp 1) 1 then Nat.land (Nat.mul acc base) maskP else acc) fun acc' =>
      bindN (Nat.land (Nat.mul base base) maskP) fun base' =>
      powModAux maskP fuel base' (Nat.shiftRight exp 1) acc'

private lemma powModAux_spec {P maskP : ℕ} (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1) :
    ∀ (fuel base exp acc : ℕ),
      powModAux maskP fuel base exp acc = 0 ∨
        powModAux maskP fuel base exp acc % 2 ^ P = (acc * base ^ exp) % 2 ^ P
  | 0, _, exp, acc => by
    dsimp only [powModAux]
    cases h0 : Nat.beq exp 0
    · rw [ite_cond_false]; exact Or.inl rfl
    · rw [ite_cond_true, Nat.eq_of_beq_eq_true h0, pow_zero, mul_one]; exact Or.inr rfl
  | fuel + 1, base, exp, acc => by
    dsimp only [powModAux]
    cases h0 : Nat.beq exp 0
    · rw [ite_cond_false, bindN_eq, bindN_eq]
      set acc' := if Nat.beq (Nat.land exp 1) 1 then Nat.land (Nat.mul acc base) maskP else acc
      set base' := Nat.land (Nat.mul base base) maskP
      rcases powModAux_spec hmaskP fuel base' (Nat.shiftRight exp 1) acc' with hz | hmod
      · exact Or.inl hz
      · refine Or.inr (hmod.trans ?_)
        have hbase' : base' = (base * base) % 2 ^ P := by
          dsimp only [base']; rw [hmaskP, land_mask_eq_mod, nat_mul_eq]
        have hshr : Nat.shiftRight exp 1 = exp / 2 := by
          rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
        have hacc' : acc' % 2 ^ P = (acc * base ^ (exp % 2)) % 2 ^ P := by
          dsimp only [acc']
          rw [land_one_eq_mod_two]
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

lemma powModAux_inv_cert {P maskP fuel e c : ℕ}
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hbeq : Nat.beq (Nat.land (Nat.mul (powModAux maskP fuel 3 e 1) c) maskP) 1 = true) :
    (3 ^ e * c) % 2 ^ P = 1 := by
  set pm := powModAux maskP fuel 3 e 1
  have h1 : Nat.land (Nat.mul pm c) maskP = 1 := Nat.eq_of_beq_eq_true hbeq
  rw [hmaskP, land_mask_eq_mod, nat_mul_eq] at h1
  rcases powModAux_spec hmaskP fuel 3 e 1 with hz | hmod
  · change pm = 0 at hz; rw [hz, zero_mul, Nat.zero_mod] at h1; cases h1
  · change pm % 2 ^ P = (1 * 3 ^ e) % 2 ^ P at hmod
    rw [Nat.mul_mod, hmod, one_mul, ← Nat.mul_mod] at h1
    exact h1

/-- 28-bit straight-line Shift-And detector on `[4..31]` (`false-positive rate = 2^-28`). -/
def shiftAnd28Flat (c nc p : ℕ) : ℕ :=
  let s := if Nat.beq (Nat.land (Nat.shiftRight p 27) 1) 1 then c else nc
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 26) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 25) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 24) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 23) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 22) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 21) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 20) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 19) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 18) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 17) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 16) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 15) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 14) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 13) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 12) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 11) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 10) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 9) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 8) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 7) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 6) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 5) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 4) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 3) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 2) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 1) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land p 1) 1 then c else nc)
  Nat.shiftRight s 4

private lemma testBit_choice {c nc P p q k : ℕ} (hqk : q + 4 + k < P)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hp : Nat.testBit c (q + 4 + k) = Nat.testBit p k) :
    Nat.testBit (if Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1 then c else nc)
      (q + 4 + k) = true := by
  have hnc_tb : Nat.testBit nc (q + 4 + k) = !Nat.testBit c (q + 4 + k) := by
    rw [hnc, nat_xor_eq, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hqk, Bool.xor_true]
  have hpk : Nat.testBit p k = Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1 := by
    rw [land_one_eq_mod_two, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ k) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  rw [hpk] at hp
  cases hb : Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1
  · rw [ite_cond_false, hnc_tb, hp, hb]; rfl
  · rw [ite_cond_true, hp, hb]

private lemma sa_step {s c nc P p q k : ℕ} (hqP : q + 32 ≤ P) (hk : k < 28)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hs : Nat.testBit s (q + 4 + (k + 1)) = true)
    (hp : Nat.testBit c (q + 4 + k) = Nat.testBit p k) :
    Nat.testBit (Nat.land (Nat.shiftRight s 1)
      (if Nat.beq (Nat.land (Nat.shiftRight p k) 1) 1 then c else nc)) (q + 4 + k) = true := by
  change Nat.testBit ((s >>> 1) &&& _) (q + 4 + k) = true
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show 1 + (q + 4 + k) = q + 4 + (k + 1) by omega,
    hs, testBit_choice (by omega) hnc hp]
  rfl

private lemma shiftAnd28Flat_spec {c nc P p q : ℕ} (hqP : q + 32 ≤ P)
    (hnc : nc = Nat.xor c (Nat.sub (Nat.shiftLeft 1 P) 1))
    (hm : ∀ k < 28, Nat.testBit c (q + 4 + k) = Nat.testBit p k) :
    Nat.testBit (shiftAnd28Flat c nc p) q = true := by
  unfold shiftAnd28Flat
  dsimp only
  rw [nat_shr_eq, Nat.testBit_shiftRight, Nat.add_comm 4 q,
    show Nat.land p 1 = Nat.land (Nat.shiftRight p 0) 1 from rfl,
    show q + 4 = q + 4 + 0 from (Nat.add_zero _).symm]
  refine sa_step hqP (by decide) hnc ?_ (hm 0 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 1 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 2 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 3 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 4 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 5 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 6 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 7 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 8 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 9 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 10 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 11 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 12 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 13 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 14 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 15 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 16 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 17 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 18 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 19 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 20 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 21 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 22 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 23 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 24 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 25 (by decide))
  refine sa_step hqP (by decide) hnc ?_ (hm 26 (by decide))
  exact testBit_choice (by omega) hnc (hm 27 (by decide))

private lemma borrow_le_one_32 {X Y W : ℕ} (hW : 32 ≤ W)
    (hbor : ((X % 2 ^ W + 2 ^ W - Y % 2 ^ W) % 2 ^ W) ≤ 1) :
    let h32 := X % 2 ^ 32
    let hm32 := (h32 + (2 ^ 32 - 1)) % 2 ^ 32
    Y % 2 ^ 32 = h32 ∨ Y % 2 ^ 32 = hm32 := by
  dsimp only
  set xw := X % 2 ^ W
  set yw := Y % 2 ^ W
  have hxw : xw < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hyw : yw < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hdvd : 2 ^ 32 ∣ 2 ^ W := Nat.pow_dvd_pow 2 hW
  have hx32 : xw % 2 ^ 32 = X % 2 ^ 32 := Nat.mod_mod_of_dvd X hdvd
  have hy32 : yw % 2 ^ 32 = Y % 2 ^ 32 := Nat.mod_mod_of_dvd Y hdvd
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
  · exact Or.inl (by rw [← hx32, ← hy32, heq])
  · refine Or.inr ?_
    have hmod32 : (yw + 1) % 2 ^ 32 = X % 2 ^ 32 := by
      rw [← hx32, ← h1, Nat.mod_mod_of_dvd _ hdvd]
    rw [← hmod32, Nat.mod_add_mod, show yw + 1 + (2 ^ 32 - 1) = yw + 2 ^ 32 * 1 by omega,
      Nat.add_mul_mod_self_left, hy32]

private lemma testBit_match_of_mod32 {C q val : ℕ} (hm : (C / 2 ^ q) % 2 ^ 32 = val) :
    ∀ k < 28, Nat.testBit C (q + 4 + k) = Nat.testBit (Nat.shiftRight val 4) k := by
  intro k hk
  rw [nat_shr_eq, Nat.testBit_shiftRight, ← hm, Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : 4 + k < 32), Bool.true_and, Nat.testBit_div_two_pow]
  congr 1; omega

/-! ## Part 2: Fast 28-Bit Flat-SWAR 2-Rise Range Engine (`checkR2Fast28Range`) -/

def checkHitFast28 (ctzFuel B t a A c h64 q : ℕ) : Bool :=
  if Nat.ble (Nat.add q 19) A then
    bindB (Nat.sub A q) fun l =>
    bindB (if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l) fun w =>
    bindB (Nat.sub (Nat.shiftLeft 1 w) 1) fun mw =>
    bindB (Nat.land (Nat.shiftRight c q) mw) fun g =>
    if Nat.ble (Nat.land (Nat.sub (Nat.add (Nat.land h64 mw) (Nat.shiftLeft 1 w)) g) mw) 1 then
      testCandR2 ctzFuel B a A c l
    else true
  else true

def fastR2Loop28 (ctzFuel N B t t1Pow mask128 maskP : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | cnt' + 1, a, c, maskLim =>
    bindB (Nat.sub N a) fun A =>
    bindB (if Nat.ble 18 A then Nat.add (Nat.shiftLeft maskLim 1) 1 else 0) fun maskLimNext =>
    (if Nat.ble a (Nat.add t 1) && Nat.blt a N && Nat.blt (Nat.pow 3 a) t1Pow then
       true
     else
       let m64 := 18446744073709551615
       bindB (Nat.land (Nat.shiftRight c A) m64) fun h64 =>
       (if Nat.beq A 0 || Nat.ble h64 1 then testCandR2 ctzFuel B a A c 0 else true) &&
       (if Nat.beq A 0 then true
        else
          bindB (if Nat.ble 18 A then 18 else A) fun lim18 =>
          bindB (Nat.land (Nat.shiftRight c (Nat.sub A lim18)) mask128) fun c_win =>
          bindB (Nat.land c m64) fun c_lo =>
          checkSmallL_R2 ctzFuel B t a A c lim18 c_win h64 lim18 &&
          checkMidL_R2 ctzFuel B t a A c c_lo h64 63) &&
       (if Nat.ble 19 A then
          bindB (Nat.xor c maskP) fun nc =>
          bindB (Nat.land h64 4294967295) fun h32 =>
          bindB (Nat.land (Nat.add h32 4294967295) 4294967295) fun hm32 =>
          bindB (Nat.shiftRight h32 4) fun p0 =>
          bindB (Nat.land (shiftAnd28Flat c nc p0) maskLim) fun z0 =>
          scanSwarHits ctzFuel 256 z0 (checkHitFast28 ctzFuel B t a A c h64) &&
          bindB (Nat.shiftRight hm32 4) fun p1 =>
          (if Nat.beq p1 p0 then true
           else
             bindB (Nat.land (shiftAnd28Flat c nc p1) maskLim) fun z1 =>
             scanSwarHits ctzFuel 256 z1 (checkHitFast28 ctzFuel B t a A c h64))
        else true)) &&
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub a 1) fun a_next =>
    fastR2Loop28 ctzFuel N B t t1Pow mask128 maskP cnt' a_next c_next maskLimNext

def checkR2Fast28Range (N B a_lo a_hi : ℕ) : Bool :=
  Nat.ble 1 N && Nat.ble (Nat.add N 12) B && Nat.ble a_lo a_hi && Nat.ble a_hi N &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.shiftLeft 1 (Nat.add t 1)) fun t1Pow =>
  bindB (Nat.sub (Nat.shiftLeft 1 128) 1) fun mask128 =>
  bindB (Nat.add N 64) fun P =>
  bindB (Nat.add (Nat.shiftRight (Nat.add B N) 8) 32) fun ctzFuel =>
  bindB (Nat.sub a_hi a_lo) fun cnt =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (invPow3Oracle a_hi P) fun c_init =>
  bindB (powModAux maskP 24 3 a_hi 1) fun pow3_hi =>
  bindB (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.sub N a_hi) 18)) 1) fun maskLimInit =>
    Nat.beq (Nat.land (Nat.mul pow3_hi c_init) maskP) 1 &&
    fastR2Loop28 ctzFuel N B t t1Pow mask128 maskP cnt a_hi c_init maskLimInit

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

lemma small_a_bound_r2' {N B a n : ℕ}
    (hNB : N ≤ B) (ha1 : 1 ≤ a) (haN : a < N)
    (h3a : 3 ^ a < 2 ^ (B + 2 - N))
    (hn_lt : n < 2 ^ N) (ha_eq : (riseStep n).1 = a) :
    riseSum 2 n ≤ B := by
  have hctz_a : ctz (n + 1) = a := ha_eq
  set m₁ := (n + 1) / 2 ^ a
  have hm_odd : m₁ % 2 = 1 := by dsimp only [m₁]; rw [← hctz_a]; exact div_two_pow_ctz_odd (by omega)
  have hm_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_odd
  have hn_eq : n + 1 = 2 ^ a * m₁ := by
    dsimp only [m₁]; rw [← hctz_a]; exact (Nat.mul_div_cancel' (two_pow_ctz_dvd (n + 1))).symm
  have hm_lt : m₁ < 2 ^ (N - a) := by
    have hN_split : 2 ^ N = 2 ^ a * 2 ^ (N - a) := by rw [← pow_add]; congr 1; omega
    by_contra hm_ge
    have hge_N : 2 ^ N ≤ n + 1 := by
      rw [hn_eq, hN_split]; exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt hm_ge)
    have heq_N : n + 1 = 2 ^ N := by omega
    have hctz_N : ctz (2 ^ N) = N := (ctz_unique (q := 1) (by decide) (by simp)).1
    rw [heq_N, hctz_N] at hctz_a; omega
  have h3m_odd : (3 ^ a * m₁) % 2 = 1 := by rw [Nat.mul_mod, three_pow_odd a, hm_odd]
  have h3a_ge : 3 ≤ 3 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) ha1
  have h3m_ge : 3 ≤ 3 ^ a * m₁ := by nlinarith
  set peak := 3 ^ a * m₁ - 1
  set l := ctz peak
  have hl1 : 1 ≤ l := le_ctz_of_two_pow_dvd (by omega) ⟨peak / 2, by omega⟩
  have hn1_eq : 2 ^ l * (riseStep n).2 = peak := by
    have : (riseStep n).2 = peak / 2 ^ l := by dsimp only [riseStep, peak, l, m₁]; rw [hctz_a]
    rw [this]; exact Nat.mul_div_cancel' (two_pow_ctz_dvd peak)
  have h2_le_l : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl1
  have h2n1 : 2 * (riseStep n).2 ≤ peak := by rw [← hn1_eq]; exact Nat.mul_le_mul_right _ h2_le_l
  have h2n1p1 : 2 * ((riseStep n).2 + 1) ≤ 3 ^ a * 2 ^ (N - a) := by
    have hm_le : m₁ + 1 ≤ 2 ^ (N - a) := by omega
    have hmul : 3 ^ a * m₁ + 3 ^ a ≤ 3 ^ a * 2 ^ (N - a) := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left (3 ^ a) hm_le
    omega
  set b := (riseStep (riseStep n).2).1
  have h2b_le : 2 ^ b ≤ (riseStep n).2 + 1 :=
    Nat.le_of_dvd (by omega) (two_pow_ctz_dvd ((riseStep n).2 + 1))
  have hpow_le : 2 ^ (a + b + 1) ≤ 3 ^ a * 2 ^ N := by
    have h1 : 2 ^ (b + 1) ≤ 3 ^ a * 2 ^ (N - a) := by
      rw [pow_succ, mul_comm (2 ^ b) 2]; exact le_trans (Nat.mul_le_mul_left 2 h2b_le) h2n1p1
    have h2 := Nat.mul_le_mul_left (2 ^ a) h1
    rw [← pow_add 2 a (b + 1), show 2 ^ a * (3 ^ a * 2 ^ (N - a)) = 3 ^ a * (2 ^ a * 2 ^ (N - a)) by ring,
      show 2 ^ a * 2 ^ (N - a) = 2 ^ N by rw [← pow_add]; congr 1; omega] at h2
    exact h2
  have hpow_lt : 2 ^ (a + b + 1) < 2 ^ (B + 2) := by
    have hlt : 3 ^ a * 2 ^ N < 2 ^ (B + 2 - N) * 2 ^ N :=
      (Nat.mul_lt_mul_right (by positivity)).mpr h3a
    rw [show 2 ^ (B + 2 - N) * 2 ^ N = 2 ^ (B + 2) by rw [← pow_add]; congr 1; omega] at hlt
    exact lt_of_le_of_lt hpow_le hlt
  have hab_lt : a + b + 1 < B + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  dsimp only [riseSum]; rw [ha_eq]; change a + (b + 0) ≤ B; omega

private lemma checkR2_extract_cong' {N B t P a A c n : ℕ}
    (hNB : N ≤ B) (ht : t = B + 1 - N) (hP : P = N + 64)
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

private lemma fastR2_dispatch {ctzFuel B t P maskP a A c lim18 c_win c_lo h64 maskLim m₁ l n : ℕ}
    (ht13 : 13 ≤ t) (hP : P = N + 64) (hAP : A + 64 ≤ P)
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hmaskLim : maskLim = 2 ^ (A - 18) - 1)
    (hA0 : A ≠ 0) (hlim18 : lim18 = min 18 A)
    (hc_win : c_win = (c / 2 ^ (A - lim18)) % 2 ^ 128)
    (hc_lo : c_lo = Nat.land c 18446744073709551615)
    (hh_eq : h64 = (c / 2 ^ A) % 2 ^ 64)
    (hl1 : 1 ≤ l) (hm_lt : m₁ < 2 ^ A) (hn_eq : n + 1 = 2 ^ a * m₁)
    (hcong : (m₁ + 2 ^ l * c) % 2 ^ (A + min 64 (t + l)) = c % 2 ^ (A + min 64 (t + l)))
    (hbranch0 : (if Nat.beq A 0 || Nat.ble h64 1 then testCandR2 ctzFuel B a A c 0 else true) = true)
    (hsmall : checkSmallL_R2 ctzFuel B t a A c lim18 c_win h64 lim18 = true)
    (hmid : checkMidL_R2 ctzFuel B t a A c c_lo h64 63 = true)
    (hswar : (if Nat.ble 19 A then
                bindB (Nat.xor c maskP) fun nc =>
                bindB (Nat.land h64 4294967295) fun h32 =>
                bindB (Nat.land (Nat.add h32 4294967295) 4294967295) fun hm32 =>
                bindB (Nat.shiftRight h32 4) fun p0 =>
                bindB (Nat.land (shiftAnd28Flat c nc p0) maskLim) fun z0 =>
                scanSwarHits ctzFuel 256 z0 (checkHitFast28 ctzFuel B t a A c h64) &&
                bindB (Nat.shiftRight hm32 4) fun p1 =>
                (if Nat.beq p1 p0 then true
                 else
                   bindB (Nat.land (shiftAnd28Flat c nc p1) maskLim) fun z1 =>
                   scanSwarHits ctzFuel 256 z1 (checkHitFast28 ctzFuel B t a A c h64))
              else true) = true) :
    riseSum 2 n ≤ B := by
  have _ := hP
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
    have htest := checkSmallL_R2_mem' (by rw [hlim18]; omega) (by rw [hlim18]; omega)
      hc_win lim18 l hl1 (by rwa [hlim18]) (le_refl _) hsmall hbor'
    exact testCandR2_sound' hn_eq (by simp [hA0, show l ≠ 0 by omega, hm1_val]) htest
  · by_cases hl_leA : l ≤ A
    · have hl19 : 19 ≤ l := by omega
      have hA19 : 19 ≤ A := by omega
      have hW32 : 32 ≤ W := by dsimp only [W]; omega
      rw [Nat.ble_eq_true_of_le hA19, ite_cond_true] at hswar
      simp only [bindB_eq, Bool.and_eq_true] at hswar
      rcases hswar with ⟨hscan0, hscan1⟩
      set q := A - l
      have hq_lt : q < A - 18 := by omega
      have hqP : q + 32 ≤ P := by omega
      have hdiv_eq : (2 ^ l * c) / 2 ^ A = c / 2 ^ q := by
        rw [show 2 ^ A = 2 ^ l * 2 ^ q by rw [← pow_add]; congr 1; omega,
          Nat.mul_div_mul_left _ _ (by positivity)]
      have hh_modW : h64 % 2 ^ W = (c / 2 ^ A) % 2 ^ W := by
        rw [hh_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW_le64)]
      have hbor_q : ((h64 % 2 ^ W + 2 ^ W - (c / 2 ^ q) % 2 ^ W) % 2 ^ W) ≤ 1 := by
        rw [hh_modW, ← hdiv_eq]; exact hborW
      have hcases32 := borrow_le_one_32 hW32 hbor_q
      dsimp only at hcases32
      set h32 := Nat.land h64 4294967295
      set hm32 := Nat.land (Nat.add h32 4294967295) 4294967295
      have hh32_eq : h32 = h64 % 2 ^ 32 := land_m32_eq_mod h64
      have hhm32_eq : hm32 = (h32 + (2 ^ 32 - 1)) % 2 ^ 32 := by
        dsimp only [hm32]; rw [land_m32_eq_mod, nat_add_eq, m32_eq]
      rw [← hh32_eq, ← hhm32_eq] at hcases32
      have htb_lim : Nat.testBit maskLim q = true := by
        rw [hmaskLim, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hq_lt
      set p0 := Nat.shiftRight h32 4
      set p1 := Nat.shiftRight hm32 4
      have hhit : checkHitFast28 ctzFuel B t a A c h64 q = true := by
        rcases hcases32 with hm0 | hm1
        · have htb : Nat.testBit (Nat.land (shiftAnd28Flat c (Nat.xor c maskP) p0) maskLim) q = true := by
            rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
            exact shiftAnd28Flat_spec hqP (by rw [hmaskP]) (testBit_match_of_mod32 hm0)
          exact scanSwarHits_sound ctzFuel 256 _ _ q hscan0 htb
        · by_cases hp_eq : Nat.beq p1 p0 = true
          · have hp10 : p1 = p0 := Nat.eq_of_beq_eq_true hp_eq
            have htb : Nat.testBit (Nat.land (shiftAnd28Flat c (Nat.xor c maskP) p0) maskLim) q = true := by
              rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
              refine shiftAnd28Flat_spec hqP (by rw [hmaskP]) fun k hk => ?_
              rw [← hp10]; exact testBit_match_of_mod32 hm1 k hk
            exact scanSwarHits_sound ctzFuel 256 _ _ q hscan0 htb
          · rw [Bool.eq_false_iff.mpr hp_eq, ite_cond_false] at hscan1
            have htb : Nat.testBit (Nat.land (shiftAnd28Flat c (Nat.xor c maskP) p1) maskLim) q = true := by
              rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
              exact shiftAnd28Flat_spec hqP (by rw [hmaskP]) (testBit_match_of_mod32 hm1)
            exact scanSwarHits_sound ctzFuel 256 _ _ q hscan1 htb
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
        have htest := checkMidL_R2_mem' 63 j hj1 hj63 hmid hbor_mid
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

private lemma fastR2Loop28_sound {ctzFuel N B t t1Pow mask128 P maskP : ℕ}
    (hNB : N ≤ B) (ht13 : 13 ≤ t) (ht : t = B + 1 - N) (ht1Pow : t1Pow = 2 ^ (t + 1))
    (hmask128 : mask128 = Nat.sub (Nat.shiftLeft 1 128) 1)
    (hP : P = N + 64) (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1) :
    ∀ (cnt a_cur c maskLim a : ℕ),
    cnt ≤ a_cur → a_cur ≤ N → a_cur < a + cnt → a ≤ a_cur →
    (3 ^ a_cur * c) % 2 ^ P = 1 →
    maskLim = 2 ^ (N - a_cur - 18) - 1 →
    fastR2Loop28 ctzFuel N B t t1Pow mask128 maskP cnt a_cur c maskLim = true →
    ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → (riseStep n).1 = a → riseSum 2 n ≤ B := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ _ hgt hle _ _ _ _ _ _ _; omega
  | succ cnt' ih =>
    intro a_cur c maskLim a hcnt_le ha_curN hgt hle hinv hmlim hloop n hn_odd hn_lt ha_eq
    dsimp only [fastR2Loop28] at hloop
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
        hinv' hmlim' hrec n hn_odd hn_lt ha_eq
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
          by_contra hgt_B
          obtain ⟨m₁, l, hl1, _, hm_lt, hn_eq, hcong⟩ :=
            checkR2_extract_cong' hNB ht hP ha1 (by omega) hA_sub hinv hn_lt ha_eq (Nat.lt_of_not_ge hgt_B)
          have hh_eq : h64 = (c / 2 ^ A) % 2 ^ 64 := by
            rw [hh_def, land_m64_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
          exact hgt_B (fastR2_dispatch ht13 hP (by omega) hmaskP (by rwa [← hA_sub] at hmlim)
            hA0 hlim18_eq hc_win_eq hc_lo_def hh_eq hl1 hm_lt hn_eq hcong hbranch0 hsmall hmid hbranch_swar)
      · obtain ⟨hab, h3a_blt⟩ := Bool.and_eq_true_iff.mp hskip
        obtain ⟨_, ha_blt⟩ := Bool.and_eq_true_iff.mp hab
        have h3a_lt : 3 ^ a < 2 ^ (B + 2 - N) := by
          have h1 : Nat.pow 3 a < t1Pow := Nat.le_of_ble_eq_true h3a_blt
          rw [nat_pow_eq, ht1Pow, show t + 1 = B + 2 - N by omega] at h1; exact h1
        exact small_a_bound_r2' hNB ha1 (Nat.le_of_ble_eq_true ha_blt) h3a_lt hn_lt ha_eq

theorem checkR2Fast28Range_sound {N B a_lo a_hi : ℕ} (h : checkR2Fast28Range N B a_lo a_hi = true) :
    ValidRange2 N B a_lo a_hi := by
  dsimp only [checkR2Fast28Range] at h
  obtain ⟨hb0, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb1, hhiN⟩ := Bool.and_eq_true_iff.mp hb0
  obtain ⟨hb2, hlohi⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨_, hN12⟩ := Bool.and_eq_true_iff.mp hb2
  have hN12' : N + 12 ≤ B := by have := Nat.le_of_ble_eq_true hN12; rwa [nat_add_eq] at this
  have hlohi' : a_lo ≤ a_hi := Nat.le_of_ble_eq_true hlohi
  have hhiN' : a_hi ≤ N := Nat.le_of_ble_eq_true hhiN
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨t1Pow, ht1Pow_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨mask128, hmask128_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨P, hP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨ctzFuel, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨cnt, hcnt_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskP, hmaskP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨c_init, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨pow3_hi, hpow3_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskLimInit, hmlim_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hinv_beq, hloop⟩ := Bool.and_eq_true_iff.mp h
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have ht1Pow_eq : t1Pow = 2 ^ (t + 1) := by
    rw [ht1Pow_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq]
  have hP_eq : P = N + 64 := by rw [hP_def, nat_add_eq]
  have hcnt_eq : cnt = a_hi - a_lo := by rw [hcnt_def, nat_sub_eq]
  have hmlim_eq : maskLimInit = 2 ^ (N - a_hi - 18) - 1 := by
    rw [hmlim_def, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_sub_eq, nat_sub_eq]
  rw [hpow3_def] at hinv_beq
  have hinv := powModAux_inv_cert hmaskP_def hinv_beq
  intro n hn_odd hn_lt ha_gt ha_le
  exact fastR2Loop28_sound (by omega) (by omega) ht_eq ht1Pow_eq hmask128_def hP_eq hmaskP_def
    cnt a_hi c_init maskLimInit (riseStep n).1 (by omega) hhiN' (by omega) ha_le hinv hmlim_eq hloop
    n hn_odd hn_lt rfl

/-! ## Part 3: Decoupled Fast 28-Bit SWAR 3-Rise Table Checker (`checkTablesR3Fast28Range`) -/

def ValidTablesRange3 (N B k_lo k_hi : ℕ) : Prop :=
  let P := 2 * N + 128
  let t := B + 1 - N
  ∀ j, k_lo < j → j ≤ k_hi → j ≤ N →
    let uj := (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P
    1 ≤ uj ∧ riseSum 3 ((uj - 1) % 2 ^ N) ≤ B ∧
    (j < N → ¬ (j ≤ t + 1 ∧ 3 ^ j < 2 ^ (t + 1)) →
      ∀ l, 1 ≤ l → l ≤ N - 1 - j →
        let wz := min 64 (t + l)
        (((uj - 1) / 2 ^ N) % 2 ^ wz + 2 ^ wz - ((2 ^ l * uj) / 2 ^ N) % 2 ^ wz) % 2 ^ wz ≤ 1 →
        riseSum 3 (((uj - 1) % 2 ^ N + 2 ^ N - (2 ^ l * uj) % 2 ^ N) % 2 ^ N) ≤ B)

theorem validTablesRange3_join {N B k_lo mid k_hi : ℕ}
    (h1 : ValidTablesRange3 N B k_lo mid) (h2 : ValidTablesRange3 N B mid k_hi) :
    ValidTablesRange3 N B k_lo k_hi := by
  intro j hlo hhi hjN
  by_cases hm : j ≤ mid
  · exact h1 j hlo hm hjN
  · exact h2 j (by omega) hhi hjN

def checkHitLargeS28_R3 (ctzFuel N B t twoN maskN vk vaN uk k q_rel : ℕ) : Bool :=
  bindB (Nat.add (Nat.add k 1) q_rel) fun q =>
  if Nat.ble (Nat.add q 19) N then
    bindB (Nat.sub N q) fun l =>
    bindB (if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l) fun wz =>
    bindB (Nat.shiftLeft 1 wz) fun two_wz =>
    bindB (Nat.sub two_wz 1) fun mwz =>
    bindB (Nat.land (Nat.shiftRight vk N) mwz) fun va_wz =>
    bindB (Nat.land (Nat.shiftRight uk q) mwz) fun ua_wz =>
    if Nat.ble (Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz) 1 then
      fastReplay ctzFuel 3 B
        (Nat.land (Nat.sub (Nat.add vaN twoN) (Nat.land (Nat.shiftLeft uk l) maskN)) maskN)
    else true
  else true

def checkLargeS_Small18 (ctzFuel N B t twoN maskN vk vaN uk max_l : ℕ) : ℕ → Bool
  | 0 => true
  | l2 + 1 =>
    bindB (Nat.add l2 1) fun l =>
    (if Nat.ble l max_l then
       bindB (if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l) fun wz =>
       bindB (Nat.shiftLeft 1 wz) fun two_wz =>
       bindB (Nat.sub two_wz 1) fun mwz =>
       bindB (Nat.land (Nat.shiftRight vk N) mwz) fun va_wz =>
       bindB (Nat.shiftLeft uk l) fun ukl =>
       bindB (Nat.land (Nat.shiftRight ukl N) mwz) fun ua_wz =>
       if Nat.ble (Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz) 1 then
         fastReplay ctzFuel 3 B (Nat.land (Nat.sub (Nat.add vaN twoN) (Nat.land ukl maskN)) maskN)
       else true
     else true) &&
    checkLargeS_Small18 ctzFuel N B t twoN maskN vk vaN uk max_l l2

def checkTablesR3Fast28RangeLoop (ctzFuel N B t t1Pow twoN maskP maskN : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | cnt + 1, k, c =>
    bindB (Nat.land (Nat.shiftLeft c k) maskP) fun uk =>
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub k 1) fun k_next =>
    (if Nat.ble 1 k && Nat.ble k N then
       Nat.ble 1 uk &&
       bindB (Nat.sub uk 1) fun vk =>
       bindB (Nat.land vk maskN) fun vaN =>
       fastReplay ctzFuel 3 B vaN &&
       (if Nat.blt k N && !(Nat.ble k (Nat.add t 1) && Nat.blt (Nat.pow 3 k) t1Pow) then
          bindB (Nat.sub (Nat.sub N 1) k) fun max_l =>
          checkLargeS_Small18 ctzFuel N B t twoN maskN vk vaN uk max_l 18 &&
          (if Nat.ble 19 max_l then
             bindB (Nat.shiftRight uk (Nat.add k 1)) fun uk_sh =>
             bindB (Nat.sub (Nat.shiftLeft 1 (Nat.sub max_l 18)) 1) fun mLim =>
             bindB (Nat.sub (Nat.shiftLeft 1 (Nat.add max_l 32)) 1) fun mWin =>
             bindB (Nat.land uk_sh mWin) fun uk_win =>
             bindB (Nat.xor uk_win mWin) fun nuk_sh =>
             bindB (Nat.land (Nat.shiftRight vk N) 4294967295) fun h32 =>
             bindB (Nat.land (Nat.add h32 4294967295) 4294967295) fun hm32 =>
             bindB (Nat.shiftRight h32 4) fun p0 =>
             bindB (Nat.land (shiftAnd28Flat uk_win nuk_sh p0) mLim) fun z0 =>
             scanSwarHits ctzFuel 256 z0 (checkHitLargeS28_R3 ctzFuel N B t twoN maskN vk vaN uk k) &&
             bindB (Nat.shiftRight hm32 4) fun p1 =>
             (if Nat.beq p1 p0 then true
              else
                bindB (Nat.land (shiftAnd28Flat uk_win nuk_sh p1) mLim) fun z1 =>
                scanSwarHits ctzFuel 256 z1 (checkHitLargeS28_R3 ctzFuel N B t twoN maskN vk vaN uk k))
           else true)
        else true)
     else true) &&
    checkTablesR3Fast28RangeLoop ctzFuel N B t t1Pow twoN maskP maskN cnt k_next c_next

def checkTablesR3Fast28Range (N B k_lo k_hi : ℕ) : Bool :=
  Nat.ble 8 N && Nat.ble (Nat.add N 12) B && Nat.ble k_lo k_hi && Nat.ble k_hi B &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.shiftLeft 1 (Nat.add t 1)) fun t1Pow =>
  bindB (Nat.add (Nat.mul 2 N) 128) fun P =>
  bindB (Nat.add B 64) fun ctzFuel =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (Nat.shiftLeft 1 N) fun twoN =>
  bindB (Nat.sub twoN 1) fun maskN =>
  bindB (invPow3Oracle k_hi P) fun ck =>
  bindB (powModAux maskP 24 3 k_hi 1) fun pow3k =>
    Nat.beq (Nat.land (Nat.mul pow3k ck) maskP) 1 &&
    checkTablesR3Fast28RangeLoop ctzFuel N B t t1Pow twoN maskP maskN (Nat.sub k_hi k_lo) k_hi ck

private lemma checkLargeS_Small18_mem {ctzFuel N B t twoN maskN vk vaN uk max_l : ℕ}
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hvaN : vaN = vk % 2 ^ N) :
    ∀ (lim l : ℕ), 1 ≤ l → l ≤ lim → l ≤ max_l →
      checkLargeS_Small18 ctzFuel N B t twoN maskN vk vaN uk max_l lim = true →
      let wz := min 64 (t + l)
      ((vk / 2 ^ N) % 2 ^ wz + 2 ^ wz - ((2 ^ l * uk) / 2 ^ N) % 2 ^ wz) % 2 ^ wz ≤ 1 →
      riseSum 3 ((vk % 2 ^ N + 2 ^ N - (2 ^ l * uk) % 2 ^ N) % 2 ^ N) ≤ B
  | 0, _, hl1, hle, _, _, _ => by omega
  | lim + 1, l, hl1, hle, hl_max, hchk, hbor => by
    unfold checkLargeS_Small18 at hchk
    simp only [bindB_eq, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    rcases (by omega : l ≤ lim ∨ l = lim + 1) with hle' | rfl
    · exact checkLargeS_Small18_mem htwoN hmaskN hvaN lim l hl1 hle' hl_max hrec hbor
    · have hl_eq : Nat.add lim 1 = lim + 1 := nat_add_eq lim 1
      rw [hl_eq, Nat.ble_eq_true_of_le hl_max, ite_cond_true] at hok
      set wz_code := if Nat.ble 64 (Nat.add t (lim + 1)) then 64 else Nat.add t (lim + 1)
      have hwz_eq : wz_code = min 64 (t + (lim + 1)) := by
        dsimp only [wz_code]; rw [nat_add_eq]
        cases hble : Nat.ble 64 (t + (lim + 1))
        · rw [ite_cond_false]
          have : ¬ 64 ≤ t + (lim + 1) := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
          omega
        · rw [ite_cond_true]; have := Nat.le_of_ble_eq_true hble; omega
      have hcond : Nat.ble (Nat.land (Nat.sub (Nat.add
          (Nat.land (Nat.shiftRight vk N) (Nat.sub (Nat.shiftLeft 1 wz_code) 1))
          (Nat.shiftLeft 1 wz_code))
          (Nat.land (Nat.shiftRight (Nat.shiftLeft uk (lim + 1)) N)
            (Nat.sub (Nat.shiftLeft 1 wz_code) 1)))
          (Nat.sub (Nat.shiftLeft 1 wz_code) 1)) 1 = true := by
        rw [land_mask_eq_mod, land_mask_eq_mod, land_mask_eq_mod]
        simp only [nat_sub_eq, nat_add_eq, nat_shl_eq, nat_shr_eq, Nat.shiftLeft_eq,
          Nat.shiftRight_eq_div_pow, one_mul, mul_comm uk, hwz_eq]
        exact Nat.ble_eq_true_of_le hbor
      rw [hcond, ite_cond_true] at hok
      have hcand : Nat.land (Nat.sub (Nat.add vaN twoN)
          (Nat.land (Nat.shiftLeft uk (lim + 1)) maskN)) maskN =
          (vk % 2 ^ N + 2 ^ N - (2 ^ (lim + 1) * uk) % 2 ^ N) % 2 ^ N := by
        rw [hmaskN, land_mask_eq_mod, land_mask_eq_mod, hvaN, htwoN, nat_sub_eq, nat_add_eq,
          nat_shl_eq, Nat.shiftLeft_eq, mul_comm uk]
      rw [hcand] at hok
      exact fastReplay_sound ctzFuel 3 B _ hok

private lemma checkTablesR3Fast28RangeLoop_sound
    {ctzFuel N B P t t1Pow twoN maskP maskN : ℕ}
    (ht13 : 13 ≤ t) (ht : t = B + 1 - N) (ht1Pow : t1Pow = 2 ^ (t + 1))
    (h1P : 1 ≤ P) (htwoN : twoN = 2 ^ N)
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1) :
    ∀ (cnt k_cur c j : ℕ),
      cnt ≤ k_cur → k_cur < j + cnt → j ≤ k_cur → j ≤ N →
      (3 ^ k_cur * c) % 2 ^ P = 1 →
      checkTablesR3Fast28RangeLoop ctzFuel N B t t1Pow twoN maskP maskN cnt k_cur c = true →
      let uj := (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P
      1 ≤ uj ∧ riseSum 3 ((uj - 1) % 2 ^ N) ≤ B ∧
      (j < N → ¬ (j ≤ t + 1 ∧ 3 ^ j < 2 ^ (t + 1)) →
        ∀ l, 1 ≤ l → l ≤ N - 1 - j →
          let wz := min 64 (t + l)
          (((uj - 1) / 2 ^ N) % 2 ^ wz + 2 ^ wz - ((2 ^ l * uj) / 2 ^ N) % 2 ^ wz) % 2 ^ wz ≤ 1 →
          riseSum 3 (((uj - 1) % 2 ^ N + 2 ^ N - (2 ^ l * uj) % 2 ^ N) % 2 ^ N) ≤ B) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ hgt hle _ _ _; omega
  | succ cnt' ih =>
    intro k_cur c j hcnt_le hgt hle hjN hinv hloop
    dsimp only [checkTablesR3Fast28RangeLoop] at hloop
    obtain ⟨uk, huk_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨c_next, hc_next_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨k_next, hk_next_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨hbody, hrec⟩ := Bool.and_eq_true_iff.mp hloop
    rcases (by omega : j ≤ k_cur - 1 ∨ j = k_cur) with hle' | rfl
    · have hk_next_eq : k_next = k_cur - 1 := by rw [hk_next_def, nat_sub_eq]
      have hinv' : (3 ^ k_next * c_next) % 2 ^ P = 1 := by
        have hland : c_next = (3 * c) % 2 ^ P := by
          rw [hc_next_def, hmaskP, land_mask_eq_mod, nat_mul_eq]
        rw [hland, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show 3 ^ k_next * (3 * c) = 3 ^ k_cur * c by
            (conv_rhs => rw [show k_cur = k_next + 1 by omega, pow_succ]); ring, hinv]
      exact ih k_next c_next j (by omega) (by omega) (by omega) hjN hinv' hrec
    · have hj1 : 1 ≤ j := by omega
      have hcond1 : (Nat.ble 1 j && Nat.ble j N) = true := by
        rw [Bool.and_eq_true_iff]; exact ⟨Nat.ble_eq_true_of_le hj1, Nat.ble_eq_true_of_le hjN⟩
      rw [hcond1, ite_cond_true] at hbody
      obtain ⟨huk1, hbody⟩ := Bool.and_eq_true_iff.mp hbody
      obtain ⟨vk, hvk_def, hbody⟩ := bindB_true_iff.mp hbody
      obtain ⟨vaN, hvaN_def, hbody⟩ := bindB_true_iff.mp hbody
      obtain ⟨hrep, hlarge⟩ := Bool.and_eq_true_iff.mp hbody
      have hc_eq : c % 2 ^ P = pureInvOdd (3 ^ j) P % 2 ^ P :=
        inv_odd_unique hinv (pureInvOdd_spec (three_pow_odd j) P h1P).1
      have huk_eq : uk = (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P := by
        rw [huk_def, hmaskP, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm c,
          Nat.mul_mod (2 ^ j) c, hc_eq, ← Nat.mul_mod]
      have hvk_eq : vk = uk - 1 := by rw [hvk_def, nat_sub_eq]
      have hvaN_eq : vaN = vk % 2 ^ N := by rw [hvaN_def, hmaskN, land_mask_eq_mod]
      dsimp only; rw [← huk_eq, ← hvk_eq]
      refine ⟨Nat.le_of_ble_eq_true huk1, ?_, fun hjlt hnot_small l hl1 hl_max hbor => ?_⟩
      · rw [← hvaN_eq]; exact fastReplay_sound ctzFuel 3 B vaN hrep
      · have hskip_f : (Nat.ble j (Nat.add t 1) && Nat.blt (Nat.pow 3 j) t1Pow) = false := by
          rw [Bool.eq_false_iff]; intro hs
          obtain ⟨hs1, hs2⟩ := Bool.and_eq_true_iff.mp hs
          apply hnot_small
          refine ⟨by have := Nat.le_of_ble_eq_true hs1; rwa [nat_add_eq] at this, ?_⟩
          have := Nat.le_of_ble_eq_true hs2
          rwa [nat_pow_eq, ht1Pow] at this
        have hlt_t : (Nat.blt j N && !(Nat.ble j (Nat.add t 1) && Nat.blt (Nat.pow 3 j) t1Pow)) = true := by
          have hjlt_b : Nat.blt j N = true := Nat.ble_eq_true_of_le hjlt
          rw [hjlt_b, hskip_f]; rfl
        rw [hlt_t, ite_cond_true] at hlarge
        obtain ⟨max_l, hmax_l_def, hlarge⟩ := bindB_true_iff.mp hlarge
        obtain ⟨hsmall18, hswar⟩ := Bool.and_eq_true_iff.mp hlarge
        have hmax_l_eq : max_l = N - 1 - j := by rw [hmax_l_def, nat_sub_eq, nat_sub_eq]
        by_cases hl18 : l ≤ 18
        · exact checkLargeS_Small18_mem htwoN hmaskN hvaN_eq 18 l hl1 hl18
            (by rwa [hmax_l_eq]) hsmall18 hbor
        · have hl19 : 19 ≤ l := by omega
          have hmax19 : 19 ≤ max_l := by omega
          rw [Nat.ble_eq_true_of_le hmax19, ite_cond_true] at hswar
          simp only [bindB_eq, Bool.and_eq_true] at hswar
          rcases hswar with ⟨hscan0, hscan1⟩
          set wz := min 64 (t + l)
          have hwz32 : 32 ≤ wz := by dsimp only [wz]; omega
          set q := N - l
          set q_rel := q - (j + 1)
          have hq_rel_lt : q_rel < max_l - 18 := by omega
          have hq_eq : j + 1 + q_rel = q := by omega
          have hdiv_uk : (2 ^ l * uk) / 2 ^ N = (Nat.shiftRight uk (Nat.add j 1)) / 2 ^ q_rel := by
            rw [show 2 ^ N = 2 ^ l * 2 ^ q by rw [← pow_add]; congr 1; omega,
              Nat.mul_div_mul_left _ _ (by positivity), nat_shr_eq, Nat.shiftRight_eq_div_pow,
              nat_add_eq, Nat.div_div_eq_div_mul, ← pow_add, hq_eq]
          set uk_sh := Nat.shiftRight uk (Nat.add j 1)
          set mLim := Nat.sub (Nat.shiftLeft 1 (Nat.sub max_l 18)) 1
          set mWin := Nat.sub (Nat.shiftLeft 1 (Nat.add max_l 32)) 1
          set uk_win := Nat.land uk_sh mWin
          have hbor_sh : (((vk / 2 ^ N) % 2 ^ wz + 2 ^ wz - (uk_sh / 2 ^ q_rel) % 2 ^ wz) % 2 ^ wz) ≤ 1 := by
            rw [← hdiv_uk]; exact hbor
          have hcases32 := borrow_le_one_32 hwz32 hbor_sh
          dsimp only at hcases32
          set h32 := Nat.land (Nat.shiftRight vk N) 4294967295
          set hm32 := Nat.land (Nat.add h32 4294967295) 4294967295
          have hh32_eq : h32 = (vk / 2 ^ N) % 2 ^ 32 := by
            dsimp only [h32]; rw [land_m32_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
          have hhm32_eq : hm32 = (h32 + (2 ^ 32 - 1)) % 2 ^ 32 := by
            dsimp only [hm32]; rw [land_m32_eq_mod, nat_add_eq, m32_eq]
          rw [← hh32_eq, ← hhm32_eq] at hcases32
          have htb_lim : Nat.testBit mLim q_rel = true := by
            dsimp only [mLim]; rw [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul,
              nat_sub_eq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hq_rel_lt
          have huk_win_tb : ∀ k < 28, Nat.testBit uk_win (q_rel + 4 + k) =
              Nat.testBit uk_sh (q_rel + 4 + k) := by
            intro k hk
            dsimp only [uk_win]
            rw [land_mask_eq_mod, nat_add_eq, Nat.testBit_mod_two_pow,
              decide_eq_true (by omega : q_rel + 4 + k < max_l + 32), Bool.true_and]
          set p0 := Nat.shiftRight h32 4
          set p1 := Nat.shiftRight hm32 4
          have hhit : checkHitLargeS28_R3 ctzFuel N B t twoN maskN vk vaN uk j q_rel = true := by
            rcases hcases32 with hm0 | hm1
            · have htb : Nat.testBit (Nat.land (shiftAnd28Flat uk_win (Nat.xor uk_win mWin) p0) mLim)
                  q_rel = true := by
                rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
                refine shiftAnd28Flat_spec (P := Nat.add max_l 32) (by rw [nat_add_eq]; omega) rfl
                  fun k hk => (huk_win_tb k hk).trans (testBit_match_of_mod32 hm0 k hk)
              exact scanSwarHits_sound ctzFuel 256 _ _ q_rel hscan0 htb
            · by_cases hp_eq : Nat.beq p1 p0 = true
              · have hp10 : p1 = p0 := Nat.eq_of_beq_eq_true hp_eq
                have htb : Nat.testBit (Nat.land (shiftAnd28Flat uk_win (Nat.xor uk_win mWin) p0) mLim)
                    q_rel = true := by
                  rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
                  refine shiftAnd28Flat_spec (P := Nat.add max_l 32) (by rw [nat_add_eq]; omega) rfl
                    fun k hk => ?_
                  rw [← hp10]; exact (huk_win_tb k hk).trans (testBit_match_of_mod32 hm1 k hk)
                exact scanSwarHits_sound ctzFuel 256 _ _ q_rel hscan0 htb
              · rw [Bool.eq_false_iff.mpr hp_eq, ite_cond_false] at hscan1
                have htb : Nat.testBit (Nat.land (shiftAnd28Flat uk_win (Nat.xor uk_win mWin) p1) mLim)
                    q_rel = true := by
                  rw [nat_land_eq, Nat.testBit_and, htb_lim, Bool.and_true]
                  refine shiftAnd28Flat_spec (P := Nat.add max_l 32) (by rw [nat_add_eq]; omega) rfl
                    fun k hk => (huk_win_tb k hk).trans (testBit_match_of_mod32 hm1 k hk)
                exact scanSwarHits_sound ctzFuel 256 _ _ q_rel hscan1 htb
          unfold checkHitLargeS28_R3 at hhit
          simp only [bindB_eq] at hhit
          have hq_code : Nat.add (Nat.add j 1) q_rel = q := by rw [nat_add_eq, nat_add_eq]; omega
          rw [hq_code, Nat.ble_eq_true_of_le (by rw [nat_add_eq]; omega : Nat.add q 19 ≤ N),
            ite_cond_true, show Nat.sub N q = l by rw [nat_sub_eq]; omega] at hhit
          set wz_code := if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l
          have hwz_eq : wz_code = wz := by
            dsimp only [wz_code, wz]; rw [nat_add_eq]
            cases hble : Nat.ble 64 (t + l)
            · rw [ite_cond_false]
              have : ¬ 64 ≤ t + l := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
              omega
            · rw [ite_cond_true]; have := Nat.le_of_ble_eq_true hble; omega
          have hdiv_q : (2 ^ l * uk) / 2 ^ N = uk / 2 ^ q := by
            rw [show 2 ^ N = 2 ^ l * 2 ^ q by rw [← pow_add]; congr 1; omega,
              Nat.mul_div_mul_left _ _ (by positivity)]
          have hble_wz : Nat.ble (Nat.land (Nat.sub (Nat.add
              (Nat.land (Nat.shiftRight vk N) (Nat.sub (Nat.shiftLeft 1 wz_code) 1))
              (Nat.shiftLeft 1 wz_code))
              (Nat.land (Nat.shiftRight uk q) (Nat.sub (Nat.shiftLeft 1 wz_code) 1)))
              (Nat.sub (Nat.shiftLeft 1 wz_code) 1)) 1 = true := by
            rw [land_mask_eq_mod, land_mask_eq_mod, land_mask_eq_mod]
            simp only [nat_sub_eq, nat_add_eq, nat_shl_eq, nat_shr_eq, Nat.shiftLeft_eq,
              Nat.shiftRight_eq_div_pow, one_mul, hwz_eq, ← hdiv_q]
            exact Nat.ble_eq_true_of_le hbor
          rw [hble_wz, ite_cond_true] at hhit
          have hcand : Nat.land (Nat.sub (Nat.add vaN twoN)
              (Nat.land (Nat.shiftLeft uk l) maskN)) maskN =
              (vk % 2 ^ N + 2 ^ N - (2 ^ l * uk) % 2 ^ N) % 2 ^ N := by
            rw [hmaskN, land_mask_eq_mod, land_mask_eq_mod, hvaN_eq, htwoN, nat_sub_eq, nat_add_eq,
              nat_shl_eq, Nat.shiftLeft_eq, mul_comm uk]
          rw [hcand] at hhit
          exact fastReplay_sound ctzFuel 3 B _ hhit

theorem checkTablesR3Fast28Range_sound {N B k_lo k_hi : ℕ}
    (h : checkTablesR3Fast28Range N B k_lo k_hi = true) :
    ValidTablesRange3 N B k_lo k_hi := by
  dsimp only [checkTablesR3Fast28Range] at h
  obtain ⟨hb0, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb1, _⟩ := Bool.and_eq_true_iff.mp hb0
  obtain ⟨hb2, hlohi⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨_, hN12⟩ := Bool.and_eq_true_iff.mp hb2
  have hN12' : N + 12 ≤ B := by have := Nat.le_of_ble_eq_true hN12; rwa [nat_add_eq] at this
  have hlohi' : k_lo ≤ k_hi := Nat.le_of_ble_eq_true hlohi
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨t1Pow, ht1Pow_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨P, hP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨ctzFuel, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskP, hmaskP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨twoN, htwoN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskN, hmaskN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨ck, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨pow3k, hpow3k_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hinv_beq, hloop⟩ := Bool.and_eq_true_iff.mp h
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have ht1Pow_eq : t1Pow = 2 ^ (t + 1) := by
    rw [ht1Pow_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq]
  have hP_eq : P = 2 * N + 128 := by rw [hP_def, nat_add_eq, nat_mul_eq]
  have htwoN_eq : twoN = 2 ^ N := by rw [htwoN_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hmaskN_eq : maskN = Nat.sub (Nat.shiftLeft 1 N) 1 := by rw [hmaskN_def, htwoN_def]
  rw [hpow3k_def] at hinv_beq
  have hinv := powModAux_inv_cert hmaskP_def hinv_beq
  intro j hj_gt hj_le hjN
  have hres := checkTablesR3Fast28RangeLoop_sound (P := P) (by omega) ht_eq ht1Pow_eq (by omega)
    htwoN_eq hmaskP_def hmaskN_eq (Nat.sub k_hi k_lo) k_hi ck j
    (by rw [nat_sub_eq]; omega) (by rw [nat_sub_eq]; omega) hj_le hjN hinv hloop
  rwa [hP_eq, ht_eq] at hres

end Collatz.RiseCapsFastR2
