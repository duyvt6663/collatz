import Collatz.OpenPathUnconditional

/-!
# Refined Whole-Window + Predecessor-Pruned Period Thresholds & `Claim C08` Impossibility Barrier

This standalone module (`Collatz/WindowCeilingRefined.lean`) strengthens the whole-window
packed-polynomial evaluator of `Collatz/CyclesWhole.lean` (`2159 * 2 ^ 60` on Row A,
`25529 * 2 ^ 60` on Row B) and `Collatz/CyclesSieve.lean` (`2177 * 2 ^ 60` on Row A,
`26142 * 2 ^ 60` on Row B) in three directions:

1. **Part 1 — Sound Refined Whole-Window + Entry-Predecessor-Pruned Evaluator (`L_A = 2151`, `L_B = 25505`)**:
   - At window entry `j = 0`, any path element `x = A.x i` in cell `[z, w)` satisfies
     `x ≤ xUpper G B w h = ⌊B · 2^h · M / lo G w⌋`.
   - When `h = 0` and `2 * xUpper G B w 0 < 3 * B`, any element with `x % 3 = 2` has immediate
     odd Collatz predecessor `v = (2 * x - 1) / 3 < B` with `T (T v) = x`; by forward determinism
     of `T` and `Path.avoids`, `x % 3 = 2` is impossible (`entry_exclude_mod3_two`), leaving only
     `x % 3 = 1` with progression count `capCeil3 = ⌈m / 3⌉ = (m + 2) / 3`.
   - When `h = 1` and `2 * xUpper G B w 1 < 6 * B`, any element with `x % 3 = 2` satisfies
     `(2 * x - 1) / 6 < B`, so `ReachesOne (x / 2)` holds at entry (`entry_mark_mod3_two`),
     routing the `x % 3 = 2` share into the `marked = true` state from step `j = 0` while keeping
     the simultaneous partition identity `capCeil3 + capFloor3 = (m + 2) / 3 + (m + 1) / 3 = m - m / 3`
     (`capCeil3_add_capFloor3`) with **zero per-class `+1` rounding inflation**.
   - Combined with a finer integer price scale `schemeRefined G = ⟨1020, 637, 8160, 18, G, true, true⟩`
     (`top = 8160 < 8192`), kernel evaluation (`decide +kernel`) of the 42 Row A cells and 45 Row B
     cells lowers the verified-range thresholds to:
     * **Row A (`217,976,794,617 ≤ p`, `137,528,045,312 ≤ oddCount n p`)**: `L_A = 2151`
       (`2151 * 2 ^ 60`, saving `8 · 2^60` below `2159 * 2 ^ 60` and `26 · 2^60` below `2177 * 2 ^ 60`).
     * **Row B (`1,411,629,234,715 ≤ p`, `890,638,885,193 ≤ oddCount n p`)**: `L_B = 25505`
       (`25505 * 2 ^ 60`, saving `24 · 2^60` below `25529 * 2 ^ 60` and `637 · 2^60` below `26142 * 2 ^ 60`).

2. **Part 2 — `Claim C08` Entry-Deletion Counterfactual Barrier Theorem**:
   - Formalizes the exact continuous-density real/rational budget on the canonical 42-cell Row A
     cover (`Whole.scheme .a = ⟨576, 360, 4608, 18, .a, true, true⟩`), removing all discrete `+1`
     progression and mod-3 rounding terms (`capUnitReal G B z w f H = (width + 1) · 2^H / 2^(f + 1)`).
   - Proves via exact 192-bit packed extraction (`HoldsExact.extract_eq`) and discrete convexity
     in the cell target `t` (`walkSeed_sub_le`) that **even with 100% deletion of `h ≤ 1` entry
     survivals** (`weightsZeroH01`) — and a fortiori for any nonnegative survival profile with
     unmarked density `≥ 2/3` on `h ≥ 2`, including depth-`d` `1/3` entry survival on `h ≤ 1`
     (`weightsThirdH01`, unmarked or marked) — and maximizing over **all** cell target choices `cs`
     on the 42 canonical Row A cells (`cs.map Prod.fst = rowAEndpoints`), the Row A budget
     inequality strictly fails for every `B ∈ [2075 * 2 ^ 60, 2077 * 2 ^ 60]`, and any
     `B ≥ 2075 * 2 ^ 60` closing the continuous-density budget satisfies
     `(2077728 / 1000 : ℝ) * 2 ^ 60 < (B : ℝ)` (`> 2077 * 2 ^ 60 > 2075 * 2 ^ 60`).

3. **Part 3 — Downstream Unconditional Open-Path & Full `T`-Cycle (`NoNontrivialCycles`) Composition**:
   - Discharges `HercherCor29` at `2151 * 2 ^ 60` and `N13WindowBound` at `25505 * 2 ^ 60`.
   - Because `entry_exclude_mod3_two` and `entry_mark_mod3_two` rely only on forward determinism of
     `T` and `Path.avoids` (never periodicity), `coverARefined0` and `coverBRefined0` transfer
     directly to nonconvergent open paths, yielding unconditional open-path descent and
     least-counterexample multiplier/growth floors up to `217,976,794,617` shortcut steps from
     `VerifiedBelow (2151 * 2 ^ 60)` and up to `1,411,629,234,715` shortcut steps from
     `VerifiedBelow (25505 * 2 ^ 60)` (zero external search hypotheses).
   - Bridges nontrivial full Collatz `T`-cycles to `T₁`-cycles (`extract_T₁_cycle_of_T_cycle`),
     lifting the period lower bounds to `355,504,839,929 ≤ k` (`2151 * 2 ^ 60`) and
     `2,302,268,119,908 ≤ k` (`25505 * 2 ^ 60`) and connecting directly to
     `Collatz.NoNontrivialCycles` and `Collatz.Conjecture`.
-/

namespace Collatz.WindowCeilingRefined

open Finset Real
open Collatz.Cycles
open Collatz.Cycles.Window
open Collatz.Cycles.Window.Packed
open Collatz.OpenPathUnconditional

/-! ## Part 1: Sound Refined Whole-Window + Entry-Predecessor-Pruned Evaluator -/

/-- Refined Row A level multiplier `L_A = 2151` (`2151 * 2 ^ 60`). -/
abbrev L_A : ℕ := 2151

/-- Refined Row B level multiplier `L_B = 25505` (`25505 * 2 ^ 60`). -/
abbrev L_B : ℕ := 25505

/-- Refined Row A verification threshold `2151 * 2 ^ 60`. -/
abbrev levelA_refined : ℕ := L_A * 2 ^ 60

/-- Refined Row B verification threshold `25505 * 2 ^ 60`. -/
abbrev levelB_refined : ℕ := L_B * 2 ^ 60

/-- High-resolution whole-window + mod-3 sieved scheme (`S = 1020`, `tip = 637`, `top = 8160 < 8192`,
    `cut = 18`, `whole = true`, `sieve = true`). -/
def schemeRefined (G : Row) : Scheme := ⟨1020, 637, 8160, 18, G, true, true⟩

/-- Sound integer upper bound on `A.x i` for any path point in residue prefix `A.r i < w` at height `h`. -/
def xUpper (G : Row) (B w h : ℕ) : ℕ := (B * 2 ^ h * M) / lo G w

/-- Single-residue-class (`x % 3 = 1`) progression cap `⌈m / 3⌉ = (m + 2) / 3`. -/
def capCeil3 (G : Row) (B z w f H : ℕ) : ℕ :=
  let m := (width G B z w + 1) * 2 ^ H / 2 ^ (f + 1) + 1
  (m + 2) / 3

/-- Complementary residue-class (`x % 3 = 2`) share `(m + 1) / 3`, satisfying
    `capCeil3 + capFloor3 = m - m / 3 = cap` with zero `+1` rounding inflation. -/
def capFloor3 (G : Row) (B z w f H : ℕ) : ℕ :=
  let m := (width G B z w + 1) * 2 ^ H / 2 ^ (f + 1) + 1
  (m + 1) / 3

lemma capCeil3_add_capFloor3 (G : Row) (B z w f H : ℕ) :
    capCeil3 G B z w f H + capFloor3 G B z w f H = cap G B z w f H := by
  unfold capCeil3 capFloor3 cap; dsimp only
  generalize (width G B z w + 1) * 2 ^ H / 2 ^ (f + 1) + 1 = m; omega

lemma capCeil3_le_cap (G : Row) (B z w f H : ℕ) :
    capCeil3 G B z w f H ≤ cap G B z w f H := by
  have := capCeil3_add_capFloor3 G B z w f H; omega

lemma capFloor3_le_cap (G : Row) (B z w f H : ℕ) :
    capFloor3 G B z w f H ≤ cap G B z w f H := by
  have := capCeil3_add_capFloor3 G B z w f H; omega

lemma le_xUpper {G : Row} {B w h : ℕ} (A : Path G B) (hb : 0 < B) (hw : w ≤ G.den)
    {i : ℕ} (hi : i < G.den) (hu : A.r i < w) (hh : A.h i = h) :
    A.x i ≤ xUpper G B w h := by
  have hd := dpos G
  have hM : (0 : ℝ) < M := by norm_num [M]
  have hB : (0 : ℝ) < B := by exact_mod_cast hb
  have hx : 0 < A.x i := by have := A.odd i hi; omega
  have hx' : (0 : ℝ) < A.x i := by exact_mod_cast hx
  have hlw_pos : 0 < lo G w :=
    lt_of_lt_of_le (by decide : 0 < M / 2) (le_max_left _ _)
  have hrw : (A.r i : ℝ) * G.d ≤ (w : ℝ) * G.d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu.le) hd.le
  have hband := (A.band i hi).2
  rw [hh] at hband
  have hlog : log (A.x i) + -((w : ℝ) * G.d) ≤ log B + (h : ℝ) * log 2 := by
    linarith only [hband, hrw]
  have hyw : (A.x i : ℝ) * lo G w ≤ (B : ℝ) * (2 : ℝ) ^ h * M := by
    refine (mul_le_mul_of_nonneg_left (lo_le G hw) hx'.le).trans ?_
    rw [mul_left_comm, ← exp_log hx', ← exp_add, neg_mul]
    have he := exp_le_exp.mpr hlog
    rw [exp_add (log B), exp_log hB, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at he
    exact (mul_le_mul_of_nonneg_left he hM.le).trans_eq (by ring)
  have hyw_nat : A.x i * lo G w ≤ B * 2 ^ h * M := by exact_mod_cast hyw
  unfold xUpper
  exact (Nat.le_div_iff_mul_le hlw_pos).mpr hyw_nat

/-- Entry `h = 0` predecessor exclusion: when `2 * xUpper G B w 0 < 3 * B`, no path element in
    `A.r i < w` at height `0` can have `A.x i % 3 = 2`, because `v = (2 * x - 1) / 3 < B` is a
    positive odd integer with `T (T v) = x`. Uses only forward determinism of `T` and `A.avoids`. -/
lemma entry_exclude_mod3_two {G : Row} {B w : ℕ} (A : Path G B)
    (hb : 4 < B) (hv : VerifiedBelow B) (hw : w ≤ G.den)
    (hcut : 2 * xUpper G B w 0 < 3 * B)
    {i : ℕ} (hi : i < G.den) (hu : A.r i < w) (hh : A.h i = 0) :
    A.x i % 3 = 1 := by
  have hunit := A.unit i hi
  have hodd := A.odd i hi
  have hlarge := A.large i hi
  have hxmax := le_xUpper A (by omega) hw hi hu hh
  by_contra hne
  have hmod2 : A.x i % 3 = 2 := by omega
  let v := (2 * A.x i - 1) / 3
  have hv_eq : 2 * A.x i = 3 * v + 1 := by omega
  have hv_odd : v % 2 = 1 := by omega
  have hv_pos : 0 < v := by omega
  have hv_lt : v < B := by omega
  have hT : T (T v) = A.x i := by
    unfold T
    split_ifs <;> omega
  apply A.avoids i hi hb
  rw [← hT]
  exact reaches_next (reaches_next (hv v hv_pos hv_lt))

/-- Entry `h = 1` predecessor marking: when `2 * xUpper G B w h < 6 * B`, every path element in
    `A.r i < w` at height `h` with `A.x i % 3 ≠ 1` satisfies `ReachesOne (A.x i / 2)` via
    `v = (2 * x - 1) / 3` (`v / 2 < B`) and `Window.transport`. -/
lemma entry_mark_mod3_two {G : Row} {B w h : ℕ} (A : Path G B)
    (hb : 4 < B) (hv : VerifiedBelow B) (hw : w ≤ G.den)
    (hcut : 2 * xUpper G B w h < 6 * B)
    {i : ℕ} (hi : i < G.den) (hu : A.r i < w) (hh : A.h i = h)
    (hmod : A.x i % 3 ≠ 1) :
    ReachesOne (A.x i / 2) := by
  have hunit := A.unit i hi
  have hodd := A.odd i hi
  have hlarge := A.large i hi
  have hxmax := le_xUpper A (by omega) hw hi hu hh
  have hmod2 : A.x i % 3 = 2 := by omega
  let v := (2 * A.x i - 1) / 3
  have hv_eq : 2 * A.x i = 3 * v + 1 := by omega
  have hv2_pos : 0 < v / 2 := by omega
  have hv2_lt : v / 2 < B := by omega
  exact transport hv_eq hodd (hv (v / 2) hv2_pos hv2_lt)

/-- At most `(m + 2) / 3` distinct values of `b + a * k` (`k < m`, `3 ∤ a`) can satisfy `x ≡ 1 (mod 3)`. -/
lemma progression_mod3_one {s : Finset ℕ} {x : ℕ → ℕ} {a m : ℕ}
    (hu : ∀ i ∈ s, x i % 3 = 1) (hi : Set.InjOn x ↑s)
    (ha : a % 3 ≠ 0) (b : ℕ)
    (hs : ∀ i ∈ s, ∃ k < m, x i = b + a * k) :
    s.card ≤ (m + 2) / 3 := by
  classical
  choose! k hk he using hs
  let f := fun i => k i / 3
  have hf : Set.InjOn f ↑s := by
    intro i h j h' e
    have u := hu i h
    have v := hu j h'
    unfold f at e
    apply hi h h'
    have eq : k i = k j := by
      by_contra ne
      have hh' : x i % 3 = x j % 3 := u.trans v.symm
      rw [he i h, he j h', Nat.add_mod, Nat.add_mod b (a * k j),
        Nat.mul_mod, Nat.mul_mod a (k j)] at hh'
      rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with h3 | h3 <;> rw [h3] at hh' <;> omega
    rw [he i h, he j h', eq]
  rw [← card_image_of_injOn hf]
  refine (card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h)).trans
    (card_range ((m + 2) / 3)).le
  intro y hy
  obtain ⟨i, h, rfl⟩ := mem_image.mp hy
  have := hk i h
  simp only [id, mem_coe, mem_range, f]
  omega

/-- Single-class (`x % 3 = 1`) capacity bound for a height fiber over an `N`-step cell window. -/
lemma capacity_mod3_one {G : Row} {B z w N : ℕ} (A : Path G B)
    (hb : 0 < B) (g : good G N z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A N z w i)
    (eq : ∀ i ∈ s, ∀ k ∈ s, ∀ t ≤ N, A.h (i + t) = A.h (k + t))
    (H : ℕ) (hH : ∀ i ∈ s, A.h (i + N) = H)
    (hm1 : ∀ i ∈ s, A.x i % 3 = 1) :
    s.card ≤ capCeil3 G B z w (turns G z N) H := by
  rcases s.eq_empty_or_nonempty with e | ne
  · simp [e]
  obtain ⟨k, hk, hm⟩ := exists_min_image s A.x ne
  have lt (i) (hi : i ∈ s) : i < G.den := by have := (hs i hi).1; omega
  let f := turns G z N
  let a := A.h k + f - H
  apply progression_mod3_one (x := A.x) hm1
    (A.distinct.mono (show ↑s ⊆ ↑(range G.den) from fun i hi => mem_range.mpr (lt i hi)))
    (a := 2 ^ (a + 1)) ?_ (A.x k)
  · intro i hi
    have l := hm i hi
    obtain ⟨u, hu, he⟩ := word A g (hs k hk) (hs i hi) N le_rfl (eq k hk i hi)
    rw [hH k hk] at hu
    have ua : u = a := by unfold a f; omega
    subst u
    have od := A.odd (k + N) (hs k hk).1
    have od' := A.odd (i + N) (hs i hi).1
    have md : 3 ^ N * A.x i ≡ 3 ^ N * A.x k [MOD 2 ^ (a + 1)] := by
      apply Nat.ModEq.add_left_cancel (a := 2 ^ a * A.x (k + N)) (b := 2 ^ a * A.x (i + N))
      · rw [pow_succ]
        exact Nat.ModEq.mul_left' _ (od.trans od'.symm : A.x (k + N) ≡ A.x (i + N) [MOD 2])
      exact he ▸ Nat.ModEq.refl _
    have md' : A.x i ≡ A.x k [MOD 2 ^ (a + 1)] :=
      Nat.ModEq.cancel_left_of_coprime
        (show Nat.Coprime (2 ^ (a + 1)) (3 ^ N) from (by decide : Nat.Coprime 2 3).pow _ _) md
    obtain ⟨v, hv⟩ := (Nat.modEq_iff_dvd' l).mp md'.symm
    refine ⟨v, ?_, by omega⟩
    have hl := (A.band k (lt k hk)).1
    have hu' := (A.band i (lt i hi)).2
    have hh := eq k hk i hi 0 (Nat.zero_le _)
    simp only [add_zero] at hh
    rw [← hh] at hu'
    have low := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hs k hk).2.1) (dpos G).le
    have up := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hs i hi).2.2.le) (dpos G).le
    have hw := width_le G (h := A.h k) hb g.1.le g.2.1
      (show 0 < A.x k by have := A.odd k (lt k hk); omega)
      (show 0 < A.x i by have := A.odd i (lt i hi); omega) l
      (by linarith only [hl, low]) (by linarith only [hu', up])
    rw [hv] at hw
    have cancel_height : (2 ^ (a + 1) * v) * 2 ^ H = (v * 2 ^ (turns G z N + 1)) * 2 ^ (A.h k) := by
      rw [mul_right_comm, ← pow_add, show a + 1 + H = turns G z N + 1 + A.h k by omega, pow_add]
      ring
    have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_of_le hw)
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (show 0 < 2 ^ (A.h k) by positivity)
    rw [← cancel_height, mul_right_comm (width G B z w + 1)]
    exact Nat.mul_le_mul_right _ hlt.le
  · intro h0
    have h := Nat.dvd_of_mod_eq_zero h0
    have : 3 ∣ (2 : ℕ) := Nat.prime_three.dvd_of_dvd_pow h
    omega

/-- Generic terminal-seed backward shortfall recurrence matching `Scheme.walk`. -/
def walkSeed (seed : ℕ → ℕ) (C : Scheme) (z w : ℕ) : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, h, _, b => b * seed h
  | k + 1, h, m, b =>
    if b = 0 then 0 else
    let j := C.last - k
    let n := C.branches z j h
    sigma (fun H => if C.allowed m h n H then
      walkSeed seed C z w k H (C.mark m h n H) (b - C.fee z w j h H) else 0) n

/-- Generic terminal-seed 132-bit packed backward evaluator matching `Packed.pk`. -/
def pkSeed (seed : ℕ → ℕ) (C : Scheme) (z w : ℕ) : ℕ → ℕ → Bool → ℕ
  | 0, h, _ => seed h
  | k + 1, h, m => row C z w (C.last - k) (pkSeed seed C z w k) h m

private lemma allowed_mono (C : Scheme) {f₁ f₂ : Bool} (hf : f₁ = true → f₂ = true)
    (h n H : ℕ) (ha : C.allowed f₂ h n H = true) : C.allowed f₁ h n H = true := by
  cases f₁ <;> cases f₂
  · exact ha
  · by_cases hs : C.sieve = true <;> simp_all [Scheme.allowed]
  · exfalso; exact Bool.false_ne_true (hf rfl)
  · exact ha

private lemma mark_mono (C : Scheme) {f₁ f₂ : Bool} (hf : f₁ = true → f₂ = true)
    (h n H : ℕ) (hm : C.mark f₁ h n H = true) : C.mark f₂ h n H = true := by
  cases f₁ <;> cases f₂
  · exact hm
  · unfold Scheme.mark at hm ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hm ⊢
    rcases hm with ⟨hs, ⟨_, hn⟩ | h2⟩
    · exact ⟨hs, Or.inl ⟨Or.inl trivial, hn⟩⟩
    · exact ⟨hs, Or.inr h2⟩
  · exfalso; exact Bool.false_ne_true (hf rfl)
  · exact hm

/-- Soundness of `walkSeed` with terminal seed `capCeil3` when all surviving elements satisfy `x % 3 = 1`. -/
lemma walkSeed_ceil3_bound (C : Scheme) {B z w : ℕ} (A : Path C.grid B)
    (hv : C.inputs B) (hb : 0 < B) (g : good C.grid C.len z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A C.len z w i)
    (hm1 : ∀ i ∈ s, A.x i % 3 = 1)
    (k j : ℕ) (hj : j + k = C.len) (h b m : ℕ) (flag : Bool)
    (hh : ∀ i ∈ s, A.h (i + j) = h)
    (hm : ∀ i ∈ s, flag = true → ReachesOne (A.x (i + j) / 2))
    (eq : ∀ i ∈ s, ∀ l ∈ s, ∀ t ≤ j, A.h (i + t) = A.h (l + t))
    (hp : ∀ i ∈ s, m ≤ b + C.paid A i j) :
    (∑ i ∈ s, (m - C.paid A i C.len)) ≤
      walkSeed (capCeil3 C.grid B z w (turns C.grid z C.len)) C z w k h flag b := by
  induction k generalizing s j h b flag with
  | zero =>
    have : j = C.len := by omega
    subst j
    rw [walkSeed]
    refine (sum_le_sum (g := fun _ => b) fun i hi => Nat.sub_le_iff_le_add.mpr (hp i hi)).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (capacity_mod3_one A hb g s hs eq h hh hm1)
  | succ k ih =>
    rw [walkSeed]
    split
    · apply le_of_eq; apply sum_eq_zero; intro i hi
      have he : C.paid A i j ≤ C.paid A i C.len :=
        sum_le_sum_of_subset (range_mono (by omega))
      have := hp i hi; omega
    simp only [show C.last - k = j by unfold Scheme.len at hj; omega, sigma_eq]
    let next := fun i => A.h (i + j + 1)
    have hn (i) (hi : i ∈ s) : next i ∈ range (C.branches z j h) := by
      obtain ⟨a, _, _, e⟩ := jump A g (hs i hi) j (by omega)
      rw [hh i hi] at e; apply mem_range.mpr; unfold next Scheme.branches; omega
    rw [← sum_fiberwise_of_maps_to hn]
    apply sum_le_sum; intro H _
    let u := s.filter fun i => next i = H
    have step (i) (hi : i ∈ u) :
        ∃ a, 2 ^ a * A.x (i + j + 1) = 3 * A.x (i + j) + 1 ∧ H + a = C.branches z j h := by
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨a, _, hx, he⟩ := jump A g (hs i hi) j (by omega)
      unfold next at ei; rw [ei, hh i hi] at he
      exact ⟨a, hx, by unfold Scheme.branches; omega⟩
    split
    · apply ih u (fun i hi => hs i (mem_filter.mp hi).1)
        (fun i hi => hm1 i (mem_filter.mp hi).1) (j + 1) (by omega)
      · intro i hi; rw [← add_assoc]; exact (mem_filter.mp hi).2
      · intro i hi hflag
        obtain ⟨hi', _⟩ := mem_filter.mp hi
        obtain ⟨a, hx, he⟩ := step i hi
        simp only [Scheme.mark, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hflag
        obtain ⟨hb', hv'⟩ := hv hflag.1
        have hj' := (hs i hi').1
        rw [← add_assoc]
        rcases hflag.2 with ⟨test, eq'⟩ | ⟨_, test⟩
        · have ha : a = 1 := by omega
          rw [ha, pow_one] at hx
          apply transport hx (A.odd _ (by omega))
          rcases test with hf | hz
          · exact hm i hi' hf
          exact mark_zero A hb' hv' (by omega) ((hh i hi').trans hz)
        · apply smaller_mark A hb' hv' (by omega) hx; rw [hh i hi']; omega
      · intro i hi l hl t ht
        obtain ⟨hi, ei⟩ := mem_filter.mp hi; obtain ⟨hl, el⟩ := mem_filter.mp hl
        rcases Nat.eq_or_lt_of_le ht with rfl | h'
        · rw [← add_assoc, ← add_assoc]; exact ei.trans el.symm
        exact eq i hi l hl _ (by omega)
      · intro i hi
        obtain ⟨hi, ei⟩ := mem_filter.mp hi; unfold next at ei
        have hu := (hs i hi).2.2
        have hf := follow A g (hs i hi) (j + 1) (by omega)
        rw [← add_assoc] at hf
        have he := C.raw_ge A (i := i + j + 1) (r := pos C.grid z (j + 1) + (w - z)) (by omega)
          (g.2.2 _ (by omega))
        have h' := hp i hi; rw [ei] at he; unfold Scheme.paid at h' ⊢
        rw [sum_range_succ, ei, hh i hi]
        have hf₀ := follow A g (hs i hi) j (by omega)
        have hb' : C.bonus h H (A.r (i + j)) (A.r (i + j + 1)) =
            C.bonus h H (pos C.grid z j) (pos C.grid z (j + 1)) := by
          simp [Scheme.bonus, hf, hf₀]
        have src : j = 0 → price C.grid C.S w h ≤ C.raw A (i + j) := by
          intro ej; rw [← hh i hi, ej, add_zero]; exact C.raw_ge A hu.le g.2.1
        have extle :
            C.extra j h H (pos C.grid z j) (pos C.grid z (j + 1)) (price C.grid C.S w h) ≤
            C.extra j h H (A.r (i + j)) (A.r (i + j + 1)) (C.raw A (i + j)) := by
          unfold Scheme.extra; rw [hb']; split_ifs <;> omega
        unfold Scheme.fee; omega
    · rename_i bad
      apply le_of_eq; apply sum_eq_zero; intro i hi
      obtain ⟨hi', _⟩ := mem_filter.mp hi
      obtain ⟨a, hx, he⟩ := step i hi
      have hj' := (hs i hi').1
      exfalso; apply bad
      rw [Scheme.allowed, Bool.and_eq_true]
      constructor
      · by_contra hbase; simp at hbase; obtain ⟨⟨on, test⟩, hlt⟩ := hbase
        have ha := restrict_jump A (hv on).1 (hv on).2 (by omega) hx (by
          by_cases hf : flag = true
          · exact Or.inr (hm i hi' hf)
          exact Or.inl ((hh i hi').le.trans (test (by simpa using hf))))
        omega
      · rw [Bool.not_eq_true']; by_contra nope; rw [Bool.not_eq_false] at nope
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at nope
        exact smaller_exclude A (hv nope.1.1).1 (hv nope.1.1).2 (by omega) hx
          (by rw [hh i hi']; omega)

/-- Simultaneous two-flag split bound: routes `x % 3 ≠ 1` elements through `f₂` (`capFloor3`)
    and `x % 3 = 1` elements through `f₁` (`capCeil3`), rejoining `capCeil3 + capFloor3 = cap`
    on jointly allowed branches so no per-class `+1` rounding slack is ever introduced. -/
lemma walk_split_bound (C : Scheme) {B z w : ℕ} (A : Path C.grid B)
    (hv : C.inputs B) (hb : 0 < B) (g : good C.grid C.len z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A C.len z w i)
    (k j : ℕ) (hj : j + k = C.len) (h b m : ℕ) (f₁ f₂ : Bool)
    (hf_imp : f₁ = true → f₂ = true)
    (hh : ∀ i ∈ s, A.h (i + j) = h)
    (hm₁ : ∀ i ∈ s, f₁ = true → ReachesOne (A.x (i + j) / 2))
    (hm₂ : ∀ i ∈ s, A.x i % 3 ≠ 1 → f₂ = true → ReachesOne (A.x (i + j) / 2))
    (eq : ∀ i ∈ s, ∀ l ∈ s, ∀ t ≤ j, A.h (i + t) = A.h (l + t))
    (hp : ∀ i ∈ s, m ≤ b + C.paid A i j) :
    (∑ i ∈ s, (m - C.paid A i C.len)) ≤
      walkSeed (capCeil3 C.grid B z w (turns C.grid z C.len)) C z w k h f₁ b +
      walkSeed (capFloor3 C.grid B z w (turns C.grid z C.len)) C z w k h f₂ b := by
  induction k generalizing s j h b f₁ f₂ with
  | zero =>
    have : j = C.len := by omega
    subst j
    rw [walkSeed, walkSeed, ← Nat.mul_add, capCeil3_add_capFloor3]
    refine (sum_le_sum (g := fun _ => b) fun i hi => Nat.sub_le_iff_le_add.mpr (hp i hi)).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (capacity A hb g s hs eq h hh)
  | succ k ih =>
    rw [walkSeed, walkSeed]
    split
    · apply le_of_eq; apply sum_eq_zero; intro i hi
      have he : C.paid A i j ≤ C.paid A i C.len :=
        sum_le_sum_of_subset (range_mono (by omega))
      have := hp i hi; omega
    simp only [show C.last - k = j by unfold Scheme.len at hj; omega, sigma_eq, ← sum_add_distrib]
    let next := fun i => A.h (i + j + 1)
    have hn (i) (hi : i ∈ s) : next i ∈ range (C.branches z j h) := by
      obtain ⟨a, _, _, e⟩ := jump A g (hs i hi) j (by omega)
      rw [hh i hi] at e; apply mem_range.mpr; unfold next Scheme.branches; omega
    rw [← sum_fiberwise_of_maps_to hn]
    apply sum_le_sum; intro H _
    let u := s.filter fun i => next i = H
    have step (i) (hi : i ∈ u) :
        ∃ a, 2 ^ a * A.x (i + j + 1) = 3 * A.x (i + j) + 1 ∧ H + a = C.branches z j h := by
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨a, _, hx, he⟩ := jump A g (hs i hi) j (by omega)
      unfold next at ei; rw [ei, hh i hi] at he
      exact ⟨a, hx, by unfold Scheme.branches; omega⟩
    have paid_step : ∀ i ∈ u, m ≤ (b - C.fee z w j h H) + C.paid A i (j + 1) := by
      intro i hi
      obtain ⟨hi, ei⟩ := mem_filter.mp hi; unfold next at ei
      have hu := (hs i hi).2.2
      have hf := follow A g (hs i hi) (j + 1) (by omega)
      rw [← add_assoc] at hf
      have he := C.raw_ge A (i := i + j + 1) (r := pos C.grid z (j + 1) + (w - z)) (by omega)
        (g.2.2 _ (by omega))
      have h' := hp i hi; rw [ei] at he; unfold Scheme.paid at h' ⊢
      rw [sum_range_succ, ei, hh i hi]
      have hf₀ := follow A g (hs i hi) j (by omega)
      have hb' : C.bonus h H (A.r (i + j)) (A.r (i + j + 1)) =
          C.bonus h H (pos C.grid z j) (pos C.grid z (j + 1)) := by
        simp [Scheme.bonus, hf, hf₀]
      have src : j = 0 → price C.grid C.S w h ≤ C.raw A (i + j) := by
        intro ej; rw [← hh i hi, ej, add_zero]; exact C.raw_ge A hu.le g.2.1
      have extle :
          C.extra j h H (pos C.grid z j) (pos C.grid z (j + 1)) (price C.grid C.S w h) ≤
          C.extra j h H (A.r (i + j)) (A.r (i + j + 1)) (C.raw A (i + j)) := by
        unfold Scheme.extra; rw [hb']; split_ifs <;> omega
      unfold Scheme.fee; omega
    by_cases ha₂ : C.allowed f₂ h (C.branches z j h) H = true
    · have ha₁ : C.allowed f₁ h (C.branches z j h) H = true := allowed_mono C hf_imp _ _ _ ha₂
      rw [if_pos ha₁, if_pos ha₂]
      apply ih u (fun i hi => hs i (mem_filter.mp hi).1) (j + 1) (by omega)
        H (b - C.fee z w j h H) (C.mark f₁ h (C.branches z j h) H) (C.mark f₂ h (C.branches z j h) H)
        (mark_mono C hf_imp _ _ _)
      · intro i hi; rw [← add_assoc]; exact (mem_filter.mp hi).2
      · intro i hi hflag
        obtain ⟨hi', _⟩ := mem_filter.mp hi; obtain ⟨a, hx, he⟩ := step i hi
        simp only [Scheme.mark, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hflag
        obtain ⟨hb', hv'⟩ := hv hflag.1; have hj' := (hs i hi').1; rw [← add_assoc]
        rcases hflag.2 with ⟨test, eq'⟩ | ⟨_, test⟩
        · have ha : a = 1 := by omega
          rw [ha, pow_one] at hx; apply transport hx (A.odd _ (by omega))
          rcases test with hf | hz
          · exact hm₁ i hi' hf
          exact mark_zero A hb' hv' (by omega) ((hh i hi').trans hz)
        · apply smaller_mark A hb' hv' (by omega) hx; rw [hh i hi']; omega
      · intro i hi hne hflag
        obtain ⟨hi', _⟩ := mem_filter.mp hi; obtain ⟨a, hx, he⟩ := step i hi
        simp only [Scheme.mark, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hflag
        obtain ⟨hb', hv'⟩ := hv hflag.1; have hj' := (hs i hi').1; rw [← add_assoc]
        rcases hflag.2 with ⟨test, eq'⟩ | ⟨_, test⟩
        · have ha : a = 1 := by omega
          rw [ha, pow_one] at hx; apply transport hx (A.odd _ (by omega))
          rcases test with hf | hz
          · exact hm₂ i hi' hne hf
          exact mark_zero A hb' hv' (by omega) ((hh i hi').trans hz)
        · apply smaller_mark A hb' hv' (by omega) hx; rw [hh i hi']; omega
      · intro i hi l hl t ht
        obtain ⟨hi, ei⟩ := mem_filter.mp hi; obtain ⟨hl, el⟩ := mem_filter.mp hl
        rcases Nat.eq_or_lt_of_le ht with rfl | h'
        · rw [← add_assoc, ← add_assoc]; exact ei.trans el.symm
        exact eq i hi l hl _ (by omega)
      · exact paid_step
    · rw [if_neg ha₂, add_zero]
      by_cases ha₁ : C.allowed f₁ h (C.branches z j h) H = true
      · rw [if_pos ha₁]
        have hall_mod1 : ∀ i ∈ u, A.x i % 3 = 1 := by
          intro i hi; by_contra hne
          obtain ⟨hi', _⟩ := mem_filter.mp hi; obtain ⟨a, hx, he⟩ := step i hi
          have hj' := (hs i hi').1; apply ha₂
          rw [Scheme.allowed, Bool.and_eq_true]
          constructor
          · by_contra hbase; simp at hbase; obtain ⟨⟨on, test⟩, hlt⟩ := hbase
            have ha := restrict_jump A (hv on).1 (hv on).2 (by omega) hx (by
              by_cases hf : f₂ = true
              · exact Or.inr (hm₂ i hi' hne hf)
              exact Or.inl ((hh i hi').le.trans (test (by simpa using hf))))
            omega
          · rw [Bool.not_eq_true']; by_contra nope; rw [Bool.not_eq_false] at nope
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at nope
            exact smaller_exclude A (hv nope.1.1).1 (hv nope.1.1).2 (by omega) hx
              (by rw [hh i hi']; omega)
        apply walkSeed_ceil3_bound C A hv hb g u
          (fun i hi => hs i (mem_filter.mp hi).1) hall_mod1 k (j + 1) (by omega)
          H (b - C.fee z w j h H) m (C.mark f₁ h (C.branches z j h) H)
        · intro i hi; rw [← add_assoc]; exact (mem_filter.mp hi).2
        · intro i hi hflag
          obtain ⟨hi', _⟩ := mem_filter.mp hi; obtain ⟨a, hx, he⟩ := step i hi
          simp only [Scheme.mark, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hflag
          obtain ⟨hb', hv'⟩ := hv hflag.1; have hj' := (hs i hi').1; rw [← add_assoc]
          rcases hflag.2 with ⟨test, eq'⟩ | ⟨_, test⟩
          · have ha : a = 1 := by omega
            rw [ha, pow_one] at hx; apply transport hx (A.odd _ (by omega))
            rcases test with hf | hz
            · exact hm₁ i hi' hf
            exact mark_zero A hb' hv' (by omega) ((hh i hi').trans hz)
          · apply smaller_mark A hb' hv' (by omega) hx; rw [hh i hi']; omega
        · intro i hi l hl t ht
          obtain ⟨hi, ei⟩ := mem_filter.mp hi; obtain ⟨hl, el⟩ := mem_filter.mp hl
          rcases Nat.eq_or_lt_of_le ht with rfl | h'
          · rw [← add_assoc, ← add_assoc]; exact ei.trans el.symm
          exact eq i hi l hl _ (by omega)
        · exact paid_step
      · rw [if_neg ha₁]
        apply le_of_eq; apply sum_eq_zero; intro i hi
        obtain ⟨hi', _⟩ := mem_filter.mp hi; obtain ⟨a, hx, he⟩ := step i hi
        have hj' := (hs i hi').1; exfalso; apply ha₁
        rw [Scheme.allowed, Bool.and_eq_true]
        constructor
        · by_contra hbase; simp at hbase; obtain ⟨⟨on, test⟩, hlt⟩ := hbase
          have ha := restrict_jump A (hv on).1 (hv on).2 (by omega) hx (by
            by_cases hf : f₁ = true
            · exact Or.inr (hm₁ i hi' hf)
            exact Or.inl ((hh i hi').le.trans (test (by simpa using hf))))
          omega
        · rw [Bool.not_eq_true']; by_contra nope; rw [Bool.not_eq_false] at nope
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at nope
          exact smaller_exclude A (hv nope.1.1).1 (hv nope.1.1).2 (by omega) hx
            (by rw [hh i hi']; omega)

/-- Per-entry-height shortfall contribution incorporating `h = 0` predecessor exclusion and
    `h = 1` predecessor marking. -/
def deficitEntryTerm (C : Scheme) (B z w b h : ℕ) : ℕ :=
  let f := turns C.grid z C.len
  let wc := walkSeed (capCeil3 C.grid B z w f) C z w C.len
  let wf := walkSeed (capFloor3 C.grid B z w f) C z w C.len
  if h = 0 then
    if 2 * xUpper C.grid B w 0 < 3 * B then wc 0 false b else wc 0 false b + wf 0 false b
  else if h = 1 then
    if 2 * xUpper C.grid B w 1 < 6 * B then wc 1 false b + wf 1 true b else wc 1 false b + wf 1 false b
  else
    wc h false b + wf h false b

/-- Refined cell shortfall upper bound. -/
def deficitRefined (C : Scheme) (B z w t : ℕ) : ℕ :=
  if C.sieve && decide (2 * xUpper C.grid B w 1 < 6 * B) then
    sigma (deficitEntryTerm C B z w (t + C.tip)) C.cut
  else
    C.deficit B z w t

lemma cell_bound_refined (C : Scheme) {B z w : ℕ} (A : Path C.grid B)
    (hv : C.inputs B) (v : C.valid) (hb : 0 < B) (g : good C.grid C.len z w)
    (s : Finset ℕ) (hs : ∀ i ∈ s, inside A C.len z w i) (t : ℕ) (ht : t + C.tip ≤ C.top) :
    (∑ i ∈ s, (t + C.tip - C.paid A i C.len)) ≤ deficitRefined C B z w t := by
  unfold deficitRefined
  by_cases hcond : (C.sieve && decide (2 * xUpper C.grid B w 1 < 6 * B)) = true
  · simp only [if_pos hcond]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hsieve, hcut1⟩ := hcond
    obtain ⟨hb4, hvB⟩ := hv hsieve
    let u := s.filter fun i => A.h i < C.cut
    have he : (∑ i ∈ s, (t + C.tip - C.paid A i C.len)) =
        ∑ i ∈ u, (t + C.tip - C.paid A i C.len) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hu
      exact Nat.sub_eq_zero_of_le (ht.trans (C.saturated A v i (hs i hi).1
        (le_of_not_gt fun h => hu (mem_filter.mpr ⟨hi, h⟩))))
    rw [he, sigma_eq, ← sum_fiberwise_of_maps_to
      (show ∀ i ∈ u, A.h i ∈ range C.cut from fun _ hi => mem_range.mpr (mem_filter.mp hi).2)]
    apply sum_le_sum
    intro h _
    let uh := u.filter fun i => A.h i = h
    have huh_in : ∀ i ∈ uh, inside A C.len z w i :=
      fun i hi => hs i (mem_filter.mp (mem_filter.mp hi).1).1
    have huh_h : ∀ i ∈ uh, A.h (i + 0) = h :=
      fun _ hi => (mem_filter.mp hi).2
    have huh_eq : ∀ i ∈ uh, ∀ l ∈ uh, ∀ a ≤ 0, A.h (i + a) = A.h (l + a) := by
      intro i hi l hl a ha
      have : a = 0 := by omega
      subst a
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
    unfold deficitEntryTerm
    dsimp only
    split_ifs with he0 hcut0 he1
    · subst he0
      apply walkSeed_ceil3_bound C A hv hb g uh huh_in _ C.len 0 (Nat.zero_add _) 0
        (t + C.tip) (t + C.tip) false huh_h (by simp) huh_eq (by intros; omega)
      intro i hi
      have hin := huh_in i hi
      exact entry_exclude_mod3_two A hb4 hvB g.2.1 hcut0 (by have := hin.1; omega)
        hin.2.2 (huh_h i hi)
    · subst he0
      exact walk_split_bound C A hv hb g uh huh_in C.len 0 (Nat.zero_add _) 0
        (t + C.tip) (t + C.tip) false false (fun h => h) huh_h (by simp) (by simp)
        huh_eq (by intros; omega)
    · subst he1
      apply walk_split_bound C A hv hb g uh huh_in C.len 0 (Nat.zero_add _) 1
        (t + C.tip) (t + C.tip) false true (fun _ => rfl) huh_h (by simp) _
        huh_eq (by intros; omega)
      intro i hi hne _
      have hin := huh_in i hi
      exact entry_mark_mod3_two A hb4 hvB g.2.1 hcut1 (by have := hin.1; omega)
        hin.2.2 (huh_h i hi) hne
    · exact walk_split_bound C A hv hb g uh huh_in C.len 0 (Nat.zero_add _) h
        (t + C.tip) (t + C.tip) false false (fun h' => h') huh_h (by simp) (by simp)
        huh_eq (by intros; omega)
  · simp only [if_neg hcond]
    exact C.cell_bound A hv v hb g s hs t ht

def scoreRefined (C : Scheme) (B z w t : ℕ) : ℕ :=
  (w - z) * (t + C.tip) - deficitRefined C B z w t

lemma scoreRefined_le (C : Scheme) {B : ℕ} (A : Path C.grid B)
    (hv : C.inputs B) (v : C.valid) (hb : 0 < B) {z w t : ℕ}
    (g : good C.grid C.len z w) (ht : t + C.tip ≤ C.top) :
    scoreRefined C B z w t ≤ C.part A z w := by
  let s := (range C.grid.den).filter fun i => z ≤ A.r i ∧ A.r i < w
  have card : s.card = w - z := by
    have e : s.image A.r = Ico z w := by
      ext a
      rw [mem_image, mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
      intro ha
      have h : a ∈ (range C.grid.den).image A.r := by
        rw [A.perm]; exact mem_range.mpr (ha.2.trans_le g.2.1)
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact ⟨i, mem_filter.mpr ⟨hi, ha⟩, rfl⟩
    rw [← card_image_of_injOn (A.inj.mono (show ↑s ⊆ ↑(range C.grid.den) from
      fun i hi => (mem_filter.mp hi).1)), e, Nat.card_Ico]
  have bound := cell_bound_refined C A hv v hb g (s.filter fun i => i + C.len < C.grid.den)
    (fun i hi => ⟨(mem_filter.mp hi).2, (mem_filter.mp (mem_filter.mp hi).1).2⟩) t ht
  rw [sum_filter] at bound
  have ha (i) (_ : i ∈ s) : t + C.tip ≤ C.padded A i +
      (if i + C.len < C.grid.den then t + C.tip - C.paid A i C.len else 0) := by
    unfold Scheme.padded
    split <;> omega
  have he := sum_le_sum ha
  rw [sum_const, smul_eq_mul, card, sum_add_distrib] at he
  unfold scoreRefined Scheme.part
  unfold s at *
  omega

def checkRefined (C : Scheme) (B z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (w, t) :: cs =>
    if z < w && w ≤ C.grid.den && fits C.grid z w (C.len + 1) && t + C.tip ≤ C.top then
      scoreRefined C B z w t + checkRefined C B w cs
    else 0

lemma checkRefined_le (C : Scheme) {B : ℕ} (A : Path C.grid B)
    (hv : C.inputs B) (v : C.valid) (hb : 0 < B) (z : ℕ) (cs : List (ℕ × ℕ)) :
    checkRefined C B z cs ≤ C.part A z C.grid.den := by
  induction cs generalizing z with
  | nil => simp [checkRefined, Scheme.part]
  | cons row_hd cs ih =>
    rcases row_hd with ⟨w, t⟩
    rw [checkRefined]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hz, hw⟩, hf⟩, ht⟩ := h
      refine (Nat.add_le_add (scoreRefined_le C A hv v hb
        ⟨hz, hw, fun j hj => fits_spec C.grid hf j (by omega)⟩ ht) (ih w)).trans_eq ?_
      unfold Scheme.part
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split_ifs <;> omega
    exact Nat.zero_le _

lemma lowerRefined (C : Scheme) {B : ℕ} (A : Path C.grid B)
    (hv : C.inputs B) (v : C.valid) (hb : 0 < B) (cs : List (ℕ × ℕ)) :
    checkRefined C B 0 cs ≤ C.slots * (∑ i ∈ range C.grid.den, C.raw A i) +
      2 * C.len * C.top + (C.grid.den + C.len) * C.tip := by
  refine (checkRefined_le C A hv v hb 0 cs).trans (le_trans ?_ (C.upper A))
  exact sum_le_sum_of_subset (filter_subset _ _)

lemma holds_pkSeed (C : Scheme) (z w : ℕ) {seed : ℕ → ℕ}
    (hseed : ∀ h, seed h ≤ 256 * 2 ^ h) (ht : C.top < 8192)
    (k : ℕ) (hk : k ≤ C.len) (h b : ℕ) (m : Bool) (hb : b ≤ C.top) :
    Holds b (pkSeed seed C z w k h m) (walkSeed seed C z w k h m b) (2 ^ (h + (2 * k + 22))) := by
  induction k generalizing h b m with
  | zero =>
    rw [pkSeed, walkSeed]
    let a := seed h
    obtain ⟨l, u⟩ := ramp_bounds b ((hb.trans_lt ht).trans (by decide +kernel))
    refine ⟨a * ramp b, Nat.ModEq.refl _, ?_, ?_⟩
    · change b * a * D ^ b ≤ _
      rw [mul_comm b, mul_assoc, mul_left_comm D]
      exact Nat.mul_le_mul_left _ l
    rw [mul_left_comm D]
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul (hseed h) (show b + 1 ≤ 8192 by omega)).trans ?_
    rw [pow_add]
    norm_num
    omega
  | succ k ih =>
    let j := C.last - k
    let prev := pkSeed seed C z w k
    let fee := C.fee z w j h
    let N := C.branches z j h
    have he := Holds.sum N (term C z w j prev h m)
      (fun H => if C.allowed m h N H then
        walkSeed seed C z w k H (C.mark m h N H) (b - fee H) else 0)
      (fun H => 2 ^ (H + (2 * k + 22)))
      (b := b) (by
        intro H _
        unfold term
        dsimp only [N]
        split
        · exact Holds.delay (ih (by omega) H _ _ (by omega))
        exact ⟨0, by simp [Nat.ModEq]⟩)
    have hm : sigma (fun H => 2 ^ (H + (2 * k + 22))) N ≤ 2 ^ (h + (2 * (k + 1) + 22)) := by
      refine (geometric _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
      have : N ≤ h + 2 := (branch_bounds C z j h).2
      omega
    have hr := (row_mod C z w j prev h m).symm.of_dvd (pow_dvd_pow D hb)
    rw [pkSeed, walkSeed]
    split
    · rename_i e
      subst b
      exact ⟨0, by simp [Nat.ModEq, ramp]⟩
    · exact (he.weaken hm).changePoly hr

def polyEntryTerm (C : Scheme) (B z w h : ℕ) : ℕ :=
  let f := turns C.grid z C.len
  let pc := pkSeed (capCeil3 C.grid B z w f) C z w C.len
  let pf := pkSeed (capFloor3 C.grid B z w f) C z w C.len
  if h = 0 then
    if 2 * xUpper C.grid B w 0 < 3 * B then pc 0 false else pc 0 false + pf 0 false
  else if h = 1 then
    if 2 * xUpper C.grid B w 1 < 6 * B then pc 1 false + pf 1 true else pc 1 false + pf 1 false
  else
    pc h false + pf h false

def polyRefined (C : Scheme) (B z w : ℕ) : ℕ :=
  if C.sieve && decide (2 * xUpper C.grid B w 1 < 6 * B) then
    sigma (polyEntryTerm C B z w) C.cut
  else
    poly C B z w

/-- Packed 132-bit kernel evaluator for `deficitRefined`. -/
def shortRefined (C : Scheme) (B z w t : ℕ) : ℕ :=
  let b := t + C.tip
  ((polyRefined C B z w * ramp b) % D ^ b * D) >>> (bits * b)

lemma shortRefined_correct {C : Scheme} {B z w : ℕ}
    (hs : small C B z w) (ht : C.top < 8192) (hc : C.cut ≤ 20)
    (t : ℕ) (hb : t + C.tip ≤ C.top) :
    deficitRefined C B z w t ≤ shortRefined C B z w t := by
  unfold deficitRefined shortRefined polyRefined
  by_cases hcond : (C.sieve && decide (2 * xUpper C.grid B w 1 < 6 * B)) = true
  · simp only [if_pos hcond]
    have hceil : ∀ h, capCeil3 C.grid B z w (turns C.grid z C.len) h ≤ 256 * 2 ^ h :=
      fun h => (capCeil3_le_cap _ _ _ _ _ _).trans (cap_bound C hs h)
    have hfloor : ∀ h, capFloor3 C.grid B z w (turns C.grid z C.len) h ≤ 256 * 2 ^ h :=
      fun h => (capFloor3_le_cap _ _ _ _ _ _).trans (cap_bound C hs h)
    have hterm : ∀ h < C.cut, Holds (t + C.tip) (polyEntryTerm C B z w h)
        (deficitEntryTerm C B z w (t + C.tip) h) (2 ^ (h + (2 * C.len + 23))) := by
      intro h _
      unfold polyEntryTerm deficitEntryTerm
      dsimp only
      have hc_h := holds_pkSeed C z w hceil ht C.len le_rfl h (t + C.tip) false hb
      have hf_f := holds_pkSeed C z w hfloor ht C.len le_rfl h (t + C.tip) false hb
      have hf_t := holds_pkSeed C z w hfloor ht C.len le_rfl h (t + C.tip) true hb
      have hdouble : 2 ^ (h + (2 * C.len + 22)) + 2 ^ (h + (2 * C.len + 22)) =
          2 ^ (h + (2 * C.len + 23)) := by
        rw [show h + (2 * C.len + 23) = (h + (2 * C.len + 22)) + 1 by omega, pow_succ]
        omega
      have hsingle : 2 ^ (h + (2 * C.len + 22)) ≤ 2 ^ (h + (2 * C.len + 23)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      split_ifs with he0 h0cut he1 h1cut
      · subst he0; exact hc_h.weaken hsingle
      · subst he0; exact hdouble ▸ (hc_h.add hf_f)
      · subst he1; exact hdouble ▸ (hc_h.add hf_t)
      · subst he1; exact hdouble ▸ (hc_h.add hf_f)
      · exact hdouble ▸ (hc_h.add hf_f)
    have hsum := Holds.sum C.cut (polyEntryTerm C B z w)
      (deficitEntryTerm C B z w (t + C.tip))
      (fun h => 2 ^ (h + (2 * C.len + 23))) hterm
    apply hsum.extract
    refine lt_of_le_of_lt (geometric _ _) ?_
    have := C.len_le
    exact lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (show C.cut + (2 * C.len + 23) ≤ 131 by omega))
      (by decide +kernel : 2 ^ 131 < D)
  · simp only [if_neg hcond]
    exact short_correct hs ht hc t hb

def CoverRefined (C : Scheme) (B z n : ℕ) : Prop :=
  ∃ cs, n ≤ checkRefined C B z cs

lemma finishRefined {C : Scheme} {B z : ℕ} : CoverRefined C B z 0 :=
  ⟨[], Nat.zero_le _⟩

lemma joinRefined {C : Scheme} {B z w t cost rest n : ℕ}
    (e : shortRefined C B z w t = cost)
    (h : CoverRefined C B w rest)
    (test : (z < w && w ≤ C.grid.den && fits C.grid z w (C.len + 1) && t + C.tip ≤ C.top) = true ∧
      width C.grid B z w + 1 ≤ 128 * 2 ^ (turns C.grid z C.len + 1) ∧
      C.top < 8192 ∧ C.cut ≤ 20 ∧ n ≤ (w - z) * (t + C.tip) - cost + rest) :
    CoverRefined C B z n := by
  obtain ⟨cs, hc⟩ := h
  obtain ⟨ok, hs, hb, hcut, hn⟩ := test
  have ht := ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have hd := shortRefined_correct (C := C) hs hb hcut t ht.2
  rw [e] at hd
  refine ⟨(w, t) :: cs, ?_⟩
  rw [checkRefined, if_pos ok]
  unfold scoreRefined
  exact hn.trans (Nat.add_le_add (Nat.sub_le_sub_left hd _) hc)

lemma meanRefined {B n L need : ℕ} (C : Scheme) (cs : List (ℕ × ℕ)) (hB : 0 < B)
    (v : C.valid)
    (hcheck : need + 2 * C.len * C.top + (C.grid.den + C.len) * C.tip ≤ checkRefined C B 0 cs)
    (hv : C.inputs B) (hc : oddCount n L = C.grid.den)
    (hu : ∀ k, T₁^[k] n % 3 ≠ 0) (ha : 4 < B → ∀ k, ¬ ReachesOne (T₁^[k] n))
    (hs : corr n L < C.grid.d) (hg : ∀ k, B ≤ T₁^[k] n) :
    Grid.weight * (C.slots * C.S * total B n L + need) * (69314718 / 10 ^ 8) ≤
      (C.slots : ℝ) * C.S * C.grid.den / 2 := by
  obtain ⟨A, e⟩ := makePath C.grid hB hc hu ha hs hg
  have he := hcheck.trans (lowerRefined C A hv v hB cs)
  have hn : (need : ℝ) ≤ C.slots * ∑ i ∈ range C.grid.den, (C.raw A i : ℝ) := by
    exact_mod_cast (show need ≤ C.slots * ∑ i ∈ range C.grid.den, C.raw A i by omega)
  have hraw (i : ℕ) (_ : i ∈ range C.grid.den) :
      (C.raw A i : ℝ) ≤ C.S * loss C.grid (A.r i) (A.h i) := by
    apply Nat.floor_le
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))))
  have hh := hn.trans (mul_le_mul_of_nonneg_left (sum_le_sum hraw) (Nat.cast_nonneg C.slots))
  rw [← mul_sum] at hh
  have hw : (0 : ℝ) ≤ Grid.weight := by norm_num [Grid.weight]
  have hi := mul_le_mul_of_nonneg_left (sum_slots A hB)
    (show (0 : ℝ) ≤ C.slots * C.S from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [e]
  linarith only [hi, mul_le_mul_of_nonneg_left hh hw]

lemma excludeRefined {C : Scheme} {B n L t score need : ℕ}
    (hcover : CoverRefined C B 0 score) (hv : C.inputs B)
    (test : 0 < B ∧ C.valid ∧ need + 2 * C.len * C.top + (C.grid.den + C.len) * C.tip ≤ score)
    (spacing : t ≠ 1 → (C.grid.den : ℝ) < 3 * B * C.grid.d)
    (gap : (C.slots : ℝ) * C.S * C.grid.den / 2 <
      Grid.weight * (C.slots * C.S * (3 * B * C.grid.delta) + need) * (69314718 / 10 ^ 8))
    (hr : T₁^[L] n = n) (hg : ∀ k, B ≤ T₁^[k] n) (ht : 0 < t)
    (hl : L = t * C.grid.num) (hc : oddCount n L = t * C.grid.den) : False := by
  obtain ⟨cs, hcs⟩ := hcover
  obtain ⟨hb, v, ok⟩ := test
  have hn : 0 < n := hb.trans_le (hg 0)
  have hq := den_pos C.grid
  have hu := noThree n hr (by rw [hc]; exact Nat.mul_pos ht hq)
  have hp : 0 < L := by
    rw [hl]
    exact Nat.mul_pos ht (by cases C.grid <;> decide)
  have ha (hB : 4 < B) (i : ℕ) : ¬ ReachesOne (T₁^[i] n) := by
    intro he
    have hi : T₁^[L] (T₁^[i] n) = T₁^[i] n := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hr]
    have := mem_one_two_of_periodic_reachesOne hp hi he
    have := hg i
    omega
  have he : corr n L = t * C.grid.delta := by
    rw [← cycle_log_identity hn hr, hc, hl, Row.delta]
    push_cast
    ring
  have contradict {x k : ℕ} (hx : 0 < x) (hk : oddCount x k = C.grid.den)
      (hu' : ∀ j, T₁^[j] x % 3 ≠ 0) (ha' : 4 < B → ∀ j, ¬ ReachesOne (T₁^[j] x))
      (hs : corr x k < C.grid.d) (hg' : ∀ j, B ≤ T₁^[j] x) :
      corr x k < C.grid.delta := by
    have upper := meanRefined C cs hb v (ok.trans hcs) hv hk hu' ha' hs hg'
    by_contra! h
    have low := (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3 * B by positivity)).trans
      (corr_le_total hx)
    have hw : 0 ≤ Grid.weight := by norm_num [Grid.weight]
    exact gap.not_ge (le_trans (by gcongr) upper)
  by_cases single : t = 1
  · subst t
    rw [Nat.cast_one, one_mul] at he
    rw [one_mul] at hc
    exact he.not_lt (contradict hn hc hu ha (he.trans_lt (tiny _).2.1) hg)
  specialize spacing single
  apply he.not_lt
  apply blocks hq _ ht L hc
  intro i k hk
  have hg' (j : ℕ) : B ≤ T₁^[j] (T₁^[i] n) := by rw [← Function.iterate_add_apply]; exact hg _
  have hu' (j : ℕ) : T₁^[j] (T₁^[i] n) % 3 ≠ 0 := by rw [← Function.iterate_add_apply]; exact hu _
  have ha' (hB : 4 < B) (j : ℕ) : ¬ ReachesOne (T₁^[j] (T₁^[i] n)) := by
    rw [← Function.iterate_add_apply]; exact ha hB _
  have hs : corr (T₁^[i] n) k < C.grid.d := by
    have hy := (corr_bounds hb hg' (hk.symm ▸ hq : 0 < oddCount (T₁^[i] n) k)).2
    rw [hk] at hy
    exact lt_of_mul_lt_mul_left (hy.trans spacing) (by positivity)
  exact contradict (iterate_T₁_pos hn i) hk hu' ha' hs hg'

/-! ### Kernel Certificates for Row A (`L_A = 2151`) and Row B (`L_B = 25505`) -/

section RefinedCellCovers

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem cellARefined41 :
    shortRefined (schemeRefined .a) levelA_refined 70648708572 72057431991 6962 = 709061143769 := by
  decide +kernel

private theorem cellARefined40 :
    shortRefined (schemeRefined .a) levelA_refined 69239985153 70648708572 6956 = 708860105314 := by
  decide +kernel

private theorem cellARefined39 :
    shortRefined (schemeRefined .a) levelA_refined 67831261734 69239985153 6949 = 707918895956 := by
  decide +kernel

private theorem cellARefined38 :
    shortRefined (schemeRefined .a) levelA_refined 65230890664 67831261734 6907 = 1302408799396 := by
  decide +kernel

private theorem cellARefined37 :
    shortRefined (schemeRefined .a) levelA_refined 63822167245 65230890664 6964 = 709995425516 := by
  decide +kernel

private theorem cellARefined36 :
    shortRefined (schemeRefined .a) levelA_refined 62413443826 63822167245 6958 = 709605358077 := by
  decide +kernel

private theorem cellARefined35 :
    shortRefined (schemeRefined .a) levelA_refined 59813072756 62413443826 6959 = 1309416820441 := by
  decide +kernel

private theorem cellARefined34 :
    shortRefined (schemeRefined .a) levelA_refined 58404349337 59813072756 6976 = 709442154246 := by
  decide +kernel

private theorem cellARefined33 :
    shortRefined (schemeRefined .a) levelA_refined 56995625918 58404349337 6969 = 708003452085 := by
  decide +kernel

private theorem cellARefined32 :
    shortRefined (schemeRefined .a) levelA_refined 55586902499 56995625918 6963 = 707587127097 := by
  decide +kernel

private theorem cellARefined31 :
    shortRefined (schemeRefined .a) levelA_refined 52986531429 55586902499 6952 = 1313664010882 := by
  decide +kernel

private theorem cellARefined30 :
    shortRefined (schemeRefined .a) levelA_refined 51577808010 52986531429 6935 = 710590716212 := by
  decide +kernel

private theorem cellARefined29 :
    shortRefined (schemeRefined .a) levelA_refined 50169084591 51577808010 6957 = 713620102806 := by
  decide +kernel

private theorem cellARefined28 :
    shortRefined (schemeRefined .a) levelA_refined 47568713521 50169084591 6992 = 1318749913533 := by
  decide +kernel

private theorem cellARefined27 :
    shortRefined (schemeRefined .a) levelA_refined 46159990102 47568713521 6996 = 713714641267 := by
  decide +kernel

private theorem cellARefined26 :
    shortRefined (schemeRefined .a) levelA_refined 44751266683 46159990102 6989 = 712572516513 := by
  decide +kernel

private theorem cellARefined25 :
    shortRefined (schemeRefined .a) levelA_refined 43342543264 44751266683 6982 = 711396967839 := by
  decide +kernel

private theorem cellARefined24 :
    shortRefined (schemeRefined .a) levelA_refined 40742172194 43342543264 6905 = 1327047051590 := by
  decide +kernel

private theorem cellARefined23 :
    shortRefined (schemeRefined .a) levelA_refined 39333448775 40742172194 7004 = 721795185331 := by
  decide +kernel

private theorem cellARefined22 :
    shortRefined (schemeRefined .a) levelA_refined 37924725356 39333448775 6994 = 720701618988 := by
  decide +kernel

private theorem cellARefined21 :
    shortRefined (schemeRefined .a) levelA_refined 35324354286 37924725356 7138 = 1317440857869 := by
  decide +kernel

private theorem cellARefined20 :
    shortRefined (schemeRefined .a) levelA_refined 33915630867 35324354286 7023 = 723437206309 := by
  decide +kernel

private theorem cellARefined19 :
    shortRefined (schemeRefined .a) levelA_refined 32506907448 33915630867 7014 = 723062550674 := by
  decide +kernel

private theorem cellARefined18 :
    shortRefined (schemeRefined .a) levelA_refined 29906536378 32506907448 7197 = 1325803301375 := by
  decide +kernel

private theorem cellARefined17 :
    shortRefined (schemeRefined .a) levelA_refined 28497812959 29906536378 7031 = 719114760160 := by
  decide +kernel

private theorem cellARefined16 :
    shortRefined (schemeRefined .a) levelA_refined 27089089540 28497812959 7022 = 717751539726 := by
  decide +kernel

private theorem cellARefined15 :
    shortRefined (schemeRefined .a) levelA_refined 25680366121 27089089540 7014 = 718027076389 := by
  decide +kernel

private theorem cellARefined14 :
    shortRefined (schemeRefined .a) levelA_refined 23079995051 25680366121 7133 = 1317526530858 := by
  decide +kernel

private theorem cellARefined13 :
    shortRefined (schemeRefined .a) levelA_refined 21671271632 23079995051 7037 = 720775788819 := by
  decide +kernel

private theorem cellARefined12 :
    shortRefined (schemeRefined .a) levelA_refined 20262548213 21671271632 7032 = 721565703663 := by
  decide +kernel

private theorem cellARefined11 :
    shortRefined (schemeRefined .a) levelA_refined 17662177143 20262548213 7186 = 1325551795606 := by
  decide +kernel

private theorem cellARefined10 :
    shortRefined (schemeRefined .a) levelA_refined 16253453724 17662177143 7072 = 722283759280 := by
  decide +kernel

private theorem cellARefined9 :
    shortRefined (schemeRefined .a) levelA_refined 14844730305 16253453724 7063 = 720844416910 := by
  decide +kernel

private theorem cellARefined8 :
    shortRefined (schemeRefined .a) levelA_refined 13436006886 14844730305 7055 = 720776779931 := by
  decide +kernel

private theorem cellARefined7 :
    shortRefined (schemeRefined .a) levelA_refined 10835635816 13436006886 7181 = 1334542650989 := by
  decide +kernel

private theorem cellARefined6 :
    shortRefined (schemeRefined .a) levelA_refined 9426912397 10835635816 7023 = 723394933439 := by
  decide +kernel

private theorem cellARefined5 :
    shortRefined (schemeRefined .a) levelA_refined 8018188978 9426912397 7091 = 734313811839 := by
  decide +kernel

private theorem cellARefined4 :
    shortRefined (schemeRefined .a) levelA_refined 5417817908 8018188978 7215 = 1338461664252 := by
  decide +kernel

private theorem cellARefined3 :
    shortRefined (schemeRefined .a) levelA_refined 4009094489 5417817908 7125 = 735088271301 := by
  decide +kernel

private theorem cellARefined2 :
    shortRefined (schemeRefined .a) levelA_refined 2600371070 4009094489 7115 = 733661762124 := by
  decide +kernel

private theorem cellARefined1 :
    shortRefined (schemeRefined .a) levelA_refined 1191647651 2600371070 7105 = 732368034096 := by
  decide +kernel

private theorem cellARefined0 :
    shortRefined (schemeRefined .a) levelA_refined 0 1191647651 7088 = 624140156857 := by
  decide +kernel

private lemma coverARefined41 :
    CoverRefined (schemeRefined .a) levelA_refined 70648708572 9995828117212 :=
  joinRefined cellARefined41 finishRefined (by decide +kernel)

private lemma coverARefined40 :
    CoverRefined (schemeRefined .a) levelA_refined 69239985153 19983404932365 :=
  joinRefined cellARefined40 coverARefined41 (by decide +kernel)

private lemma coverARefined39 :
    CoverRefined (schemeRefined .a) levelA_refined 67831261734 29962061892943 :=
  joinRefined cellARefined39 coverARefined40 (by decide +kernel)

private lemma coverARefined38 :
    CoverRefined (schemeRefined .a) levelA_refined 65230890664 48276852445627 :=
  joinRefined cellARefined38 coverARefined39 (by decide +kernel)

private lemma coverARefined37 :
    CoverRefined (schemeRefined .a) levelA_refined 63822167245 58274563727930 :=
  joinRefined cellARefined37 coverARefined38 (by decide +kernel)

private lemma coverARefined36 :
    CoverRefined (schemeRefined .a) levelA_refined 62413443826 68264212737158 :=
  joinRefined cellARefined36 coverARefined37 (by decide +kernel)

private lemma coverARefined35 :
    CoverRefined (schemeRefined .a) levelA_refined 59813072756 86707214564437 :=
  joinRefined cellARefined35 coverARefined36 (by decide +kernel)

private lemma coverARefined34 :
    CoverRefined (schemeRefined .a) levelA_refined 58404349337 96722383799038 :=
  joinRefined cellARefined34 coverARefined35 (by decide +kernel)

private lemma coverARefined33 :
    CoverRefined (schemeRefined .a) levelA_refined 56995625918 106729130671867 :=
  joinRefined cellARefined33 coverARefined34 (by decide +kernel)

private lemma coverARefined32 :
    CoverRefined (schemeRefined .a) levelA_refined 55586902499 116727841529170 :=
  joinRefined cellARefined32 coverARefined33 (by decide +kernel)

private lemma coverARefined31 :
    CoverRefined (schemeRefined .a) levelA_refined 52986531429 135148393568518 :=
  joinRefined cellARefined31 coverARefined32 (by decide +kernel)

private lemma coverARefined30 :
    CoverRefined (schemeRefined .a) levelA_refined 51577808010 145104656580974 :=
  joinRefined cellARefined30 coverARefined31 (by decide +kernel)

private lemma coverARefined29 :
    CoverRefined (schemeRefined .a) levelA_refined 50169084591 155088882122054 :=
  joinRefined cellARefined29 coverARefined30 (by decide +kernel)

private lemma coverARefined28 :
    CoverRefined (schemeRefined .a) levelA_refined 47568713521 173608363101551 :=
  joinRefined cellARefined28 coverARefined29 (by decide +kernel)

private lemma coverARefined27 :
    CoverRefined (schemeRefined .a) levelA_refined 46159990102 183647434317511 :=
  joinRefined cellARefined27 coverARefined28 (by decide +kernel)

private lemma coverARefined26 :
    CoverRefined (schemeRefined .a) levelA_refined 44751266683 193677786594292 :=
  joinRefined cellARefined26 coverARefined27 (by decide +kernel)

private lemma coverARefined25 :
    CoverRefined (schemeRefined .a) levelA_refined 43342543264 203699453355814 :=
  joinRefined cellARefined25 coverARefined26 (by decide +kernel)

private lemma coverARefined24 :
    CoverRefined (schemeRefined .a) levelA_refined 40742172194 221984404914164 :=
  joinRefined cellARefined24 coverARefined25 (by decide +kernel)

private lemma coverARefined23 :
    CoverRefined (schemeRefined .a) levelA_refined 39333448775 232026665373412 :=
  joinRefined cellARefined23 coverARefined24 (by decide +kernel)

private lemma coverARefined22 :
    CoverRefined (schemeRefined .a) levelA_refined 37924725356 242055932164813 :=
  joinRefined cellARefined22 coverARefined23 (by decide +kernel)

private lemma coverARefined21 :
    CoverRefined (schemeRefined .a) levelA_refined 35324354286 260956376376194 :=
  joinRefined cellARefined21 coverARefined22 (by decide +kernel)

private lemma coverARefined20 :
    CoverRefined (schemeRefined .a) levelA_refined 33915630867 271023760559425 :=
  joinRefined cellARefined20 coverARefined21 (by decide +kernel)

private lemma coverARefined19 :
    CoverRefined (schemeRefined .a) levelA_refined 32506907448 281078840887520 :=
  joinRefined cellARefined19 coverARefined20 (by decide +kernel)

private lemma coverARefined18 :
    CoverRefined (schemeRefined .a) levelA_refined 29906536378 300124344548525 :=
  joinRefined cellARefined18 coverARefined19 (by decide +kernel)

private lemma coverARefined17 :
    CoverRefined (schemeRefined .a) levelA_refined 28497812959 310207320965257 :=
  joinRefined cellARefined17 coverARefined18 (by decide +kernel)

private lemma coverARefined16 :
    CoverRefined (schemeRefined .a) levelA_refined 27089089540 320278982091652 :=
  joinRefined cellARefined16 coverARefined17 (by decide +kernel)

private lemma coverARefined15 :
    CoverRefined (schemeRefined .a) levelA_refined 25680366121 330339097894032 :=
  joinRefined cellARefined15 coverARefined16 (by decide +kernel)

private lemma coverARefined14 :
    CoverRefined (schemeRefined .a) levelA_refined 23079995051 349226454577074 :=
  joinRefined cellARefined14 coverARefined15 (by decide +kernel)

private lemma coverARefined13 :
    CoverRefined (schemeRefined .a) levelA_refined 21671271632 359316222305661 :=
  joinRefined cellARefined13 coverARefined14 (by decide +kernel)

private lemma coverARefined12 :
    CoverRefined (schemeRefined .a) levelA_refined 20262548213 369398156502309 :=
  joinRefined cellARefined12 coverARefined13 (by decide +kernel)

private lemma coverARefined11 :
    CoverRefined (schemeRefined .a) levelA_refined 17662177143 388415307587313 :=
  joinRefined cellARefined11 coverARefined12 (by decide +kernel)

private lemma coverARefined10 :
    CoverRefined (schemeRefined .a) levelA_refined 16253453724 398552872665104 :=
  joinRefined cellARefined10 coverARefined11 (by decide +kernel)

private lemma coverARefined9 :
    CoverRefined (schemeRefined .a) levelA_refined 14844730305 408679198574494 :=
  joinRefined cellARefined9 coverARefined10 (by decide +kernel)

private lemma coverARefined8 :
    CoverRefined (schemeRefined .a) levelA_refined 13436006886 418794322333511 :=
  joinRefined cellARefined8 coverARefined9 (by decide +kernel)

private lemma coverARefined7 :
    CoverRefined (schemeRefined .a) levelA_refined 10835635816 437789480707782 :=
  joinRefined cellARefined7 coverARefined8 (by decide +kernel)

private lemma coverARefined6 :
    CoverRefined (schemeRefined .a) levelA_refined 9426912397 447856907163883 :=
  joinRefined cellARefined6 coverARefined7 (by decide +kernel)

private lemma coverARefined5 :
    CoverRefined (schemeRefined .a) levelA_refined 8018188978 458009207934076 :=
  joinRefined cellARefined5 coverARefined6 (by decide +kernel)

private lemma coverARefined4 :
    CoverRefined (schemeRefined .a) levelA_refined 5417817908 477088859911464 :=
  joinRefined cellARefined4 coverARefined5 (by decide +kernel)

private lemma coverARefined3 :
    CoverRefined (schemeRefined .a) levelA_refined 4009094489 487288282818441 :=
  joinRefined cellARefined3 coverARefined4 (by decide +kernel)

private lemma coverARefined2 :
    CoverRefined (schemeRefined .a) levelA_refined 2600371070 497475045000405 :=
  joinRefined cellARefined2 coverARefined3 (by decide +kernel)

private lemma coverARefined1 :
    CoverRefined (schemeRefined .a) levelA_refined 1191647651 507649013676207 :=
  joinRefined cellARefined1 coverARefined2 (by decide +kernel)

private lemma coverARefined0 :
    CoverRefined (schemeRefined .a) levelA_refined 0 516230351623325 :=
  joinRefined cellARefined0 coverARefined1 (by decide +kernel)

private theorem cellBRefined44 :
    shortRefined (schemeRefined .b) levelB_refined 134839370836 137528045312 7059 = 1330052106464 := by
  decide +kernel

private theorem cellBRefined43 :
    shortRefined (schemeRefined .b) levelB_refined 132150696360 134839370836 7058 = 1329779915600 := by
  decide +kernel

private theorem cellBRefined42 :
    shortRefined (schemeRefined .b) levelB_refined 129462021884 132150696360 7057 = 1329393827092 := by
  decide +kernel

private theorem cellBRefined41 :
    shortRefined (schemeRefined .b) levelB_refined 124498981425 129462021884 7247 = 2459592484932 := by
  decide +kernel

private theorem cellBRefined40 :
    shortRefined (schemeRefined .b) levelB_refined 121810306949 124498981425 7122 = 1337064559639 := by
  decide +kernel

private theorem cellBRefined39 :
    shortRefined (schemeRefined .b) levelB_refined 119121632473 121810306949 7121 = 1338241632516 := by
  decide +kernel

private theorem cellBRefined38 :
    shortRefined (schemeRefined .b) levelB_refined 116432957997 119121632473 7119 = 1338274427949 := by
  decide +kernel

private theorem cellBRefined37 :
    shortRefined (schemeRefined .b) levelB_refined 114158592014 116432957997 6916 = 1130874998355 := by
  decide +kernel

private theorem cellBRefined36 :
    shortRefined (schemeRefined .b) levelB_refined 111469917538 114158592014 6940 = 1331338035145 := by
  decide +kernel

private theorem cellBRefined35 :
    shortRefined (schemeRefined .b) levelB_refined 108781243062 111469917538 6937 = 1329594783718 := by
  decide +kernel

private theorem cellBRefined34 :
    shortRefined (schemeRefined .b) levelB_refined 106092568586 108781243062 6934 = 1328485372620 := by
  decide +kernel

private theorem cellBRefined33 :
    shortRefined (schemeRefined .b) levelB_refined 101129528127 106092568586 7044 = 2459041216226 := by
  decide +kernel

private theorem cellBRefined32 :
    shortRefined (schemeRefined .b) levelB_refined 98440853651 101129528127 6980 = 1336714881620 := by
  decide +kernel

private theorem cellBRefined31 :
    shortRefined (schemeRefined .b) levelB_refined 95752179175 98440853651 6977 = 1335576880185 := by
  decide +kernel

private theorem cellBRefined30 :
    shortRefined (schemeRefined .b) levelB_refined 90789138716 95752179175 7116 = 2477407445582 := by
  decide +kernel

private theorem cellBRefined29 :
    shortRefined (schemeRefined .b) levelB_refined 88100464240 90789138716 7038 = 1344002723331 := by
  decide +kernel

private theorem cellBRefined28 :
    shortRefined (schemeRefined .b) levelB_refined 85411789764 88100464240 7035 = 1343809230989 := by
  decide +kernel

private theorem cellBRefined27 :
    shortRefined (schemeRefined .b) levelB_refined 82723115288 85411789764 7031 = 1341935641746 := by
  decide +kernel

private theorem cellBRefined26 :
    shortRefined (schemeRefined .b) levelB_refined 77760074829 82723115288 7287 = 2513604691384 := by
  decide +kernel

private theorem cellBRefined25 :
    shortRefined (schemeRefined .b) levelB_refined 75071400353 77760074829 7128 = 1368210407415 := by
  decide +kernel

private theorem cellBRefined24 :
    shortRefined (schemeRefined .b) levelB_refined 72382725877 75071400353 7122 = 1366464486131 := by
  decide +kernel

private theorem cellBRefined23 :
    shortRefined (schemeRefined .b) levelB_refined 67419685418 72382725877 7405 = 2546442806620 := by
  decide +kernel

private theorem cellBRefined22 :
    shortRefined (schemeRefined .b) levelB_refined 64731010942 67419685418 7187 = 1377395753951 := by
  decide +kernel

private theorem cellBRefined21 :
    shortRefined (schemeRefined .b) levelB_refined 62042336466 64731010942 7181 = 1377133340556 := by
  decide +kernel

private theorem cellBRefined20 :
    shortRefined (schemeRefined .b) levelB_refined 59353661990 62042336466 7174 = 1373941005708 := by
  decide +kernel

private theorem cellBRefined19 :
    shortRefined (schemeRefined .b) levelB_refined 57079296007 59353661990 7021 = 1154570265787 := by
  decide +kernel

private theorem cellBRefined18 :
    shortRefined (schemeRefined .b) levelB_refined 54390621531 57079296007 7092 = 1357413065665 := by
  decide +kernel

private theorem cellBRefined17 :
    shortRefined (schemeRefined .b) levelB_refined 51701947055 54390621531 7088 = 1356289441445 := by
  decide +kernel

private theorem cellBRefined16 :
    shortRefined (schemeRefined .b) levelB_refined 49013272579 51701947055 7084 = 1355272046560 := by
  decide +kernel

private theorem cellBRefined15 :
    shortRefined (schemeRefined .b) levelB_refined 44050232120 49013272579 7324 = 2511792630454 := by
  decide +kernel

private theorem cellBRefined14 :
    shortRefined (schemeRefined .b) levelB_refined 41361557644 44050232120 7138 = 1364556498779 := by
  decide +kernel

private theorem cellBRefined13 :
    shortRefined (schemeRefined .b) levelB_refined 38672883168 41361557644 7134 = 1363953690771 := by
  decide +kernel

private theorem cellBRefined12 :
    shortRefined (schemeRefined .b) levelB_refined 35984208692 38672883168 7128 = 1361030001990 := by
  decide +kernel

private theorem cellBRefined11 :
    shortRefined (schemeRefined .b) levelB_refined 33709842709 35984208692 7136 = 1164068147294 := by
  decide +kernel

private theorem cellBRefined10 :
    shortRefined (schemeRefined .b) levelB_refined 31021168233 33709842709 7191 = 1375808661619 := by
  decide +kernel

private theorem cellBRefined9 :
    shortRefined (schemeRefined .b) levelB_refined 28332493757 31021168233 7184 = 1373885778461 := by
  decide +kernel

private theorem cellBRefined8 :
    shortRefined (schemeRefined .b) levelB_refined 25643819281 28332493757 7177 = 1372890976279 := by
  decide +kernel

private theorem cellBRefined7 :
    shortRefined (schemeRefined .b) levelB_refined 20680778822 25643819281 7409 = 2552316073489 := by
  decide +kernel

private theorem cellBRefined6 :
    shortRefined (schemeRefined .b) levelB_refined 17992104346 20680778822 7215 = 1385376270030 := by
  decide +kernel

private theorem cellBRefined5 :
    shortRefined (schemeRefined .b) levelB_refined 15303429870 17992104346 7207 = 1383200913111 := by
  decide +kernel

private theorem cellBRefined4 :
    shortRefined (schemeRefined .b) levelB_refined 10340389411 15303429870 7472 = 2569109663239 := by
  decide +kernel

private theorem cellBRefined3 :
    shortRefined (schemeRefined .b) levelB_refined 7651714935 10340389411 7271 = 1392963206907 := by
  decide +kernel

private theorem cellBRefined2 :
    shortRefined (schemeRefined .b) levelB_refined 4963040459 7651714935 7263 = 1392438620213 := by
  decide +kernel

private theorem cellBRefined1 :
    shortRefined (schemeRefined .b) levelB_refined 2274365983 4963040459 7255 = 1390798310725 := by
  decide +kernel

private theorem cellBRefined0 :
    shortRefined (schemeRefined .b) levelB_refined 0 2274365983 7114 = 1166452417092 := by
  decide +kernel

private lemma coverBRefined44 :
    CoverRefined (schemeRefined .b) levelB_refined 134839370836 19361986660832 :=
  joinRefined cellBRefined44 finishRefined (by decide +kernel)

private lemma coverBRefined43 :
    CoverRefined (schemeRefined .b) levelB_refined 132150696360 38721556838052 :=
  joinRefined cellBRefined43 coverBRefined44 (by decide +kernel)

private lemma coverBRefined42 :
    CoverRefined (schemeRefined .b) levelB_refined 129462021884 58078824429304 :=
  joinRefined cellBRefined42 coverBRefined43 (by decide +kernel)

private lemma coverBRefined41 :
    CoverRefined (schemeRefined .b) levelB_refined 124498981425 94747842923128 :=
  joinRefined cellBRefined41 coverBRefined42 (by decide +kernel)

private lemma coverBRefined40 :
    CoverRefined (schemeRefined .b) levelB_refined 121810306949 114272203622773 :=
  joinRefined cellBRefined40 coverBRefined41 (by decide +kernel)

private lemma coverBRefined39 :
    CoverRefined (schemeRefined .b) levelB_refined 119121632473 133792698575065 :=
  joinRefined cellBRefined39 coverBRefined40 (by decide +kernel)

private lemma coverBRefined38 :
    CoverRefined (schemeRefined .b) levelB_refined 116432957997 153307783382972 :=
  joinRefined cellBRefined38 coverBRefined39 (by decide +kernel)

private lemma coverBRefined37 :
    CoverRefined (schemeRefined .b) levelB_refined 114158592014 169355194654216 :=
  joinRefined cellBRefined37 coverBRefined38 (by decide +kernel)

private lemma coverBRefined36 :
    CoverRefined (schemeRefined .b) levelB_refined 111469917538 188395943123723 :=
  joinRefined cellBRefined36 coverBRefined37 (by decide +kernel)

private lemma coverBRefined35 :
    CoverRefined (schemeRefined .b) levelB_refined 108781243062 207430368821229 :=
  joinRefined cellBRefined35 coverBRefined36 (by decide +kernel)

private lemma coverBRefined34 :
    CoverRefined (schemeRefined .b) levelB_refined 106092568586 226457837906405 :=
  joinRefined cellBRefined34 coverBRefined35 (by decide +kernel)

private lemma coverBRefined33 :
    CoverRefined (schemeRefined .b) levelB_refined 101129528127 262119910455758 :=
  joinRefined cellBRefined33 coverBRefined34 (by decide +kernel)

private lemma coverBRefined32 :
    CoverRefined (schemeRefined .b) levelB_refined 98440853651 281262829057830 :=
  joinRefined cellBRefined32 coverBRefined33 (by decide +kernel)

private lemma coverBRefined31 :
    CoverRefined (schemeRefined .b) levelB_refined 95752179175 300398819637909 :=
  joinRefined cellBRefined31 coverBRefined32 (by decide +kernel)

private lemma coverBRefined30 :
    CoverRefined (schemeRefined .b) levelB_refined 90789138716 336399864870954 :=
  joinRefined cellBRefined30 coverBRefined31 (by decide +kernel)

private lemma coverBRefined29 :
    CoverRefined (schemeRefined .b) levelB_refined 88100464240 355691438750923 :=
  joinRefined cellBRefined29 coverBRefined30 (by decide +kernel)

private lemma coverBRefined28 :
    CoverRefined (schemeRefined .b) levelB_refined 85411789764 374975140099806 :=
  joinRefined cellBRefined28 coverBRefined29 (by decide +kernel)

private lemma coverBRefined27 :
    CoverRefined (schemeRefined .b) levelB_refined 82723115288 394249960340028 :=
  joinRefined cellBRefined27 coverBRefined28 (by decide +kernel)

private lemma coverBRefined26 :
    CoverRefined (schemeRefined .b) levelB_refined 77760074829 431063488245760 :=
  joinRefined cellBRefined26 coverBRefined27 (by decide +kernel)

private lemma coverBRefined25 :
    CoverRefined (schemeRefined .b) levelB_refined 75071400353 450572835144485 :=
  joinRefined cellBRefined25 coverBRefined26 (by decide +kernel)

private lemma coverBRefined24 :
    CoverRefined (schemeRefined .b) levelB_refined 72382725877 470067795917638 :=
  joinRefined cellBRefined24 coverBRefined25 (by decide +kernel)

private lemma coverBRefined23 :
    CoverRefined (schemeRefined .b) levelB_refined 67419685418 507434124482296 :=
  joinRefined cellBRefined23 coverBRefined24 (by decide +kernel)

private lemma coverBRefined22 :
    CoverRefined (schemeRefined .b) levelB_refined 64731010942 527092917828569 :=
  joinRefined cellBRefined22 coverBRefined23 (by decide +kernel)

private lemma coverBRefined21 :
    CoverRefined (schemeRefined .b) levelB_refined 62042336466 546735841541381 :=
  joinRefined cellBRefined21 coverBRefined22 (by decide +kernel)

private lemma coverBRefined20 :
    CoverRefined (schemeRefined .b) levelB_refined 59353661990 566363136867709 :=
  joinRefined cellBRefined20 coverBRefined21 (by decide +kernel)

private lemma coverBRefined19 :
    CoverRefined (schemeRefined .b) levelB_refined 57079296007 582625661299736 :=
  joinRefined cellBRefined19 coverBRefined20 (by decide +kernel)

private lemma coverBRefined18 :
    CoverRefined (schemeRefined .b) levelB_refined 54390621531 602049013259075 :=
  joinRefined cellBRefined18 coverBRefined19 (by decide +kernel)

private lemma coverBRefined17 :
    CoverRefined (schemeRefined .b) levelB_refined 51701947055 621462734144730 :=
  joinRefined cellBRefined17 coverBRefined18 (by decide +kernel)

private lemma coverBRefined16 :
    CoverRefined (schemeRefined .b) levelB_refined 49013272579 640866717727366 :=
  joinRefined cellBRefined16 coverBRefined17 (by decide +kernel)

private lemma coverBRefined15 :
    CoverRefined (schemeRefined .b) levelB_refined 44050232120 677865690191011 :=
  joinRefined cellBRefined15 coverBRefined16 (by decide +kernel)

private lemma coverBRefined14 :
    CoverRefined (schemeRefined .b) levelB_refined 41361557644 697405577743132 :=
  joinRefined cellBRefined14 coverBRefined15 (by decide +kernel)

private lemma coverBRefined13 :
    CoverRefined (schemeRefined .b) levelB_refined 38672883168 716935313405357 :=
  joinRefined cellBRefined13 coverBRefined14 (by decide +kernel)

private lemma coverBRefined12 :
    CoverRefined (schemeRefined .b) levelB_refined 35984208692 736451840709507 :=
  joinRefined cellBRefined12 coverBRefined13 (by decide +kernel)

private lemma coverBRefined11 :
    CoverRefined (schemeRefined .b) levelB_refined 33709842709 752966419348072 :=
  joinRefined cellBRefined11 coverBRefined12 (by decide +kernel)

private lemma coverBRefined10 :
    CoverRefined (schemeRefined .b) levelB_refined 31021168233 772637554484581 :=
  joinRefined cellBRefined10 coverBRefined11 (by decide +kernel)

private lemma coverBRefined9 :
    CoverRefined (schemeRefined .b) levelB_refined 28332493757 792291791782916 :=
  joinRefined cellBRefined9 coverBRefined10 (by decide +kernel)

private lemma coverBRefined8 :
    CoverRefined (schemeRefined .b) levelB_refined 25643819281 811928203162101 :=
  joinRefined cellBRefined8 coverBRefined9 (by decide +kernel)

private lemma coverBRefined7 :
    CoverRefined (schemeRefined .b) levelB_refined 20680778822 849308510621726 :=
  joinRefined cellBRefined7 coverBRefined8 (by decide +kernel)

private lemma coverBRefined6 :
    CoverRefined (schemeRefined .b) levelB_refined 17992104346 869034606337248 :=
  joinRefined cellBRefined6 coverBRefined7 (by decide +kernel)

private lemma coverBRefined5 :
    CoverRefined (schemeRefined .b) levelB_refined 15303429870 888741368013881 :=
  joinRefined cellBRefined5 coverBRefined6 (by decide +kernel)

private lemma coverBRefined4 :
    CoverRefined (schemeRefined .b) levelB_refined 10340389411 926417553432673 :=
  joinRefined cellBRefined4 coverBRefined5 (by decide +kernel)

private lemma coverBRefined3 :
    CoverRefined (schemeRefined .b) levelB_refined 7651714935 946286627981974 :=
  joinRefined cellBRefined3 coverBRefined4 (by decide +kernel)

private lemma coverBRefined2 :
    CoverRefined (schemeRefined .b) levelB_refined 4963040459 966134717722161 :=
  joinRefined cellBRefined2 coverBRefined3 (by decide +kernel)

private lemma coverBRefined1 :
    CoverRefined (schemeRefined .b) levelB_refined 2274365983 985962938376028 :=
  joinRefined cellBRefined1 coverBRefined2 (by decide +kernel)

private lemma coverBRefined0 :
    CoverRefined (schemeRefined .b) levelB_refined 0 1002425096693169 :=
  joinRefined cellBRefined0 coverBRefined1 (by decide +kernel)

end RefinedCellCovers

private lemma excludeARefined (hv : VerifiedBelow levelA_refined) {n : ℕ} (hr : T₁^[P] n = n)
    (hg : ∀ k, levelA_refined ≤ T₁^[k] n) (hc : oddCount n P = Q) : False := by
  apply excludeRefined (need := 470329766749821) (t := 1) coverARefined0 (fun _ => ⟨by decide, hv⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hr hg (by decide) (by rfl) hc
  · exact fun h => (h rfl).elim
  · norm_num [levelA_refined, L_A, schemeRefined, Scheme.slots, Scheme.len, Scheme.last,
      Row.delta, Row.num, Row.den, P, Q, Grid.weight]
    linarith only [log_two_gt, log_three_lt]

private lemma excludeBRefined (hv : VerifiedBelow levelB_refined) {n L t : ℕ} (hr : T₁^[L] n = n)
    (hg : ∀ k, levelB_refined ≤ T₁^[k] n) (ht : 0 < t) (hl : L = t * 217976794617)
    (hc : oddCount n L = t * 137528045312) : False := by
  apply excludeRefined (need := 914819731083317) coverBRefined0 (fun _ => ⟨by decide, hv⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hr hg ht hl hc
  · intro _
    norm_num [levelB_refined, L_B, schemeRefined, Row.d, Row.den]
    linarith only [log_two_gt]
  · norm_num [levelB_refined, L_B, schemeRefined, Scheme.slots, Scheme.len, Scheme.last,
      Row.delta, Row.num, Row.den, Grid.weight]
    linarith only [log_two_gt, log_three_lt]

/-- **Row A refined period and odd-step lower bounds at `L_A = 2151` (`2151 * 2 ^ 60`)**:
    any nontrivial `T₁`-cycle satisfies `217,976,794,617 ≤ p` and `137,528,045,312 ≤ oddCount n p`. -/
theorem period_and_oddCount_ge_of_verified_rowA_refined
    (hV : VerifiedBelow (L_A * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    217976794617 ≤ p ∧ 137528045312 ≤ oddCount n p := by
  have hV71 : VerifiedBelow (2 ^ 71) := verifiedBelow_mono (by decide +kernel) hV
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV71 hn hp hper
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, hKlt⟩ | ⟨hKge, hLge⟩
  · have ht1 : t = 1 := by omega
    subst ht1
    simp only [one_mul] at hL hKt
    subst hL
    exact (excludeARefined hV hper
      (cycle_elem_ge_of_verified hV hn hp hper) hKt).elim
  · constructor <;> omega

/-- **Row A refined period lower bound at `L_A = 2151` (`2151 * 2 ^ 60`)**:
    any nontrivial `T₁`-cycle has period at least `217,976,794,617`. -/
theorem period_ge_of_verified_rowA_refined
    (hV : VerifiedBelow (L_A * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    217976794617 ≤ p :=
  (period_and_oddCount_ge_of_verified_rowA_refined hV hn hp hper).1

/-- **Row A refined odd-step lower bound at `L_A = 2151` (`2151 * 2 ^ 60`)**:
    any nontrivial `T₁`-cycle has at least `137,528,045,312` odd points. -/
theorem oddCount_ge_of_verified_rowA_refined
    (hV : VerifiedBelow (L_A * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    137528045312 ≤ oddCount n p :=
  (period_and_oddCount_ge_of_verified_rowA_refined hV hn hp hper).2

/-- Explicit `2151 * 2 ^ 60` alias of `period_ge_of_verified_rowA_refined`. -/
theorem period_ge_of_verified_2151
    (hV : VerifiedBelow (2151 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    217976794617 ≤ p :=
  period_ge_of_verified_rowA_refined hV hn hp hper

/-- Monotone corollary at `2153 * 2 ^ 60`. -/
theorem period_ge_of_verified_2153
    (hV : VerifiedBelow (2153 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    217976794617 ≤ p :=
  period_ge_of_verified_rowA_refined (verifiedBelow_mono (by decide +kernel) hV) hn hp hper

/-- Monotone corollary at `2154 * 2 ^ 60`. -/
theorem period_ge_of_verified_2154
    (hV : VerifiedBelow (2154 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    217976794617 ≤ p :=
  period_ge_of_verified_rowA_refined (verifiedBelow_mono (by decide +kernel) hV) hn hp hper

/-- **Row B refined period and odd-step lower bounds at `L_B = 25505` (`25505 * 2 ^ 60`)**:
    any nontrivial `T₁`-cycle satisfies `1,411,629,234,715 ≤ p` and `890,638,885,193 ≤ oddCount n p`. -/
theorem period_and_oddCount_ge_of_verified_rowB_refined
    (hV : VerifiedBelow (L_B * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    1411629234715 ≤ p ∧ 890638885193 ≤ oddCount n p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certC_left)
      (by push_cast; linarith only [log_two_gt, log_three_lt])
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, _⟩ | ⟨hKge, hLge⟩
  · exact (excludeBRefined hV hper
      (cycle_elem_ge_of_verified hV hn hp hper) ht hL hKt).elim
  · constructor <;> omega

/-- **Row B refined period lower bound at `L_B = 25505` (`25505 * 2 ^ 60`)**:
    any nontrivial `T₁`-cycle has period at least `1,411,629,234,715` (`1.41` trillion). -/
theorem period_ge_of_verified_rowB_refined
    (hV : VerifiedBelow (L_B * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    1411629234715 ≤ p :=
  (period_and_oddCount_ge_of_verified_rowB_refined hV hn hp hper).1

/-- **Row B refined odd-step lower bound at `L_B = 25505` (`25505 * 2 ^ 60`)**:
    any nontrivial `T₁`-cycle has at least `890,638,885,193` odd points. -/
theorem oddCount_ge_of_verified_rowB_refined
    (hV : VerifiedBelow (L_B * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    890638885193 ≤ oddCount n p :=
  (period_and_oddCount_ge_of_verified_rowB_refined hV hn hp hper).2

/-- Explicit `25505 * 2 ^ 60` alias of `period_ge_of_verified_rowB_refined`. -/
theorem period_ge_of_verified_25505
    (hV : VerifiedBelow (25505 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    1411629234715 ≤ p :=
  period_ge_of_verified_rowB_refined hV hn hp hper

/-! ## Part 2: Claim `C08` Entry-Deletion Counterfactual Barrier Theorem -/

/-- Bařina's recorded project threshold `2075 * 2 ^ 60`. -/
abbrev level2075 : ℕ := 2075 * 2 ^ 60

/-- Exact integer scaling denominator `3 * 2 ^ 66` clearing all `2 / (3 * 2^(f + 1))`
    continuous-density denominators on Row A (`turns .a z 41 ≤ 65` across all 42 cells). -/
abbrev densityScale : ℕ := 3 * 2 ^ 66

def bitsCF : ℕ := 192
def DCF : ℕ := 2 ^ bitsCF
def rampCF (b : ℕ) : ℕ := (b * (DCF - 1) * DCF ^ b + 1 - DCF ^ b) / ((DCF - 1) ^ 2)

lemma DCF_pos : 0 < DCF := by decide +kernel

private def seriesCF (n : ℕ) := ∑ i ∈ range n, (i + 1) * DCF ^ i

lemma rampCF_eq (n : ℕ) : rampCF n = seriesCF n := by
  have h : seriesCF n * (DCF - 1) ^ 2 + DCF ^ n = n * (DCF - 1) * DCF ^ n + 1 := by
    induction n with
    | zero => simp [seriesCF]
    | succ n ih =>
      unfold seriesCF at *
      rw [sum_range_succ, pow_succ DCF n]
      have hd : DCF = (DCF - 1) + 1 := by have := DCF_pos; omega
      generalize DCF - 1 = a at *
      have e : (n + 1) * (DCF ^ n) * ((a : ℕ) ^ 2) + DCF ^ n * DCF + n * a * DCF ^ n + 1 =
          (n + 1) * a * (DCF ^ n * DCF) + 1 + DCF ^ n := by rw [hd]; ring
      rw [add_mul]
      omega
  unfold rampCF
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide +kernel : 0 < (DCF - 1) ^ 2)]

lemma rampCF_mod {b c : ℕ} (h : b ≤ c) : rampCF c ≡ rampCF b [MOD DCF ^ b] := by
  rw [rampCF_eq, rampCF_eq]
  induction c, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ c hc ih =>
    unfold seriesCF
    rw [sum_range_succ]
    exact (Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_right (pow_dvd_pow DCF hc) _)).trans ih

lemma rampCF_tight_bounds (b : ℕ) (hb : b < DCF) :
    b * DCF ^ (b + 1) ≤ DCF ^ 2 * rampCF b ∧
      DCF ^ 2 * rampCF b ≤ (b * DCF + b) * DCF ^ b := by
  rw [rampCF_eq]
  unfold seriesCF
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨_, e⟩ := ih (by omega)
    rw [sum_range_succ, mul_add]
    have hpow1 : DCF ^ 2 * ((b + 1) * DCF ^ b) = (b + 1) * DCF ^ (b + 2) := by
      rw [pow_succ DCF (b + 1), pow_succ DCF b]; ring
    rw [hpow1]
    constructor
    · exact Nat.le_add_left ((b + 1) * DCF ^ (b + 2)) _
    · have hle : b * DCF ^ b ≤ DCF ^ (b + 1) := by
        rw [pow_succ, mul_comm (DCF ^ b)]
        exact Nat.mul_le_mul_right _ (by omega : b ≤ DCF)
      have hring : ((b + 1) * DCF + (b + 1)) * DCF ^ (b + 1) =
          (b + 1) * DCF ^ (b + 2) + b * DCF ^ (b + 1) + DCF ^ (b + 1) := by
        rw [pow_succ DCF (b + 1)]; ring
      have hexp : (b * DCF + b) * DCF ^ b = b * DCF ^ (b + 1) + b * DCF ^ b := by
        rw [pow_succ DCF b]; ring
      rw [hring]
      rw [hexp] at e
      omega

/-- Two-sided 192-bit packed invariant proving **exact** coefficient extraction (`extract_eq`),
    needed for counterfactual impossibility upper bounds (where `deficit ≥ exact_walk`). -/
def HoldsExact (b p f K : ℕ) : Prop :=
  ∃ y, y ≡ p * rampCF b [MOD DCF ^ b] ∧
    f * DCF ^ (b + 1) ≤ DCF ^ 2 * y ∧
    DCF ^ 2 * y ≤ (f * DCF + K) * DCF ^ b

namespace HoldsExact

lemma changePoly {b p v f K : ℕ} (e : p ≡ v [MOD DCF ^ b]) (h : HoldsExact b p f K) :
    HoldsExact b v f K := by
  obtain ⟨y, he, a, c⟩ := h
  exact ⟨y, he.trans (e.mul_right _), a, c⟩

lemma weaken {b p f K L : ℕ} (e : K ≤ L) (h : HoldsExact b p f K) : HoldsExact b p f L := by
  obtain ⟨y, he, a, c⟩ := h
  exact ⟨y, he, a, c.trans (Nat.mul_le_mul_right _ (by omega))⟩

lemma add {b p f K p' f' K' : ℕ} (a : HoldsExact b p f K) (c : HoldsExact b p' f' K') :
    HoldsExact b (p + p') (f + f') (K + K') := by
  obtain ⟨y, he, hy, hy'⟩ := a
  obtain ⟨z, hz, hz', hz''⟩ := c
  refine ⟨y + z, by rw [add_mul]; exact he.add hz, ?_, ?_⟩
  · rw [mul_add, add_mul]; omega
  · rw [mul_add]
    exact (Nat.add_le_add hy' hz'').trans_eq (by ring)

lemma sum {b : ℕ} (n : ℕ) (u v L : ℕ → ℕ) (h : ∀ i < n, HoldsExact b (u i) (v i) (L i)) :
    HoldsExact b (sigma u n) (sigma v n) (sigma L n) := by
  induction n with
  | zero => exact ⟨0, by simp [sigma, Nat.ModEq]⟩
  | succ n ih =>
    simp only [sigma]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

lemma delay {b e p f K : ℕ} (hf0 : b ≤ e → f = 0) (h : HoldsExact (b - e) p f K) :
    HoldsExact b (p * DCF ^ e) f K := by
  obtain ⟨y, he, a, c⟩ := h
  by_cases hl : e ≤ b
  · have hr := rampCF_mod (Nat.sub_le b e)
    have hm := (he.trans (hr.symm.mul_left p)).mul_right' (DCF ^ e)
    rw [← pow_add, Nat.sub_add_cancel hl, mul_right_comm p] at hm
    refine ⟨y * DCF ^ e, hm, ?_, ?_⟩
    · have h' := Nat.mul_le_mul_right (DCF ^ e) a
      rwa [mul_assoc, ← pow_add, show b - e + 1 + e = b + 1 by omega, mul_assoc (DCF ^ 2)] at h'
    · have h' := Nat.mul_le_mul_right (DCF ^ e) c
      rwa [mul_assoc (f * DCF + K), ← pow_add, Nat.sub_add_cancel hl, mul_assoc (DCF ^ 2)] at h'
  · have hbe : b ≤ e := by omega
    have rfl_f := hf0 hbe
    subst rfl_f
    refine ⟨0, ?_, by simp, by simp⟩
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow DCF hbe) _) _).zero_modEq_nat

lemma extract_eq {b p f K : ℕ} (h : HoldsExact b p f K) (hK : K < DCF) (hf : f + 1 ≤ DCF) :
    ((p * rampCF b) % DCF ^ b * DCF) >>> (bitsCF * b) = f := by
  obtain ⟨y, he, a, c⟩ := h
  have hpow : 0 < DCF ^ b := pow_pos DCF_pos b
  have hupper_strict : DCF ^ 2 * y < (f + 1) * DCF ^ (b + 1) := by
    have hlt : f * DCF + K < (f + 1) * DCF := by rw [add_mul, one_mul]; omega
    exact lt_of_le_of_lt c ((Nat.mul_lt_mul_of_pos_right hlt hpow).trans_eq
      (by rw [pow_succ]; ring))
  have hy : y < DCF ^ b := by
    have h1 : DCF ^ 2 * y < DCF ^ 2 * DCF ^ b := by
      refine lt_of_lt_of_le hupper_strict ?_
      have h2 : (f + 1) * DCF ≤ DCF ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right DCF hf
      calc
        (f + 1) * DCF ^ (b + 1) = ((f + 1) * DCF) * DCF ^ b := by rw [pow_succ]; ring
        _ ≤ DCF ^ 2 * DCF ^ b := Nat.mul_le_mul_right (DCF ^ b) h2
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  change y % DCF ^ b = _ at he
  rw [Nat.mod_eq_of_lt hy] at he
  rw [← he, Nat.shiftRight_eq_div_pow, pow_mul]
  change (y * DCF) / DCF ^ b = f
  have hlow : f * DCF ^ b ≤ y * DCF := by
    apply le_of_mul_le_mul_left _ DCF_pos
    calc
      DCF * (f * DCF ^ b) = f * DCF ^ (b + 1) := by rw [pow_succ]; ring
      _ ≤ DCF ^ 2 * y := a
      _ = DCF * (y * DCF) := by rw [pow_two]; ring
  have hhigh : y * DCF < (f + 1) * DCF ^ b := by
    apply lt_of_mul_lt_mul_left _ DCF_pos.le
    calc
      DCF * (y * DCF) = DCF ^ 2 * y := by rw [pow_two]; ring
      _ < (f + 1) * DCF ^ (b + 1) := hupper_strict
      _ = DCF * ((f + 1) * DCF ^ b) := by rw [pow_succ]; ring
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpow).mpr hhigh)
  · exact (Nat.le_div_iff_mul_le hpow).mpr hlow

end HoldsExact

/-! ### 192-bit Packed Row Evaluator `rowCF` for Exact Continuous-Density Extraction -/

def shiftCF (C : Scheme) (a e : ℕ) : ℕ :=
  (a <<< (bitsCF * e)) % (1 <<< (bitsCF * C.top))

def directCF (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) : ℕ :=
  let n := C.branches z j h
  sigma (fun H => if C.allowed m h n H then
    shiftCF C (if C.mark m h n H then prev H true else prev H false) (C.fee z w j h H) else 0) n

def rowCF (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) : ℕ → Bool → ℕ
  | 0, m => directCF C z w j prev 0 m
  | h + 1, m =>
    if m || h < 2 || (C.whole && (h < 6 || j == 0 || j == C.last)) then
      directCF C z w j prev (h + 1) m
    else
      let H := C.branches z j h
      shiftCF C (rowCF C z w j prev h false) (C.phi (h + 1) - C.phi h) +
        shiftCF C (prev H false) (C.fee z w j (h + 1) H)

def termCF (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) (H : ℕ) : ℕ :=
  let n := C.branches z j h
  if C.allowed m h n H then prev H (C.mark m h n H) * DCF ^ (C.fee z w j h H) else 0

private lemma shiftCF_mod (C : Scheme) (a e : ℕ) :
    shiftCF C a e ≡ a * DCF ^ e [MOD DCF ^ C.top] := by
  unfold shiftCF DCF
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, pow_mul, pow_mul]
  exact Nat.mod_modEq _ _

private lemma directCF_mod (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) :
    directCF C z w j prev h m ≡ sigma (termCF C z w j prev h m) (C.branches z j h)
      [MOD DCF ^ C.top] := by
  apply sigma_mod
  intro H _
  unfold termCF
  dsimp only
  split
  · cases he : C.mark m h (C.branches z j h) H <;>
      simp only [Bool.false_eq_true, if_false, if_true] <;> exact shiftCF_mod C _ _
  exact Nat.ModEq.refl _

private lemma unmarkedCF (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) {h : ℕ}
    (hh : 2 ≤ h) (hx : C.whole = true → 6 ≤ h) :
    termCF C z w j prev h false = fun H => prev H false * DCF ^ (C.fee z w j h H) := by
  funext H
  by_cases hw : C.whole = true
  · have := hx hw
    simp [termCF, Scheme.allowed, Scheme.mark, show ¬ h ≤ 1 by omega, show h ≠ 0 by omega,
      show h ≠ 2 by omega, show h ≠ 3 by omega, show h ≠ 4 by omega, show h ≠ 5 by omega]
  simp [termCF, Scheme.allowed, Scheme.mark, hw, show ¬ h ≤ 1 by omega, show h ≠ 0 by omega]

private lemma rowCF_mod (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) :
    rowCF C z w j prev h m ≡ sigma (termCF C z w j prev h m) (C.branches z j h)
      [MOD DCF ^ C.top] := by
  induction h generalizing m with
  | zero => rw [rowCF]; exact directCF_mod C z w j prev 0 m
  | succ h ih =>
    rw [rowCF]
    split
    · exact directCF_mod C z w j prev _ _
    · rename_i he
      simp at he
      obtain ⟨⟨rfl, hh⟩, he⟩ := he
      have high : C.whole = true → 6 ≤ h := by
        intro hw; simp [hw] at he; omega
      specialize ih false
      rw [unmarkedCF C z w j prev hh high] at ih
      rw [unmarkedCF C z w j prev (by omega) (fun hw => (high hw).trans (by omega)),
        branch_succ, sigma]
      apply Nat.ModEq.add _ (shiftCF_mod C _ _)
      refine ((shiftCF_mod C _ _).trans (ih.mul_right _)).trans ?_
      rw [sigma_eq, Finset.sum_mul, ← sigma_eq]
      apply sigma_mod
      intro H hH
      rw [fee_step C z w j h H hH ⟨hh, by intro hw; simp [hw] at he; exact ⟨he.1.2, he.2⟩⟩,
        pow_add, mul_assoc]

def pkCFSeed (seed : ℕ → ℕ) (C : Scheme) (z w : ℕ) : ℕ → ℕ → Bool → ℕ
  | 0, h, _ => seed h
  | k + 1, h, m => rowCF C z w (C.last - k) (pkCFSeed seed C z w k) h m

private lemma walkSeed_eq_zero_of_zero (seed : ℕ → ℕ) (C : Scheme) (z w k h : ℕ) (m : Bool) :
    walkSeed seed C z w k h m 0 = 0 := by
  cases k <;> simp [walkSeed]

lemma holdsExact_pkCFSeed (C : Scheme) (z w : ℕ) {seed : ℕ → ℕ}
    (hseed : ∀ h, seed h ≤ 2 ^ (h + 74)) (ht : C.top < 8192)
    (k : ℕ) (hk : k ≤ C.len) (h b : ℕ) (m : Bool) (hb : b ≤ C.top) :
    HoldsExact b (pkCFSeed seed C z w k h m) (walkSeed seed C z w k h m b)
      (2 ^ (h + (2 * k + 87))) ∧
    walkSeed seed C z w k h m b ≤ 2 ^ (h + (2 * k + 87)) := by
  induction k generalizing h b m with
  | zero =>
    rw [pkCFSeed, walkSeed]
    let a := seed h
    have hb_lt : b < DCF := (hb.trans_lt ht).trans (by decide +kernel : 8192 < DCF)
    obtain ⟨l, u⟩ := rampCF_tight_bounds b hb_lt
    have hab_bound : a * b ≤ 2 ^ (h + 87) := by
      have hb8192 : b ≤ 2 ^ 13 := hb.trans (ht.le.trans (by decide))
      refine (Nat.mul_le_mul (hseed h) hb8192).trans ?_
      rw [← pow_add, show h + 74 + 13 = h + 87 by omega]
    refine ⟨⟨a * rampCF b, Nat.ModEq.refl _, ?_, ?_⟩, ?_⟩
    · calc
        (b * a) * DCF ^ (b + 1) = a * (b * DCF ^ (b + 1)) := by ring
        _ ≤ a * (DCF ^ 2 * rampCF b) := Nat.mul_le_mul_left a l
        _ = DCF ^ 2 * (a * rampCF b) := by ring
    · calc
        DCF ^ 2 * (a * rampCF b) = a * (DCF ^ 2 * rampCF b) := by ring
        _ ≤ a * ((b * DCF + b) * DCF ^ b) := Nat.mul_le_mul_left a u
        _ = ((b * a) * DCF + a * b) * DCF ^ b := by ring
        _ ≤ ((b * a) * DCF + 2 ^ (h + 87)) * DCF ^ b :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left hab_bound _)
    · simpa [mul_comm] using hab_bound
  | succ k ih =>
    let j := C.last - k
    let prev := pkCFSeed seed C z w k
    let fee := C.fee z w j h
    let N := C.branches z j h
    have hm : sigma (fun H => 2 ^ (H + (2 * k + 87))) N ≤ 2 ^ (h + (2 * (k + 1) + 87)) := by
      refine (geometric _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
      have : N ≤ h + 2 := (branch_bounds C z j h).2
      omega
    have he := HoldsExact.sum N (termCF C z w j prev h m)
      (fun H => if C.allowed m h N H then
        walkSeed seed C z w k H (C.mark m h N H) (b - fee H) else 0)
      (fun H => 2 ^ (H + (2 * k + 87)))
      (b := b) (by
        intro H _
        unfold termCF
        dsimp only [N]
        split
        · refine HoldsExact.delay (fun hbe => ?_) (ih (by omega) H _ _ (by omega)).1
          rw [Nat.sub_eq_zero_of_le hbe]
          exact walkSeed_eq_zero_of_zero _ _ _ _ _ _ _
        · exact ⟨0, by simp [Nat.ModEq]⟩)
    have hval_sum : sigma (fun H => if C.allowed m h N H then
        walkSeed seed C z w k H (C.mark m h N H) (b - fee H) else 0) N ≤
        2 ^ (h + (2 * (k + 1) + 87)) := by
      refine (le_trans ?_ hm)
      rw [sigma_eq, sigma_eq]
      apply sum_le_sum
      intro H _
      split
      · exact (ih (by omega) H _ _ (by omega)).2
      · exact Nat.zero_le _
    have hr := (rowCF_mod C z w j prev h m).symm.of_dvd (pow_dvd_pow DCF hb)
    rw [pkCFSeed, walkSeed]
    split
    · rename_i e
      subst b
      exact ⟨⟨0, by simp [Nat.ModEq, rampCF]⟩, Nat.zero_le _⟩
    · exact ⟨(he.weaken hm).changePoly hr, hval_sum⟩

/-- Scaled integer continuous capacity `2 * 2^(65 - f) * (width + 1) * 2^H`
    equal to `densityScale * (2 / 3) * ((width + 1) * 2^H / 2^(f + 1))`. -/
def capCF (B z w H : ℕ) : ℕ :=
  let f := turns .a z 41
  2 * 2 ^ (65 - f) * (width .a B z w + 1) * 2 ^ H

def walkCFZeroH01 (B z w b : ℕ) : ℕ :=
  sigma (fun h => if h ≤ 1 then 0 else
    walkSeed (capCF B z w) (Whole.scheme .a) z w 41 h false b) 18

def polyCFZeroH01 (B z w : ℕ) : ℕ :=
  sigma (fun h => if h ≤ 1 then 0 else
    pkCFSeed (capCF B z w) (Whole.scheme .a) z w 41 h false) 18

def extractCF (p b : ℕ) : ℕ :=
  ((p * rampCF b) % DCF ^ b * DCF) >>> (bitsCF * b)

def pairCF (B z w : ℕ) : ℕ × ℕ :=
  let p := polyCFZeroH01 B z w
  (extractCF p 4608, extractCF p 4607)

private lemma capCF_bound {B z w : ℕ}
    (hf : turns .a z 41 ≤ 65)
    (hs : width .a B z w + 1 ≤ 128 * 2 ^ (turns .a z 41 + 1)) (h : ℕ) :
    capCF B z w h ≤ 2 ^ (h + 74) := by
  unfold capCF
  dsimp only
  have hpow : 2 * 2 ^ (65 - turns .a z 41) * (128 * 2 ^ (turns .a z 41 + 1)) = 2 ^ 74 := by
    rw [show 2 * 2 ^ (65 - turns .a z 41) * (128 * 2 ^ (turns .a z 41 + 1)) =
      256 * (2 ^ (65 - turns .a z 41) * 2 ^ (turns .a z 41 + 1)) by ring,
      ← pow_add, show (65 - turns .a z 41) + (turns .a z 41 + 1) = 66 by omega]
    norm_num
  have h1 : 2 * 2 ^ (65 - turns .a z 41) * (width .a B z w + 1) ≤ 2 ^ 74 :=
    (Nat.mul_le_mul_left _ hs).trans_eq hpow
  exact (Nat.mul_le_mul_right (2 ^ h) h1).trans_eq (by rw [← pow_add, add_comm])

lemma extractCF_polyCFZeroH01_eq {B z w : ℕ}
    (hf : turns .a z 41 ≤ 65)
    (hs : width .a B z w + 1 ≤ 128 * 2 ^ (turns .a z 41 + 1))
    (b : ℕ) (hb : b ≤ 4608) :
    extractCF (polyCFZeroH01 B z w) b = walkCFZeroH01 B z w b := by
  have hseed : ∀ h, capCF B z w h ≤ 2 ^ (h + 74) := capCF_bound hf hs
  have htop : (Whole.scheme .a).top < 8192 := by decide
  have hterm : ∀ h < 18,
      HoldsExact b
        (if h ≤ 1 then 0 else pkCFSeed (capCF B z w) (Whole.scheme .a) z w 41 h false)
        (if h ≤ 1 then 0 else walkSeed (capCF B z w) (Whole.scheme .a) z w 41 h false b)
        (2 ^ (h + 169)) ∧
      (if h ≤ 1 then 0 else walkSeed (capCF B z w) (Whole.scheme .a) z w 41 h false b) ≤
        2 ^ (h + 169) := by
    intro h _
    split_ifs
    · exact ⟨⟨0, by simp [Nat.ModEq]⟩, Nat.zero_le _⟩
    · simpa using holdsExact_pkCFSeed (Whole.scheme .a) z w hseed htop 41 (by decide) h b false hb
  have hsum := HoldsExact.sum 18
    (fun h => if h ≤ 1 then 0 else pkCFSeed (capCF B z w) (Whole.scheme .a) z w 41 h false)
    (fun h => if h ≤ 1 then 0 else walkSeed (capCF B z w) (Whole.scheme .a) z w 41 h false b)
    (fun h => 2 ^ (h + 169))
    (fun h hh => (hterm h hh).1)
  have hK : sigma (fun h => 2 ^ (h + 169)) 18 < DCF :=
    lt_of_le_of_lt (geometric 169 18) (by decide +kernel : 2 ^ (18 + 169) < DCF)
  have hf_bound : walkCFZeroH01 B z w b + 1 ≤ DCF := by
    have hv : walkCFZeroH01 B z w b ≤ sigma (fun h => 2 ^ (h + 169)) 18 := by
      unfold walkCFZeroH01
      rw [sigma_eq, sigma_eq]
      exact sum_le_sum fun h hh => (hterm h (mem_range.mp hh)).2
    have hgeom := geometric 169 18
    have hlt : 2 ^ (18 + 169) < DCF := by decide +kernel
    omega
  exact hsum.extract_eq hK hf_bound

lemma walkSeed_mono (seed : ℕ → ℕ) (C : Scheme) (z w k h : ℕ) (m : Bool)
    {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    walkSeed seed C z w k h m b₁ ≤ walkSeed seed C z w k h m b₂ := by
  induction k generalizing h m b₁ b₂ with
  | zero => rw [walkSeed, walkSeed]; exact Nat.mul_le_mul_right _ hb
  | succ k ih =>
    rw [walkSeed, walkSeed]
    split
    · exact Nat.zero_le _
    · split
      · omega
      · simp only [sigma_eq]; apply sum_le_sum; intro H _
        split
        · exact ih _ _ (by omega)
        · exact le_rfl

private lemma sigma_sub (n : ℕ) (u v : ℕ → ℕ) (h : ∀ i < n, v i ≤ u i) :
    sigma (fun i => u i - v i) n = sigma u n - sigma v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsum : sigma v n ≤ sigma u n := by
      rw [sigma_eq, sigma_eq]
      exact sum_le_sum fun i hi => h i (Nat.lt_succ_of_lt (mem_range.mp hi))
    have hn := h n (Nat.lt_succ_self n)
    simp only [sigma]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    omega

/-- Discrete convexity of `walkSeed` in `b`: the rightmost secant slope at `B_max` upper-bounds
    average growth from any `b ≤ B_max` to `B_max`, certifying global optimality over ALL `t`. -/
lemma walkSeed_sub_le (seed : ℕ → ℕ) (C : Scheme) (z w k h : ℕ) (m : Bool)
    {b B_max : ℕ} (hle : b ≤ B_max) :
    walkSeed seed C z w k h m B_max ≤
      walkSeed seed C z w k h m b +
        (B_max - b) * (walkSeed seed C z w k h m B_max - walkSeed seed C z w k h m (B_max - 1)) := by
  induction k generalizing h m b B_max with
  | zero =>
    rw [walkSeed, walkSeed, walkSeed]
    rcases B_max with _ | B'
    · have : b = 0 := by omega
      subst b; simp
    · rw [Nat.add_sub_cancel, ← Nat.sub_mul, show B' + 1 - B' = 1 by omega, one_mul]
      have hmul : (B' + 1 - b) * seed h + b * seed h = (B' + 1) * seed h := by
        rw [← add_mul, Nat.sub_add_cancel hle]
      omega
  | succ k ih =>
    rcases B_max with _ | B'
    · have : b = 0 := by omega
      subst b; simp [walkSeed]
    have hBpos : B' + 1 ≠ 0 := by omega
    let j := C.last - k
    let n := C.branches z j h
    let termB (x : ℕ) (H : ℕ) : ℕ :=
      if C.allowed m h n H then
        walkSeed seed C z w k H (C.mark m h n H) (x - C.fee z w j h H) else 0
    have h1 : walkSeed seed C z w (k + 1) h m (B' + 1) = sigma (termB (B' + 1)) n := by
      rw [walkSeed, if_neg hBpos]
    have h2 : walkSeed seed C z w (k + 1) h m B' = sigma (termB B') n := by
      rw [walkSeed]
      split
      · rename_i h0; subst h0; symm; rw [sigma_eq]; apply sum_eq_zero; intro H _
        unfold termB; split
        · cases k <;> simp [walkSeed]
        · rfl
      · rfl
    have h3 : sigma (termB b) n ≤ walkSeed seed C z w (k + 1) h m b := by
      rw [walkSeed]
      split
      · rename_i hb0; subst hb0; rw [sigma_eq, sum_eq_zero]; intro H _
        unfold termB; split
        · cases k <;> simp [walkSeed]
        · rfl
      · exact le_rfl
    have hmono_term : ∀ H < n, termB B' H ≤ termB (B' + 1) H := by
      intro H _; unfold termB; split
      · exact walkSeed_mono seed C z w k H _ (by omega)
      · exact le_rfl
    rw [h1, Nat.add_sub_cancel, h2, ← sigma_sub n _ _ hmono_term]
    have hstep_H : ∀ H < n, termB (B' + 1) H ≤
        termB b H + (B' + 1 - b) * (termB (B' + 1) H - termB B' H) := by
      intro H _; unfold termB; split
      · have ihH := ih H (C.mark m h n H) (b := b - C.fee z w j h H)
          (B_max := (B' + 1) - C.fee z w j h H) (by omega)
        rw [show (B' + 1 - C.fee z w j h H) - 1 = B' - C.fee z w j h H by omega] at ihH
        refine ihH.trans (Nat.add_le_add_left ?_ _)
        exact Nat.mul_le_mul_right _ (by omega)
      · simp
    rw [sigma_eq (termB (B' + 1)), sigma_eq (fun H => termB (B' + 1) H - termB B' H), mul_sum]
    refine (sum_le_sum fun H hH => hstep_H H (mem_range.mp hH)).trans ?_
    rw [sum_add_distrib, ← sigma_eq]
    exact Nat.add_le_add_right h3 _

lemma walkCFZeroH01_sub_le (B z w : ℕ) {b : ℕ} (hb : b ≤ 4608) :
    walkCFZeroH01 B z w 4608 ≤
      walkCFZeroH01 B z w b +
        (4608 - b) * (walkCFZeroH01 B z w 4608 - walkCFZeroH01 B z w 4607) := by
  let termH (x : ℕ) (h : ℕ) : ℕ :=
    if h ≤ 1 then 0 else walkSeed (capCF B z w) (Whole.scheme .a) z w 41 h false x
  have hmono : ∀ h < 18, termH 4607 h ≤ termH 4608 h := by
    intro h _; unfold termH; split_ifs
    · exact le_rfl
    · exact walkSeed_mono _ _ _ _ _ _ _ (by decide)
  change sigma (termH 4608) 18 ≤
    sigma (termH b) 18 + (4608 - b) * (sigma (termH 4608) 18 - sigma (termH 4607) 18)
  rw [← sigma_sub 18 _ _ hmono, sigma_eq, sigma_eq (termH b),
    sigma_eq (fun h => termH 4608 h - termH 4607 h), mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  unfold termH
  split_ifs
  · simp
  · simpa using walkSeed_sub_le (capCF B z w) (Whole.scheme .a) z w 41 h false hb

/-! ### Continuous-Density Real Model `scoreContReal` / `checkContReal` on Row A -/

/-- Idealized unrounded continuous progression density `((width + 1) * 2^H) / 2^(f + 1)`
    (removing all `+ 1` discrete progression and mod-3 ceiling slack). -/
noncomputable def capUnitReal (G : Row) (B z w f H : ℕ) : ℝ :=
  ((width G B z w + 1 : ℕ) : ℝ) * (2 : ℝ) ^ H / (2 : ℝ) ^ (f + 1)

/-- Real-valued backward shortfall recurrence over continuous terminal capacities. -/
noncomputable def walkReal (seed : ℕ → ℝ) (C : Scheme) (z w : ℕ) : ℕ → ℕ → Bool → ℕ → ℝ
  | 0, h, _, b => (b : ℝ) * seed h
  | k + 1, h, m, b =>
    if b = 0 then 0 else
    let j := C.last - k
    let n := C.branches z j h
    ∑ H ∈ range n, if C.allowed m h n H then
      walkReal seed C z w k H (C.mark m h n H) (b - C.fee z w j h H) else 0

/-- Continuous-density shortfall allowing arbitrary nonnegative unmarked/marked survival fractions
    `unmarkedW h`, `markedW h` at each entry height `h < C.cut` (e.g., `(0, 0)` at `h ≤ 1` for 100%
    `h ≤ 1` deletion, or `(1/3, 0)` / `(0, 1/3)` at `h ≤ 1` for depth-`d` `1/3` survival, with
    `2/3` at `h ≥ 2`). -/
noncomputable def deficitContReal (unmarkedW markedW : ℕ → ℝ) (C : Scheme) (B z w t : ℕ) : ℝ :=
  let f := turns C.grid z C.len
  ∑ h ∈ range C.cut,
    (unmarkedW h * walkReal (capUnitReal C.grid B z w f) C z w C.len h false (t + C.tip) +
      markedW h * walkReal (capUnitReal C.grid B z w f) C z w C.len h true (t + C.tip))

/-- Continuous-density cell score `max 0 ((w - z) * (t + tip) - deficitContReal ...)`. -/
noncomputable def scoreContReal (unmarkedW markedW : ℕ → ℝ) (C : Scheme) (B z w t : ℕ) : ℝ :=
  max 0 (((w - z : ℕ) : ℝ) * ((t + C.tip : ℕ) : ℝ) - deficitContReal unmarkedW markedW C B z w t)

/-- Continuous-density total cover score matching `Window.check`. -/
noncomputable def checkContReal (unmarkedW markedW : ℕ → ℝ) (C : Scheme) (B z : ℕ) :
    List (ℕ × ℕ) → ℝ
  | [] => 0
  | (w, t) :: cs =>
    if z < w && w ≤ C.grid.den && fits C.grid z w (C.len + 1) && t + C.tip ≤ C.top then
      scoreContReal unmarkedW markedW C B z w t + checkContReal unmarkedW markedW C B w cs
    else 0

/-- Canonical 42 cell upper endpoints of `Whole.scheme .a` (`0 < w_0 < w_1 < ... < w_41 = Q`). -/
def rowAEndpoints : List ℕ :=
  [1191647651, 2600371070, 4009094489, 5417817908, 8018188978, 9426912397, 10835635816, 13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991]

/-- Counterfactual entry-weight profile 1: **100% deletion of `h ≤ 1` entry survivals**,
    `2/3` continuous mod-3 survival on `h ≥ 2`. -/
noncomputable def weightsZeroH01 (h : ℕ) : ℝ :=
  if h ≤ 1 then 0 else (2 / 3 : ℝ)

/-- Counterfactual entry-weight profile 2: **depth-`d` `1/3` unmarked entry survival on `h ≤ 1`**,
    `2/3` continuous mod-3 survival on `h ≥ 2`. -/
noncomputable def weightsThirdH01 (h : ℕ) : ℝ :=
  if h ≤ 1 then (1 / 3 : ℝ) else (2 / 3 : ℝ)

/-- Zero marked weight profile (`markedW h = 0`). -/
noncomputable def zeroMarkedWeight (_ : ℕ) : ℝ := 0

/-- Counterfactual marked entry-weight profile: **`1/3` marked entry survival on `h ≤ 1`**. -/
noncomputable def markedThirdH01 (h : ℕ) : ℝ :=
  if h ≤ 1 then (1 / 3 : ℝ) else 0

private lemma walkReal_nonneg {seed : ℕ → ℝ} (hseed : ∀ H, 0 ≤ seed H)
    (C : Scheme) (z w k h : ℕ) (m : Bool) (b : ℕ) :
    0 ≤ walkReal seed C z w k h m b := by
  induction k generalizing h m b with
  | zero =>
    rw [walkReal]
    exact mul_nonneg (Nat.cast_nonneg b) (hseed h)
  | succ k ih =>
    rw [walkReal]
    split
    · exact le_rfl
    · apply sum_nonneg
      intro H _
      split
      · exact ih _ _ _
      · exact le_rfl

private lemma walkReal_mono_seed {s₁ s₂ : ℕ → ℝ} (hle : ∀ H, s₁ H ≤ s₂ H)
    (C : Scheme) (z w k h : ℕ) (m : Bool) (b : ℕ) :
    walkReal s₁ C z w k h m b ≤ walkReal s₂ C z w k h m b := by
  induction k generalizing h m b with
  | zero =>
    rw [walkReal, walkReal]
    exact mul_le_mul_of_nonneg_left (hle h) (Nat.cast_nonneg b)
  | succ k ih =>
    rw [walkReal, walkReal]
    split
    · exact le_rfl
    · apply sum_le_sum
      intro H _
      split
      · exact ih _ _ _
      · exact le_rfl

private lemma walkReal_scale (c : ℝ) (seed : ℕ → ℝ) (C : Scheme) (z w k h : ℕ) (m : Bool) (b : ℕ) :
    c * walkReal seed C z w k h m b = walkReal (fun H => c * seed H) C z w k h m b := by
  induction k generalizing h m b with
  | zero =>
    rw [walkReal, walkReal]
    ring
  | succ k ih =>
    rw [walkReal, walkReal]
    split
    · simp
    · rw [mul_sum]
      apply sum_congr rfl
      intro H _
      split
      · exact ih _ _ _
      · simp

private lemma walkReal_nat_cast (seed : ℕ → ℕ) (C : Scheme) (z w k h : ℕ) (m : Bool) (b : ℕ) :
    walkReal (fun H => ((seed H : ℕ) : ℝ)) C z w k h m b =
      ((walkSeed seed C z w k h m b : ℕ) : ℝ) := by
  induction k generalizing h m b with
  | zero =>
    rw [walkReal, walkSeed]
    push_cast; rfl
  | succ k ih =>
    rw [walkReal, walkSeed]
    split
    · simp
    · rw [sigma_eq, Nat.cast_sum]
      apply sum_congr rfl
      intro H _
      split
      · exact ih _ _ _
      · simp

private lemma width_mono_B (G : Row) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (z w : ℕ) :
    width G B₁ z w ≤ width G B₂ z w := by
  unfold width
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB)))

private lemma capUnitReal_nonneg (G : Row) (B z w f H : ℕ) :
    0 ≤ capUnitReal G B z w f H := by
  unfold capUnitReal
  positivity

private lemma capUnitReal_mono_B (G : Row) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (z w f H : ℕ) :
    capUnitReal G B₁ z w f H ≤ capUnitReal G B₂ z w f H := by
  unfold capUnitReal
  have hw : ((width G B₁ z w + 1 : ℕ) : ℝ) ≤ ((width G B₂ z w + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (width_mono_B G hB z w) 1
  gcongr

private lemma scaled_deficitContReal_ge_walkCFZeroH01
    {unmarkedW markedW : ℕ → ℝ}
    (hu0 : ∀ h, 0 ≤ unmarkedW h) (hm0 : ∀ h, 0 ≤ markedW h)
    (hu2 : ∀ h, 2 ≤ h → (2 / 3 : ℝ) ≤ unmarkedW h)
    {B z w t : ℕ} (hB : level2075 ≤ B) (hf : turns .a z 41 ≤ 65) :
    ((walkCFZeroH01 level2075 z w (t + 360) : ℕ) : ℝ) ≤
      (densityScale : ℝ) * deficitContReal unmarkedW markedW (Whole.scheme .a) B z w t := by
  have h1 : deficitContReal weightsZeroH01 zeroMarkedWeight (Whole.scheme .a) level2075 z w t ≤
      deficitContReal unmarkedW markedW (Whole.scheme .a) B z w t := by
    unfold deficitContReal
    have hgrid : (Whole.scheme .a).grid = .a := rfl
    have hlen : (Whole.scheme .a).len = 41 := rfl
    have htip : (Whole.scheme .a).tip = 360 := rfl
    rw [hgrid, hlen, htip]
    apply sum_le_sum
    intro h _
    have hnn_u := walkReal_nonneg (capUnitReal_nonneg .a B z w (turns .a z 41))
      (Whole.scheme .a) z w 41 h false (t + 360)
    have hnn_m := walkReal_nonneg (capUnitReal_nonneg .a B z w (turns .a z 41))
      (Whole.scheme .a) z w 41 h true (t + 360)
    have hmono_B := walkReal_mono_seed
      (capUnitReal_mono_B .a hB z w (turns .a z 41)) (Whole.scheme .a) z w 41 h false (t + 360)
    have hnn_u0 := walkReal_nonneg (capUnitReal_nonneg .a level2075 z w (turns .a z 41))
      (Whole.scheme .a) z w 41 h false (t + 360)
    unfold weightsZeroH01 zeroMarkedWeight
    split_ifs with hh1
    · simp only [zero_mul, add_zero]
      exact add_nonneg (mul_nonneg (hu0 h) hnn_u) (mul_nonneg (hm0 h) hnn_m)
    · simp only [zero_mul, add_zero]
      have h23 : (2 / 3 : ℝ) ≤ unmarkedW h := hu2 h (by omega)
      have hprod : (2 / 3 : ℝ) *
          walkReal (capUnitReal .a level2075 z w (turns .a z 41)) (Whole.scheme .a) z w 41 h false
            (t + 360) ≤
          unmarkedW h *
            walkReal (capUnitReal .a B z w (turns .a z 41)) (Whole.scheme .a) z w 41 h false
              (t + 360) :=
        mul_le_mul h23 hmono_B hnn_u0 (hu0 h)
      linarith [mul_nonneg (hm0 h) hnn_m]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg densityScale))
  apply le_of_eq
  unfold walkCFZeroH01 deficitContReal weightsZeroH01 zeroMarkedWeight
  rw [sigma_eq, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro h _
  split_ifs with hh1
  · simp
  · simp only [zero_mul, add_zero]
    have hseed_eq : ∀ H,
        (densityScale : ℝ) * ((2 / 3 : ℝ) * capUnitReal .a level2075 z w (turns .a z 41) H) =
          ((capCF level2075 z w H : ℕ) : ℝ) := by
      intro H
      have hpow66 : (2 : ℝ) ^ 66 = (2 : ℝ) ^ (65 - turns .a z 41) * (2 : ℝ) ^ (turns .a z 41 + 1) := by
        rw [← pow_add, show (65 - turns .a z 41) + (turns .a z 41 + 1) = 66 by omega]
      rw [show (densityScale : ℝ) = 3 * (2 : ℝ) ^ 66 by norm_num [densityScale], hpow66]
      unfold capUnitReal capCF
      dsimp only
      push_cast
      have hne : (2 : ℝ) ^ (turns .a z 41 + 1) ≠ 0 := by positivity
      field_simp [hne]
    have hsc : (densityScale : ℝ) * ((2 / 3 : ℝ) *
        walkReal (capUnitReal .a level2075 z w (turns .a z 41))
          (Whole.scheme .a) z w 41 h false (t + 360)) =
        walkReal (fun H => ((capCF level2075 z w H : ℕ) : ℝ))
          (Whole.scheme .a) z w 41 h false (t + 360) := by
      rw [← mul_assoc, walkReal_scale]
      congr 1; funext H; rw [mul_assoc]; exact hseed_eq H
    change ((walkSeed (capCF level2075 z w) (Whole.scheme .a) z w 41 h false (t + 360) : ℕ) : ℝ) =
      (densityScale : ℝ) * ((2 / 3 : ℝ) *
        walkReal (capUnitReal .a level2075 z w (turns .a z 41))
          (Whole.scheme .a) z w 41 h false (t + 360))
    rw [hsc, walkReal_nat_cast]

/-- Uniform upper bound `n` on `densityScale * checkContReal unmarkedW markedW (Whole.scheme .a) B z cs`
    over ALL levels `B ≥ 2075 * 2^60`, ALL nonnegative survival profiles with `unmarkedW h ≥ 2/3`
    on `h ≥ 2`, and ALL target assignments `cs` on endpoint sequence `ws`. -/
def UpperCF (z : ℕ) (ws : List ℕ) (n : ℕ) : Prop :=
  ∀ (unmarkedW markedW : ℕ → ℝ),
    (∀ h, 0 ≤ unmarkedW h) →
    (∀ h, 0 ≤ markedW h) →
    (∀ h, 2 ≤ h → (2 / 3 : ℝ) ≤ unmarkedW h) →
    ∀ B ≥ level2075,
    ∀ cs : List (ℕ × ℕ),
      cs.map Prod.fst = ws →
      (densityScale : ℝ) * checkContReal unmarkedW markedW (Whole.scheme .a) B z cs ≤ (n : ℝ)

lemma finishCF {z : ℕ} : UpperCF z [] 0 := by
  intro unmarkedW markedW _ _ _ B _ cs hmap
  cases cs with
  | nil => simp [checkContReal]
  | cons _ _ => simp at hmap

lemma joinCF {z w c_opt c_prev rest n : ℕ} {ws : List ℕ}
    (e : pairCF level2075 z w = (c_opt, c_prev))
    (hrest : UpperCF w ws rest)
    (test : turns .a z 41 ≤ 65 ∧
      width .a level2075 z w + 1 ≤ 128 * 2 ^ (turns .a z 41 + 1) ∧
      c_opt ≤ densityScale * (w - z) * 4608 ∧
      c_opt - c_prev ≤ densityScale * (w - z) ∧
      densityScale * (w - z) * 4608 - c_opt + rest ≤ n) :
    UpperCF z (w :: ws) n := by
  obtain ⟨hf, hs, hc_le, hslope, hsum_le⟩ := test
  have he1 : extractCF (polyCFZeroH01 level2075 z w) 4608 = c_opt := by
    unfold pairCF at e; exact (Prod.mk.inj e).1
  have he2 : extractCF (polyCFZeroH01 level2075 z w) 4607 = c_prev := by
    unfold pairCF at e; exact (Prod.mk.inj e).2
  have hw_opt : walkCFZeroH01 level2075 z w 4608 = c_opt := by
    rw [← extractCF_polyCFZeroH01_eq hf hs 4608 le_rfl, he1]
  have hw_prev : walkCFZeroH01 level2075 z w 4607 = c_prev := by
    rw [← extractCF_polyCFZeroH01_eq hf hs 4607 (by decide), he2]
  intro unmarkedW markedW hu0 hm0 hu2 B hB cs hmap
  cases cs with
  | nil => simp at hmap
  | cons hd tl =>
    rcases hd with ⟨w', t⟩
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨hw', hmap_tl⟩ := hmap
    subst w'
    rw [checkContReal]
    split
    · rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have ht : t + 360 ≤ 4608 := hok.2
      rw [mul_add]
      have htail := hrest unmarkedW markedW hu0 hm0 hu2 B hB tl hmap_tl
      have hcell : (densityScale : ℝ) *
          scoreContReal unmarkedW markedW (Whole.scheme .a) B z w t ≤
          ((densityScale * (w - z) * 4608 - c_opt : ℕ) : ℝ) := by
        unfold scoreContReal
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg densityScale), mul_zero]
        apply max_le
        · exact Nat.cast_nonneg _
        have hdef := scaled_deficitContReal_ge_walkCFZeroH01 hu0 hm0 hu2 hB hf (w := w) (t := t)
        have hconv := walkCFZeroH01_sub_le level2075 z w ht
        rw [hw_opt, hw_prev] at hconv
        have hconv2 : c_opt ≤ walkCFZeroH01 level2075 z w (t + 360) +
            (4608 - (t + 360)) * (densityScale * (w - z)) :=
          hconv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hslope) _)
        have hnat_ineq : densityScale * (w - z) * (t + 360) + c_opt ≤
            walkCFZeroH01 level2075 z w (t + 360) + densityScale * (w - z) * 4608 := by
          have hsplit : (4608 - (t + 360)) * (densityScale * (w - z)) +
              densityScale * (w - z) * (t + 360) = densityScale * (w - z) * 4608 := by
            rw [mul_comm (4608 - (t + 360)), ← mul_add, Nat.sub_add_cancel ht]
          omega
        have hreal_ineq : ((densityScale * (w - z) * (t + 360) : ℕ) : ℝ) + (c_opt : ℝ) ≤
            ((walkCFZeroH01 level2075 z w (t + 360) : ℕ) : ℝ) +
              ((densityScale * (w - z) * 4608 : ℕ) : ℝ) := by
          exact_mod_cast hnat_ineq
        have htip : (Whole.scheme .a).tip = 360 := rfl
        rw [htip, Nat.cast_sub hc_le]
        push_cast at hreal_ineq hdef ⊢
        rw [mul_sub, ← mul_assoc]
        linarith [hdef, hreal_ineq]
      have hsum_real : ((densityScale * (w - z) * 4608 - c_opt : ℕ) : ℝ) + (rest : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hsum_le
      linarith
    · simp

/-! ### Kernel Certificates for the 42 Counterfactual Continuous-Density Row A Cells -/

section CounterfactualCellBounds

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem cellCF41 :
    pairCF level2075 70648708572 72057431991 = (40637882020887103124753000766528, 40483710575779681846808385957744) := by
  decide +kernel

private theorem cellCF40 :
    pairCF level2075 69239985153 70648708572 = (39497731967592338001605889469976, 39347704883163076940789594736640) := by
  decide +kernel

private theorem cellCF39 :
    pairCF level2075 67831261734 69239985153 = (38406630589493898862723690794072, 38260543117982069890353864025824) := by
  decide +kernel

private theorem cellCF38 :
    pairCF level2075 65230890664 67831261734 = (77112977211550533590239292545712, 76817578919865610603077073152422) := by
  decide +kernel

private theorem cellCF37 :
    pairCF level2075 63822167245 65230890664 = (34024739515518759458633116616264, 33894584946077391288647753573492) := by
  decide +kernel

private theorem cellCF36 :
    pairCF level2075 62413443826 63822167245 = (32946017013310598647194515136188, 32819805218279225791311769194038) := by
  decide +kernel

private theorem cellCF35 :
    pairCF level2075 59813072756 62413443826 = (59206404362967054489960300023900, 58978856849183391887741627762980) := by
  decide +kernel

private theorem cellCF34 :
    pairCF level2075 58404349337 59813072756 = (34706891782686625080164720940414, 34574359924269867817916202203838) := by
  decide +kernel

private theorem cellCF33 :
    pairCF level2075 56995625918 58404349337 = (33472478146828207820164647637210, 33344479335593134948644470854690) := by
  decide +kernel

private theorem cellCF32 :
    pairCF level2075 55586902499 56995625918 = (32472137998141825049287986342264, 32347808459596578735064855531662) := by
  decide +kernel

private theorem cellCF31 :
    pairCF level2075 52986531429 55586902499 = (72596794505097338198009401022268, 72317636566632019075623861883284) := by
  decide +kernel

private theorem cellCF30 :
    pairCF level2075 51577808010 52986531429 = (31747484306330366640229037091456, 31625681496693614945329420490496) := by
  decide +kernel

private theorem cellCF29 :
    pairCF level2075 50169084591 51577808010 = (30572165650366059975866615814216, 30454623422061798618989782926012) := by
  decide +kernel

private theorem cellCF28 :
    pairCF level2075 47568713521 50169084591 = (55923073493536215284156921156550, 55706635102408679229688010468494) := by
  decide +kernel

private theorem cellCF27 :
    pairCF level2075 46159990102 47568713521 = (26568199697253155823751282482472, 26465310489116450862718577038336) := by
  decide +kernel

private theorem cellCF26 :
    pairCF level2075 44751266683 46159990102 = (25490032246977242158642075165056, 25391183769703846505110848175440) := by
  decide +kernel

private theorem cellCF25 :
    pairCF level2075 43342543264 44751266683 = (24589934780857784293476584207572, 24494444733253103854129584999724) := by
  decide +kernel

private theorem cellCF24 :
    pairCF level2075 40742172194 43342543264 = (70816665993309528936669695016000, 70545917695391901187622932356330) := by
  decide +kernel

private theorem cellCF23 :
    pairCF level2075 39333448775 40742172194 = (31005447074758162401125558027892, 30887234217372749738515736854758) := by
  decide +kernel

private theorem cellCF22 :
    pairCF level2075 37924725356 39333448775 = (29993528856563538243694602519240, 29878962842331834451123617129750) := by
  decide +kernel

private theorem cellCF21 :
    pairCF level2075 35324354286 37924725356 = (58290201778492773817085736393322, 58065450620490206047380316382898) := by
  decide +kernel

private theorem cellCF20 :
    pairCF level2075 33915630867 35324354286 = (25707335958482364472932834133920, 25608257590692801072425372301150) := by
  decide +kernel

private theorem cellCF19 :
    pairCF level2075 32506907448 33915630867 = (24741699989849725977520329096162, 24646181777874817301865797448356) := by
  decide +kernel

private theorem cellCF18 :
    pairCF level2075 29906536378 32506907448 = (44081960345390692691182509250716, 43911279497446570397634862713264) := by
  decide +kernel

private theorem cellCF17 :
    pairCF level2075 28497812959 29906536378 = (29985357422316636391086541899382, 29871407356191469272403781681506) := by
  decide +kernel

private theorem cellCF16 :
    pairCF level2075 27089089540 28497812959 = (28950893860170349066884928285912, 28840695567203462055454595278884) := by
  decide +kernel

private theorem cellCF15 :
    pairCF level2075 25680366121 27089089540 = (28065485337284727027446612769270, 27958486641210584440600987873080) := by
  decide +kernel

private theorem cellCF14 :
    pairCF level2075 23079995051 25680366121 = (58797687737628098504143059863772, 58571786316273537512859640667820) := by
  decide +kernel

private theorem cellCF13 :
    pairCF level2075 21671271632 23079995051 = (25589953059084883210304515799958, 25491854136105104590259295618288) := by
  decide +kernel

private theorem cellCF12 :
    pairCF level2075 20262548213 21671271632 = (24605692775959797298260851230226, 24511179739204948290436190635406) := by
  decide +kernel

private theorem cellCF11 :
    pairCF level2075 17662177143 20262548213 = (44350654658383054147223862860338, 44179276849136847779264329966736) := by
  decide +kernel

private theorem cellCF10 :
    pairCF level2075 16253453724 17662177143 = (22442588371881561241903953287904, 22356194420080998338687952835296) := by
  decide +kernel

private theorem cellCF9 :
    pairCF level2075 14844730305 16253453724 = (21507647248311914800662498259456, 21424715218550341371052735607680) := by
  decide +kernel

private theorem cellCF8 :
    pairCF level2075 13436006886 14844730305 = (20717041066039881354865953756900, 20637039204975930450812155455264) := by
  decide +kernel

private theorem cellCF7 :
    pairCF level2075 10835635816 13436006886 = (53173786832536867600329079201134, 52968793274623080453544237137186) := by
  decide +kernel

private theorem cellCF6 :
    pairCF level2075 9426912397 10835635816 = (22912364975356976338028720577540, 22824184144229153472165052780164) := by
  decide +kernel

private theorem cellCF5 :
    pairCF level2075 8018188978 9426912397 = (21959253160347256092431982569736, 21874526818126577371566628064316) := by
  decide +kernel

private theorem cellCF4 :
    pairCF level2075 5417817908 8018188978 = (41349752607955965898098361790616, 41188615542293776479514926185672) := by
  decide +kernel

private theorem cellCF3 :
    pairCF level2075 4009094489 5417817908 = (18334944587842141611460659955836, 18263474937019170448940220293112) := by
  decide +kernel

private theorem cellCF2 :
    pairCF level2075 2600371070 4009094489 = (17477189014488455437861800038000, 17408923134359618806625260172900) := by
  decide +kernel

private theorem cellCF1 :
    pairCF level2075 1191647651 2600371070 = (16679715184224846563847373561088, 16614392118817502161123232847292) := by
  decide +kernel

private theorem cellCF0 :
    pairCF level2075 0 1191647651 = (16157645169313111408204045312032, 16095762827161320588167518870176) := by
  decide +kernel

private lemma upperCF41 :
    UpperCF 70648708572 [72057431991] 1396303901603245308814286984504256 :=
  joinCF cellCF41 finishCF (by decide +kernel)

private lemma upperCF40 :
    UpperCF 69239985153 [70648708572, 72057431991] 2793747953259785382751721080305064 :=
  joinCF cellCF40 upperCF41 (by decide +kernel)

private lemma upperCF39 :
    UpperCF 67831261734 [69239985153, 70648708572, 72057431991] 4192283106294423895828037374781776 :=
  joinCF cellCF39 upperCF40 (by decide +kernel)

private lemma upperCF38 :
    UpperCF 65230890664 [67831261734, 69239985153, 70648708572, 72057431991] 6767629648825118577127352055975584 :=
  joinCF cellCF38 upperCF39 (by decide +kernel)

private lemma upperCF37 :
    UpperCF 63822167245 [65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 8170546692933732229607758924630104 :=
  joinCF cellCF37 upperCF38 (by decide +kernel)

private lemma upperCF36 :
    UpperCF 62413443826 [63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 9574542459544554042899604394764700 :=
  joinCF cellCF36 upperCF37 (by decide +kernel)

private lemma upperCF35 :
    UpperCF 59813072756 [62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 12167795574923832203299198068480320 :=
  joinCF cellCF35 upperCF36 (by decide +kernel)

private lemma upperCF34 :
    UpperCF 58404349337 [59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 13570030466765277990158073332810690 :=
  joinCF cellCF34 upperCF35 (by decide +kernel)

private lemma upperCF33 :
    UpperCF 56995625918 [58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 14973499772242582194276948670444264 :=
  joinCF cellCF33 upperCF34 (by decide +kernel)

private lemma upperCF32 :
    UpperCF 55586902499 [56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 16377969417868572781166700669372784 :=
  joinCF cellCF32 upperCF33 (by decide +kernel)

private lemma upperCF31 :
    UpperCF 52986531429 [55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 18957832143105720657858245242090036 :=
  joinCF cellCF31 upperCF32 (by decide +kernel)

private lemma upperCF30 :
    UpperCF 51577808010 [52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 20363026442423522703157056190269364 :=
  joinCF cellCF30 upperCF31 (by decide +kernel)

private lemma upperCF29 :
    UpperCF 50169084591 [51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 21769396060397289055120229559725932 :=
  joinCF cellCF29 upperCF30 (by decide +kernel)

private lemma upperCF28 :
    UpperCF 47568713521 [50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 24365932506645998054725626612308902 :=
  joinCF cellCF28 upperCF29 (by decide +kernel)

private lemma upperCF27 :
    UpperCF 46159990102 [47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 25776306090572877310840915315097214 :=
  joinCF cellCF27 upperCF28 (by decide +kernel)

private lemma upperCF26 :
    UpperCF 44751266683 [46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 27187757841950032480621313225202942 :=
  joinCF cellCF26 upperCF27 (by decide +kernel)

private lemma upperCF25 :
    UpperCF 43342543264 [44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 28600109690793307108266876626266154 :=
  joinCF cellCF25 upperCF26 (by decide +kernel)

private lemma upperCF24 :
    UpperCF 40742172194 [43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 31181752544542242794219760904989674 :=
  joinCF cellCF24 upperCF25 (by decide +kernel)

private lemma upperCF23 :
    UpperCF 39333448775 [40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 32587688881091617043757675332232566 :=
  joinCF cellCF23 upperCF24 (by decide +kernel)

private lemma upperCF22 :
    UpperCF 37924725356 [39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 33994637135859185917453020714984110 :=
  joinCF cellCF22 upperCF23 (by decide +kernel)

private lemma upperCF21 :
    UpperCF 35324354286 [37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 36588806453822938358525488952330308 :=
  joinCF cellCF21 upperCF22 (by decide +kernel)

private lemma upperCF20 :
    UpperCF 33915630867 [35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 38000040901488588405991596103467172 :=
  joinCF cellCF20 upperCF21 (by decide +kernel)

private lemma upperCF19 :
    UpperCF 32506907448 [33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 39412240985122871091953115759641794 :=
  joinCF cellCF19 upperCF20 (by decide +kernel)

private lemma upperCF18 :
    UpperCF 29906536378 [32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 42020618544519725614151487224130598 :=
  joinCF cellCF18 upperCF19 (by decide +kernel)

private lemma upperCF17 :
    UpperCF 28497812959 [29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 43427574970721541389699440667502000 :=
  joinCF cellCF17 upperCF18 (by decide +kernel)

private lemma upperCF16 :
    UpperCF 27089089540 [28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 44835565860485503452571595724486872 :=
  joinCF cellCF16 upperCF17 (by decide +kernel)

private lemma upperCF15 :
    UpperCF 25680366121 [27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 46244442158772351137483189096988386 :=
  joinCF cellCF15 upperCF16 (by decide +kernel)

private lemma upperCF14 :
    UpperCF 23079995051 [25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 48838103990776968253868600010864134 :=
  joinCF cellCF14 upperCF15 (by decide +kernel)

private lemma upperCF13 :
    UpperCF 21671271632 [23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 50249455821342015782597335480334960 :=
  joinCF cellCF13 upperCF14 (by decide +kernel)

private lemma upperCF12 :
    UpperCF 20262548213 [21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 51661791912190188397238114614375518 :=
  joinCF cellCF12 upperCF13 (by decide +kernel)

private lemma upperCF11 :
    UpperCF 17662177143 [20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 54269900777274050557980444725254700 :=
  joinCF cellCF11 upperCF12 (by decide +kernel)

private lemma upperCF10 :
    UpperCF 16253453724 [17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 55684399972526301408677580757237580 :=
  joinCF cellCF10 upperCF11 (by decide +kernel)

private lemma upperCF9 :
    UpperCF 14844730305 [16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 57099834108902121905815958244248908 :=
  joinCF cellCF9 upperCF10 (by decide +kernel)

private lemma upperCF8 :
    UpperCF 13436006886 [14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 58516058851460214436400132275762792 :=
  joinCF cellCF8 upperCF9 (by decide +kernel)

private lemma upperCF7 :
    UpperCF 10835635816 [13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 61115344584369922783689357170301178 :=
  joinCF cellCF7 upperCF8 (by decide +kernel)

private lemma upperCF6 :
    UpperCF 9426912397 [10835635816, 13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 62529374003018698219290368434994422 :=
  joinCF cellCF6 upperCF7 (by decide +kernel)

private lemma upperCF5 :
    UpperCF 8018188978 [9426912397, 10835635816, 13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 63944356533482483375136976437695470 :=
  joinCF cellCF5 upperCF6 (by decide +kernel)

private lemma upperCF4 :
    UpperCF 5417817908 [8018188978, 9426912397, 10835635816, 13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 66555466300616772624128432049644374 :=
  joinCF cellCF4 upperCF5 (by decide +kernel)

private lemma upperCF3 :
    UpperCF 4009094489 [5417817908, 8018188978, 9426912397, 10835635816, 13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 67974073139653062894456011374959322 :=
  joinCF cellCF3 upperCF4 (by decide +kernel)

private lemma upperCF2 :
    UpperCF 2600371070 [4009094489, 5417817908, 8018188978, 9426912397, 10835635816, 13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 69393537734262706850957189560192106 :=
  joinCF cellCF2 upperCF3 (by decide +kernel)

private lemma upperCF1 :
    UpperCF 1191647651 [2600371070, 4009094489, 5417817908, 8018188978, 9426912397, 10835635816, 13436006886, 14844730305, 16253453724, 17662177143, 20262548213, 21671271632, 23079995051, 25680366121, 27089089540, 28497812959, 29906536378, 32506907448, 33915630867, 35324354286, 37924725356, 39333448775, 40742172194, 43342543264, 44751266683, 46159990102, 47568713521, 50169084591, 51577808010, 52986531429, 55586902499, 56995625918, 58404349337, 59813072756, 62413443826, 63822167245, 65230890664, 67831261734, 69239985153, 70648708572, 72057431991] 70813799802702614416332382171901802 :=
  joinCF cellCF1 upperCF2 (by decide +kernel)

private lemma upperCF0 :
    UpperCF 0 rowAEndpoints 72013159893651414107874692115058506 :=
  joinCF cellCF0 upperCF1 (by decide +kernel)

end CounterfactualCellBounds

/-- Continuous-density net excess `needContReal` over the 42 Row A cells after subtracting
    the exact boundary overhead `2 * len * top + (Q + len) * tip` (`= 26,029,258,844,376`)
    of `Whole.scheme .a`. -/
noncomputable def needContReal (unmarkedW markedW : ℕ → ℝ) (B : ℕ) (cs : List (ℕ × ℕ)) : ℝ :=
  let C := Whole.scheme .a
  checkContReal unmarkedW markedW C B 0 cs -
    ((2 * C.len * C.top + (C.grid.den + C.len) * C.tip : ℕ) : ℝ)

/-- **`Claim C08` Entry-Deletion Counterfactual Barrier Theorem**:
    On the canonical 42-slot Row A whole-window scheme (`Whole.scheme .a`), even under idealized
    continuous density (zero `+1` progression/mod-3 rounding slack), for **every** nonnegative
    entry-weight profile `(unmarkedW, markedW)` with `unmarkedW h ≥ 2/3` on `h ≥ 2` (including
    100% deletion of `h ≤ 1` survivals and depth-`d` `1/3` survival on `h ≤ 1`), **every**
    `B ≥ 2075 * 2 ^ 60`, and **every** choice of cell targets `cs` on `rowAEndpoints`:
    1. `densityScale * needContReal unmarkedW markedW B cs ≤ 66270907778459791768193755990839114`
       (`needContReal ≤ 299,379,425,380,103.52`).
    2. For all `B ≤ 2077 * 2 ^ 60` (and in particular at Bařina's `B = 2075 * 2 ^ 60`), both the
       unattenuated exact-`Real.log 2` Row A budget inequality and the `WindowCover` attenuated
       Row A budget inequality strictly fail (`achieved < slots * S * Q / 2`).
    3. Any `B ≥ 2075 * 2 ^ 60` closing even the unattenuated continuous-density Row A budget
       satisfies `(2077728 / 1000 : ℝ) * 2 ^ 60 < (B : ℝ)` (`> 2077 * 2 ^ 60 > 2075 * 2 ^ 60`). -/
theorem c08_entry_deletion_barrier
    (unmarkedW markedW : ℕ → ℝ)
    (hu0 : ∀ h, 0 ≤ unmarkedW h) (hm0 : ∀ h, 0 ≤ markedW h)
    (hu2 : ∀ h, 2 ≤ h → (2 / 3 : ℝ) ≤ unmarkedW h)
    (B : ℕ) (hB_lo : level2075 ≤ B) (cs : List (ℕ × ℕ))
    (hcs : cs.map Prod.fst = rowAEndpoints) :
    (densityScale : ℝ) * needContReal unmarkedW markedW B cs ≤ 66270907778459791768193755990839114 ∧
    (B ≤ 2077 * 2 ^ 60 →
      (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
        needContReal unmarkedW markedW B cs) * Real.log 2 <
        ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 ∧
      Grid.weight *
        (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
          needContReal unmarkedW markedW B cs) * (69314718 / 10 ^ 8) <
        ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2) ∧
    (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 ≤
      (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
        needContReal unmarkedW markedW B cs) * Real.log 2 →
      (2077728 / 1000 : ℝ) * 2 ^ 60 < (B : ℝ)) := by
  have hchk := upperCF0 unmarkedW markedW hu0 hm0 hu2 B hB_lo cs hcs
  have hneed_scaled :
      (densityScale : ℝ) * needContReal unmarkedW markedW B cs ≤ 66270907778459791768193755990839114 := by
    unfold needContReal
    rw [mul_sub]
    norm_num [Whole.scheme, Scheme.len, Scheme.last, Row.den, Q, densityScale] at hchk ⊢
    linarith
  have hd_pos : (0 : ℝ) < densityScale := by norm_num [densityScale]
  have hneed_le : needContReal unmarkedW markedW B cs ≤
      (66270907778459791768193755990839114 : ℝ) / (densityScale : ℝ) :=
    (le_div_iff₀ hd_pos).mpr (by simpa [mul_comm] using hneed_scaled)
  have hdelta_pos : 0 < Row.a.delta := (tiny .a).1
  have hdelta_hi : Row.a.delta <
      114208327604 * (69314718055994530941723212145818 / 10 ^ 32 : ℝ) -
        72057431991 * (109861228866810969139524523692252 / 10 ^ 32 : ℝ) := by
    unfold Row.delta
    norm_num [Row.num, Row.den, P, Q]
    linarith only [log_two_lt, log_three_gt]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hneed_scaled, ?_, ?_⟩
  · intro hB_hi
    have hB_real : (B : ℝ) ≤ (2077 * 2 ^ 60 : ℝ) := by exact_mod_cast hB_hi
    have hBdelta : (B : ℝ) * Row.a.delta ≤
        (2077 * 2 ^ 60 : ℝ) *
          (114208327604 * (69314718055994530941723212145818 / 10 ^ 32 : ℝ) -
            72057431991 * (109861228866810969139524523692252 / 10 ^ 32 : ℝ)) := by
      have h1 : (B : ℝ) * Row.a.delta ≤ (2077 * 2 ^ 60 : ℝ) * Row.a.delta :=
        mul_le_mul_of_nonneg_right hB_real hdelta_pos.le
      have h2 : (2077 * 2 ^ 60 : ℝ) * Row.a.delta ≤ _ :=
        mul_le_mul_of_nonneg_left hdelta_hi.le (by positivity)
      exact h1.trans h2
    have hsum_upper :
        ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
          needContReal unmarkedW markedW B cs ≤
        42 * 576 * (3 * (2077 * 2 ^ 60 : ℝ) *
          (114208327604 * (69314718055994530941723212145818 / 10 ^ 32 : ℝ) -
            72057431991 * (109861228866810969139524523692252 / 10 ^ 32 : ℝ))) +
          (66270907778459791768193755990839114 : ℝ) / (densityScale : ℝ) := by
      norm_num [Whole.scheme, Scheme.slots, Scheme.len, Scheme.last]
      linarith
    have hunatt :
        (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
          needContReal unmarkedW markedW B cs) * Real.log 2 <
          ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 := by
      have hmul1 := mul_le_mul_of_nonneg_right hsum_upper hln2_pos.le
      norm_num [Whole.scheme, Scheme.slots, Scheme.len, Scheme.last, Q, densityScale] at hmul1 ⊢
      linarith only [hmul1, log_two_lt]
    refine ⟨hunatt, ?_⟩
    by_cases hpos_sum : 0 ≤
        ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
          needContReal unmarkedW markedW B cs
    · have hw_le : Grid.weight ≤ 1 := by norm_num [Grid.weight]
      have hc_lt : (69314718 / 10 ^ 8 : ℝ) ≤ Real.log 2 := by linarith only [log_two_gt]
      have hatt_le :
          Grid.weight *
            (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
              needContReal unmarkedW markedW B cs) * (69314718 / 10 ^ 8) ≤
          (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
            needContReal unmarkedW markedW B cs) * Real.log 2 := by
        have h1 : Grid.weight *
            (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
              needContReal unmarkedW markedW B cs) ≤
            ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
              needContReal unmarkedW markedW B cs := by
          nlinarith
        exact mul_le_mul h1 hc_lt (by positivity) hpos_sum
      exact hatt_le.trans_lt hunatt
    · have hneg_sum :
          ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
            needContReal unmarkedW markedW B cs < 0 :=
        lt_of_not_ge hpos_sum
      have hw_pos : 0 < Grid.weight := by norm_num [Grid.weight]
      have hneg : Grid.weight *
          (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
            needContReal unmarkedW markedW B cs) * (69314718 / 10 ^ 8) < 0 := by
        nlinarith [hneg_sum, hw_pos]
      have hrhs_pos : (0 : ℝ) < ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 := by
        norm_num [Whole.scheme, Scheme.slots, Scheme.len, Scheme.last, Q]
      exact hneg.trans hrhs_pos
  · intro hclose
    have hpos_sum : 0 <
        ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
          needContReal unmarkedW markedW B cs := by
      by_contra! hle0
      have h1 : (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S *
          (3 * (B : ℝ) * Row.a.delta) + needContReal unmarkedW markedW B cs) * Real.log 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle0 hln2_pos.le
      norm_num [Whole.scheme, Scheme.slots, Scheme.len, Scheme.last, Q] at hclose h1
      linarith
    have hmul_ln2 :
        (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
          needContReal unmarkedW markedW B cs) * Real.log 2 <
        (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
          needContReal unmarkedW markedW B cs) *
          (69314718055994530941723212145818 / 10 ^ 32 : ℝ) :=
      mul_lt_mul_of_pos_left log_two_lt hpos_sum
    have hB_pos : (0 : ℝ) < B := by
      have : 0 < B := lt_of_lt_of_le (by decide : 0 < level2075) hB_lo
      exact_mod_cast this
    have hBdelta_lt : (B : ℝ) * Row.a.delta <
        (B : ℝ) *
          (114208327604 * (69314718055994530941723212145818 / 10 ^ 32 : ℝ) -
            72057431991 * (109861228866810969139524523692252 / 10 ^ 32 : ℝ)) :=
      mul_lt_mul_of_pos_left hdelta_hi hB_pos
    norm_num [Whole.scheme, Scheme.slots, Scheme.len, Scheme.last, Q, densityScale] at hclose hmul_ln2 hneed_le ⊢
    linarith only [hclose, hmul_ln2, hneed_le, hBdelta_lt]

/-- Specialization of `c08_entry_deletion_barrier` to **100% deletion of `h ≤ 1` entry survivals**
    (`weightsZeroH01`) at Bařina's `B = 2075 * 2 ^ 60`: for every target list `cs` on the 42
    canonical Row A cells, both the unattenuated and attenuated Row A budget inequalities fail. -/
theorem c08_entry_zero_h01_barrier_2075
    (cs : List (ℕ × ℕ)) (hcs : cs.map Prod.fst = rowAEndpoints) :
    (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (level2075 : ℝ) * Row.a.delta) +
      needContReal weightsZeroH01 zeroMarkedWeight level2075 cs) * Real.log 2 <
      ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 ∧
    Grid.weight *
      (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (level2075 : ℝ) * Row.a.delta) +
        needContReal weightsZeroH01 zeroMarkedWeight level2075 cs) * (69314718 / 10 ^ 8) <
      ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 :=
  (c08_entry_deletion_barrier weightsZeroH01 zeroMarkedWeight
    (fun h => by unfold weightsZeroH01; split_ifs <;> norm_num)
    (fun _ => le_rfl)
    (fun h hh => by unfold weightsZeroH01; rw [if_neg (by omega)])
    level2075 le_rfl cs hcs).2.1 (by decide +kernel)

/-- Specialization of `c08_entry_deletion_barrier` to **depth-`d` `1/3` entry survival on `h ≤ 1`**
    (both unmarked `weightsThirdH01` and marked `markedThirdH01`) at `B = 2075 * 2 ^ 60`. -/
theorem c08_entry_third_h01_barrier_2075
    (cs : List (ℕ × ℕ)) (hcs : cs.map Prod.fst = rowAEndpoints) :
    (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (level2075 : ℝ) * Row.a.delta) +
      needContReal weightsThirdH01 zeroMarkedWeight level2075 cs) * Real.log 2 <
      ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 ∧
    (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (level2075 : ℝ) * Row.a.delta) +
      needContReal weightsZeroH01 markedThirdH01 level2075 cs) * Real.log 2 <
      ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 :=
  ⟨(c08_entry_deletion_barrier weightsThirdH01 zeroMarkedWeight
    (fun h => by unfold weightsThirdH01; split_ifs <;> norm_num)
    (fun _ => le_rfl)
    (fun h hh => by unfold weightsThirdH01; rw [if_neg (by omega)])
    level2075 le_rfl cs hcs).2.1 (by decide +kernel) |>.1,
   (c08_entry_deletion_barrier weightsZeroH01 markedThirdH01
    (fun h => by unfold weightsZeroH01; split_ifs <;> norm_num)
    (fun h => by unfold markedThirdH01; split_ifs <;> norm_num)
    (fun h hh => by unfold weightsZeroH01; rw [if_neg (by omega)])
    level2075 le_rfl cs hcs).2.1 (by decide +kernel) |>.1⟩

/-- Continuous-density Row A floor under 100% `h ≤ 1` entry deletion: any `B ≥ 2075 * 2 ^ 60`
    closing the 42-cell Row A continuous budget satisfies `(2077728 / 1000 : ℝ) * 2 ^ 60 < (B : ℝ)`
    and `2077 * 2 ^ 60 < B`. -/
theorem c08_entry_deletion_continuous_floor_gt_2077
    (B : ℕ) (hB : level2075 ≤ B) (cs : List (ℕ × ℕ)) (hcs : cs.map Prod.fst = rowAEndpoints)
    (hclose : ((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * Q / 2 ≤
      (((Whole.scheme .a).slots : ℝ) * (Whole.scheme .a).S * (3 * (B : ℝ) * Row.a.delta) +
        needContReal weightsZeroH01 zeroMarkedWeight B cs) * Real.log 2) :
    (2077728 / 1000 : ℝ) * 2 ^ 60 < (B : ℝ) ∧ 2077 * 2 ^ 60 < B := by
  have hlt := (c08_entry_deletion_barrier weightsZeroH01 zeroMarkedWeight
    (fun h => by unfold weightsZeroH01; split_ifs <;> norm_num)
    (fun _ => le_rfl)
    (fun h hh => by unfold weightsZeroH01; rw [if_neg (by omega)])
    B hB cs hcs).2.2 hclose
  refine ⟨hlt, ?_⟩
  by_contra! hle
  have hreal : (B : ℝ) ≤ (2077 * 2 ^ 60 : ℝ) := by exact_mod_cast hle
  linarith

/-! ## Part 3: Downstream Open-Path & Full `T`-Cycle (`NoNontrivialCycles`) Composition -/

/-- Discharges `Collatz.Cycles.HercherCor29` unconditionally from `VerifiedBelow (2151 * 2 ^ 60)`. -/
theorem hercherCor29_of_verified_2151
    (hV : VerifiedBelow (2151 * 2 ^ 60)) : Collatz.Cycles.HercherCor29 := by
  intro n p hn hp hper
  have hodd := oddCount_ge_of_verified_rowA_refined hV hn hp hper
  omega

/-- Discharges `Collatz.Cycles.N13WindowBound` unconditionally from `VerifiedBelow (25505 * 2 ^ 60)`. -/
theorem n13WindowBound_of_verified_25505
    (hV : VerifiedBelow (25505 * 2 ^ 60)) : Collatz.Cycles.N13WindowBound := by
  intro n p t hn hp hper ht _ hL hKt
  exact (excludeBRefined hV hper
    (cycle_elem_ge_of_verified hV hn hp hper) ht hL hKt).elim

private lemma three_mul_corr_le_oddCount' {B z : ℕ} (hB : 0 < B)
    (hg : ∀ k, B ≤ T₁^[k] z) (m : ℕ) :
    3 * (B : ℝ) * corr z m ≤ (oddCount z m : ℝ) := by
  induction m with
  | zero => simp [corr, oddCount]
  | succ m ih =>
    rw [corr_succ, oddCount_succ, mul_add, Nat.cast_add]
    refine add_le_add ih ?_
    split_ifs with ho
    · have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have hge : (B : ℝ) ≤ ((T₁^[m] z : ℕ) : ℝ) := by exact_mod_cast hg m
      have hlt := (log_one_add_inv_three_mul_bounds hB' hge).2
      have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : (0 : ℝ) ≤ 3 * (B : ℝ))
      have hcancel : 3 * (B : ℝ) * (1 / (3 * (B : ℝ))) = 1 := by field_simp
      rw [ho, Nat.cast_one]
      linarith
    · have h0 : T₁^[m] z % 2 = 0 := by omega
      simp [h0]

private lemma oddCount_add' (x k l : ℕ) :
    oddCount x (k + l) = oddCount x k + oddCount (T₁^[k] x) l := by
  unfold oddCount
  rw [sum_range_add]
  simp only [add_comm k, Function.iterate_add_apply]

private lemma corr_add' (x k l : ℕ) :
    corr x (k + l) = corr x k + corr (T₁^[k] x) l := by
  unfold corr
  rw [sum_range_add]
  simp only [add_comm k, Function.iterate_add_apply]

private lemma corr_eq_zero_of_oddCount_eq_zero' (x m : ℕ) (h : oddCount x m = 0) :
    corr x m = 0 := by
  induction m with
  | zero => simp [corr]
  | succ m ih =>
    rw [oddCount_succ] at h
    rw [corr_succ, ih (by omega), if_neg (by omega), add_zero]

private lemma three_mul_corr_sub_le' {B y a b : ℕ} (hB : 0 < B)
    (hg : ∀ k, B ≤ T₁^[k] y) (hab : a ≤ b) :
    3 * (B : ℝ) * (corr y b - corr y a) ≤ (oddCount y b : ℝ) - (oddCount y a : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hc : corr y (a + m) - corr y a = corr (T₁^[a] y) m := by linarith [corr_add' y a m]
  have ho := oddCount_add' y a m
  have hg' : ∀ k, B ≤ T₁^[k] (T₁^[a] y) := fun k => by
    rw [← Function.iterate_add_apply]; exact hg _
  have hle := three_mul_corr_le_oddCount' hB hg' m
  have ho' : (oddCount y (a + m) : ℝ) = (oddCount y a : ℝ) + (oddCount (T₁^[a] y) m : ℝ) := by
    exact_mod_cast ho
  rw [hc]; linarith

private lemma err_diff_bounds' (G : Row) {B : ℕ} (hB : 0 < B)
    (hstep : (G.den : ℝ) < 3 * (B : ℝ) * (G.d + G.delta))
    {Δ m : ℝ} (hΔ0 : 0 ≤ Δ) (hm0 : 0 ≤ m) (hmlt : m < (G.den : ℝ))
    (h3B : 3 * (B : ℝ) * Δ ≤ m) :
    -G.delta < Δ - m * (G.delta / G.den) ∧ Δ - m * (G.delta / G.den) < G.d := by
  obtain ⟨hδ, _, _⟩ := tiny G
  have hden : (0 : ℝ) < G.den := by exact_mod_cast den_pos G
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have dq : (G.den : ℝ) * (G.delta / G.den) = G.delta := mul_div_cancel₀ _ hden.ne'
  have hs_pos : 0 < G.delta / G.den := div_pos hδ hden
  constructor
  · have hms : m * (G.delta / G.den) < G.delta :=
      (mul_lt_mul_of_pos_right hmlt hs_pos).trans_eq dq
    linarith
  · have hlin : m * (G.den : ℝ) < 3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) := by
      have hd := dpos G
      have hpos1 : 0 < ((G.den : ℝ) - m) * (3 * (B : ℝ) * G.d) :=
        mul_pos (by linarith) (by positivity)
      have hnonneg2 : 0 ≤ m * (3 * (B : ℝ) * (G.d + G.delta) - (G.den : ℝ)) :=
        mul_nonneg hm0 (by linarith)
      have hid : 3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) - m * (G.den : ℝ) =
          ((G.den : ℝ) - m) * (3 * (B : ℝ) * G.d) +
            m * (3 * (B : ℝ) * (G.d + G.delta) - (G.den : ℝ)) := by ring
      linarith
    have hmul_den : (3 * (B : ℝ) * Δ) * (G.den : ℝ) <
        (3 * (B : ℝ) * (G.d + m * (G.delta / G.den))) * (G.den : ℝ) := by
      have h1 : (3 * (B : ℝ) * Δ) * (G.den : ℝ) ≤ m * (G.den : ℝ) :=
        mul_le_mul_of_nonneg_right h3B hden.le
      have h2 : (3 * (B : ℝ) * (G.d + m * (G.delta / G.den))) * (G.den : ℝ) =
          3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) := by
        calc (3 * (B : ℝ) * (G.d + m * (G.delta / G.den))) * (G.den : ℝ)
            = 3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * ((G.den : ℝ) * (G.delta / G.den))) := by ring
          _ = 3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) := by rw [dq]
      linarith
    have h3B_lt : 3 * (B : ℝ) * Δ < 3 * (B : ℝ) * (G.d + m * (G.delta / G.den)) :=
      lt_of_mul_lt_mul_right hmul_den hden.le
    have hlt_sum : Δ < G.d + m * (G.delta / G.den) :=
      lt_of_mul_lt_mul_left h3B_lt (by positivity)
    linarith

private lemma makePath_of_level' (G : Row) {B n L : ℕ} (hB : 0 < B)
    (hc : oddCount n L = G.den)
    (hu : ∀ k, T₁^[k] n % 3 ≠ 0) (ha : 4 < B → ∀ k, ¬ ReachesOne (T₁^[k] n))
    (hstep : (G.den : ℝ) < 3 * (B : ℝ) * (G.d + G.delta))
    (hg : ∀ k, B ≤ T₁^[k] n) :
    ∃ A : Path G B, total B n L = ∑ i ∈ range G.den, (B : ℝ) / A.x i := by
  have hn : 0 < n := hB.trans_le (hg 0)
  have H (i : ℕ) : ∃ k, i < G.den → k < L ∧ oddCount n k = i ∧ T₁^[k] n % 2 = 1 := by
    by_cases hi : i < G.den
    · obtain ⟨k, hk⟩ := locate n L i (hc.symm ▸ hi)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose t ht using H
  let x := fun i => T₁^[t i] n
  have order {i j} (hi : i < G.den) (hj : j < G.den) (h : i < j) : t i < t j := by
    by_contra! h'
    have := monoCount n h'
    rw [(ht i hi).2.1, (ht j hj).2.1] at this
    omega
  have sumEq : total B n L = ∑ i ∈ range G.den, (B : ℝ) / x i := by
    rw [total, ← sum_filter]
    symm
    apply sum_bij (fun i _ => t i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (ht i (mem_range.mp hi)).1,
        (ht i (mem_range.mp hi)).2.2⟩
    · intro i hi j hj e
      exact (ht i (mem_range.mp hi)).2.1.symm.trans
        ((congrArg _ e).trans (ht j (mem_range.mp hj)).2.1)
    · intro k hk
      obtain ⟨hk, ho⟩ := mem_filter.mp hk
      have hh := monoCount n (show k + 1 ≤ L from mem_range.mp hk)
      rw [oddCount_succ, ho, hc] at hh
      refine ⟨oddCount n k, mem_range.mpr hh, ?_⟩
      obtain ⟨_, he, ha'⟩ := ht _ hh
      rcases lt_trichotomy (t (oddCount n k)) k with h | h | h
      · have := monoCount n (Nat.succ_le_of_lt h)
        rw [oddCount_succ, he, ha'] at this; omega
      · exact h
      · have := monoCount n (Nat.succ_le_of_lt h)
        rw [oddCount_succ, ho, he] at this; omega
    · intros; rfl
  have hd := dpos G
  obtain ⟨_, hdδ, _⟩ := tiny G
  let err := fun i : ℕ => corr n (t i) - (i : ℝ) * (G.delta / G.den)
  have dq : (G.den : ℝ) * (G.delta / G.den) = G.delta :=
    mul_div_cancel₀ _ (by cases G <;> norm_num [Row.den, Window.Q])
  have errBounds (i) (hi : i < G.den) : -G.delta < err i ∧ err i < G.d := by
    have hcorr0 : 0 ≤ corr n (t i) := by
      simpa [corr] using Grid.corr_mono hn (Nat.zero_le (t i))
    have h3B : 3 * (B : ℝ) * corr n (t i) ≤ (i : ℝ) := by
      have h := three_mul_corr_le_oddCount' hB hg (t i)
      rwa [(ht i hi).2.1] at h
    exact err_diff_bounds' G hB hstep hcorr0 (Nat.cast_nonneg i) (by exact_mod_cast hi) h3B
  have errDiffBounds {i j} (hi : i < G.den) (hj : j < G.den) (hij : i < j) :
      -G.delta < err j - err i ∧ err j - err i < G.d := by
    have hcorr_sub : 0 ≤ corr n (t j) - corr n (t i) :=
      sub_nonneg.mpr (Grid.corr_mono hn (order hi hj hij).le)
    have h3B : 3 * (B : ℝ) * (corr n (t j) - corr n (t i)) ≤ (j : ℝ) - (i : ℝ) := by
      have h := three_mul_corr_sub_le' hB hg (order hi hj hij).le
      rwa [(ht j hj).2.1, (ht i hi).2.1] at h
    have hij_real : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have hj_real : (j : ℝ) < (G.den : ℝ) := by exact_mod_cast hj
    have hdiff := err_diff_bounds' G hB hstep hcorr_sub (by linarith) (by linarith) h3B
    have heq : err j - err i =
        (corr n (t j) - corr n (t i)) - ((j : ℝ) - (i : ℝ)) * (G.delta / G.den) := by
      unfold err; ring
    rwa [← heq] at hdiff
  have hlog (i) (hi : i < G.den) :
      log (x i) = log n + ((i : ℝ) * G.num - t i * (G.den : ℝ)) * G.d + err i := by
    have he : log 3 = G.num * G.d - G.delta / G.den := by
      apply mul_left_cancel₀ (show (G.den : ℝ) ≠ 0 by cases G <;> norm_num [Row.den, Window.Q])
      rw [mul_sub, dq, mul_left_comm, qd G, Row.delta]; ring
    unfold x err
    rw [log_iterate_T₁ hn, (ht i hi).2.1, he, ← qd G]; ring
  let c := ⌈(log n - log B) / G.d⌉₊ + 1
  have h0 := sub_nonneg.mpr (log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
    (show (B : ℝ) ≤ n by exact_mod_cast (show B ≤ n from hg 0)))
  have cc : log n - log B + G.d ≤ (c : ℝ) * G.d ∧ (c : ℝ) * G.d ≤ log n - log B + 2 * G.d := by
    have h1 := (div_le_iff₀ hd).mp (Nat.le_ceil ((log n - log B) / G.d))
    have h2 := (lt_div_iff₀ hd).mp (show (⌈(log n - log B) / G.d⌉₊ : ℝ) - 1 <
      (log n - log B) / G.d by linarith [Nat.ceil_lt_add_one (div_nonneg h0 hd.le)])
    unfold c; push_cast; constructor <;> linarith
  let r := fun i : ℕ => (c + i * G.num) % G.den
  let h := fun i : ℕ => (c + i * G.num) / G.den - t i
  have nc (i) (hi : i < G.den) : t i ≤ (c + i * G.num) / G.den := by
    apply (Nat.le_div_iff_mul_le (den_pos G : 0 < G.den)).mpr
    suffices (t i : ℝ) * G.den ≤ c + (i : ℝ) * G.num by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hd
    have hm := log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
      (show (B : ℝ) ≤ x i by exact_mod_cast hg (t i))
    have he := hlog i hi
    have herr := (errBounds i hi).2
    linarith only [he, herr, cc.1, hm]
  have de (i) (hi : i < G.den) : r i + G.den * (h i + t i) = c + i * G.num := by
    unfold h r; rw [Nat.sub_add_cancel (nc i hi), Nat.mod_add_div]
  have ri : Set.InjOn r ↑(range G.den) := by
    intro i hi j hj e
    have em : c + i * G.num ≡ c + j * G.num [MOD G.den] := e
    exact (Nat.ModEq.cancel_right_of_coprime
      (by cases G <;> decide +kernel : Nat.Coprime G.den G.num)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) em)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have neq (i j) (hi : i < G.den) (hj : j < G.den) (hij : i < j) (eq : x i = x j) : False := by
    have he := hlog i hi
    rw [eq, hlog j hj] at he
    obtain ⟨hd_low, hd_high⟩ := errDiffBounds hi hj hij
    have eqn : i * G.num + t j * G.den = j * G.num + t i * G.den := by
      rcases lt_trichotomy (i * G.num + t j * G.den) (j * G.num + t i * G.den) with hl | hl | hl
      · have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
          (Nat.succ_le_of_lt hl)) hd.le
        push_cast at k; linarith only [he, hd_low, hd_high, hdδ, k]
      · exact hl
      · have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
          (Nat.succ_le_of_lt hl)) hd.le
        push_cast at k; linarith only [he, hd_low, hd_high, hdδ, k]
    apply hij.ne (ri (mem_range.mpr hi) (mem_range.mpr hj) _)
    unfold r
    have := congrArg (fun a => (c + a) % G.den) eqn
    simpa only [← add_assoc, Nat.add_mul_mod_self_right] using this
  refine ⟨⟨x, h, r, ?_, ri, ?_, fun i hi => (ht i hi).2.2, fun i _ => hg (t i),
    fun i _ h => ha h (t i), fun i _ => hu (t i),
    ?_, ?_⟩, sumEq⟩
  · apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (den_pos G : 0 < G.den))
    · rw [card_image_of_injOn ri]
  · intro i hi j hj eq
    exact le_antisymm
      (le_of_not_gt fun e => neq j i (mem_range.mp hj) (mem_range.mp hi) e eq.symm)
      (le_of_not_gt fun e => neq i j (mem_range.mp hi) (mem_range.mp hj) e eq)
  · intro i hi
    have h' : i < G.den := by omega
    obtain ⟨lt, st⟩ := between n (t i) (t (i + 1)) (ht i h').2.2
      (by rw [(ht i h').2.1, (ht _ hi).2.1])
    refine ⟨_, Nat.sub_pos_of_lt lt, st, ?_⟩
    have e1 := de i h'; have e2 := de _ hi
    refine Nat.add_right_cancel (m := G.den * t i) ?_
    rw [add_assoc, ← mul_add, add_assoc, Nat.sub_add_cancel lt.le, e2]
    rw [add_assoc (r i + G.num), ← mul_add, add_right_comm (r i), e1]; ring
  · intro i hi
    have e : (r i : ℝ) + G.den * ((h i : ℝ) + t i) = c + (i : ℝ) * G.num := by
      exact_mod_cast de i hi
    have e' := congrArg (fun z => z * G.d) e
    have he := hlog i hi
    obtain ⟨herr_gt, herr_lt⟩ := errBounds i hi
    rw [← qd G]
    constructor <;> linarith only [herr_gt, herr_lt, he, e', cc.1, cc.2, hdδ]

private lemma meanRefined_of_level {B n L need : ℕ} (C : Scheme) (cs : List (ℕ × ℕ)) (hB : 0 < B)
    (v : C.valid)
    (hcheck : need + 2 * C.len * C.top + (C.grid.den + C.len) * C.tip ≤ checkRefined C B 0 cs)
    (hv : C.inputs B) (hc : oddCount n L = C.grid.den)
    (hu : ∀ k, T₁^[k] n % 3 ≠ 0) (ha : 4 < B → ∀ k, ¬ ReachesOne (T₁^[k] n))
    (hstep : (C.grid.den : ℝ) < 3 * (B : ℝ) * (C.grid.d + C.grid.delta))
    (hg : ∀ k, B ≤ T₁^[k] n) :
    Grid.weight * (C.slots * C.S * total B n L + need) * (69314718 / 10 ^ 8) ≤
      (C.slots : ℝ) * C.S * C.grid.den / 2 := by
  obtain ⟨A, e⟩ := makePath_of_level' C.grid hB hc hu ha hstep hg
  have he := hcheck.trans (lowerRefined C A hv v hB cs)
  have hn : (need : ℝ) ≤ C.slots * ∑ i ∈ range C.grid.den, (C.raw A i : ℝ) := by
    exact_mod_cast (show need ≤ C.slots * ∑ i ∈ range C.grid.den, C.raw A i by omega)
  have hraw (i : ℕ) (_ : i ∈ range C.grid.den) :
      (C.raw A i : ℝ) ≤ C.S * loss C.grid (A.r i) (A.h i) := by
    apply Nat.floor_le
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))))
  have hh := hn.trans (mul_le_mul_of_nonneg_left (sum_le_sum hraw) (Nat.cast_nonneg C.slots))
  rw [← mul_sum] at hh
  have hw : (0 : ℝ) ≤ Grid.weight := by norm_num [Grid.weight]
  have hi := mul_le_mul_of_nonneg_left (sum_slots A hB)
    (show (0 : ℝ) ≤ C.slots * C.S from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [e]
  linarith only [hi, mul_le_mul_of_nonneg_left hh hw]

private lemma excludeOpenRefined {C : Scheme} {B x n t score need : ℕ}
    (hcover : CoverRefined C B 0 score) (hv : C.inputs B)
    (test : 0 < B ∧ C.valid ∧ need + 2 * C.len * C.top + (C.grid.den + C.len) * C.tip ≤ score)
    (hstep : (C.grid.den : ℝ) < 3 * (B : ℝ) * (C.grid.d + C.grid.delta))
    (gap : (C.slots : ℝ) * C.S * C.grid.den / 2 <
      Grid.weight * (C.slots * C.S * (3 * (B : ℝ) * C.grid.delta - 1) + need) *
        (69314718 / 10 ^ 8))
    (hx : ¬ ReachesOne x) (hg : ∀ k, B ≤ T₁^[k] x) (ht : 0 < t)
    (hl : n = t * C.grid.num) (hc : oddCount x n = t * C.grid.den)
    (he : x ≤ T₁^[n] x) : False := by
  obtain ⟨cs, hcs⟩ := hcover
  obtain ⟨hB, v, ok⟩ := test
  have hx0 : 0 < x := hB.trans_le (hg 0)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h3B_pos : (0 : ℝ) < 3 * (B : ℝ) := by positivity
  have hq : 0 < C.grid.den := den_pos C.grid
  have hKpos : 0 < oddCount x n := by rw [hc]; exact Nat.mul_pos ht hq
  obtain ⟨j₀, hj₀_lt, hj₀_cnt, hj₀_odd⟩ := locate x n 0 hKpos
  let y := T₁^[j₀ + 1] x
  let r := n - (j₀ + 1)
  have hr_eq : (j₀ + 1) + r = n := by omega
  have hy0 : 0 < y := iterate_T₁_pos hx0 (j₀ + 1)
  have hy_not : ¬ ReachesOne y := W85.avoids hx (j₀ + 1)
  have hy_ge : ∀ k, B ≤ T₁^[k] y := fun k => by
    show B ≤ T₁^[k] (T₁^[j₀ + 1] x); rw [← Function.iterate_add_apply]; exact hg _
  have hcnt_j1 : oddCount x (j₀ + 1) = 1 := by rw [oddCount_succ, hj₀_cnt, hj₀_odd]
  have hcnt_yr : oddCount y r = t * C.grid.den - 1 := by
    have hsplit : oddCount x ((j₀ + 1) + r) = 1 + oddCount y r := by
      rw [oddCount_add' x (j₀ + 1) r, hcnt_j1]
    rw [hr_eq, hc] at hsplit; omega
  have hcorr_j1 : 3 * (B : ℝ) * corr x (j₀ + 1) < 1 := by
    rw [corr_succ, corr_eq_zero_of_oddCount_eq_zero' x j₀ hj₀_cnt, zero_add, if_pos hj₀_odd]
    have hge : (B : ℝ) ≤ ((T₁^[j₀] x : ℕ) : ℝ) := by exact_mod_cast hg j₀
    have hlt := (log_one_add_inv_three_mul_bounds hB' hge).2
    have hmul := mul_lt_mul_of_pos_left hlt h3B_pos
    have hcancel : 3 * (B : ℝ) * (1 / (3 * (B : ℝ))) = 1 := by field_simp
    linarith
  have hcorr_split : corr x n = corr x (j₀ + 1) + corr y r := by
    have hsplit := corr_add' x (j₀ + 1) r; rwa [hr_eq] at hsplit
  have hcorr_xn_ge : (t : ℝ) * C.grid.delta ≤ corr x n := by
    have hm := Real.log_le_log (by exact_mod_cast hx0 : (0 : ℝ) < x)
      (show (x : ℝ) ≤ T₁^[n] x by exact_mod_cast he)
    rw [log_iterate_T₁ hx0 n] at hm
    have hn_real : (n : ℝ) = (t : ℝ) * C.grid.num := by exact_mod_cast hl
    have hc_real : (oddCount x n : ℝ) = (t : ℝ) * C.grid.den := by exact_mod_cast hc
    rw [hn_real, hc_real] at hm; unfold Row.delta; linarith
  obtain ⟨m, hm_cnt, hm_odd⟩ :=
    exists_future_odd_of_not_reachesOne (iterate_T₁_pos hy0 r) (W85.avoids hy_not r)
  let L' := r + (m + 1)
  have hcnt_yL' : oddCount y L' = t * C.grid.den := by
    have hsplit := oddCount_add' y r (m + 1)
    have hm1 : oddCount (T₁^[r] y) (m + 1) = 1 := by rw [oddCount_succ, hm_cnt, hm_odd]
    dsimp [L']; rw [hsplit, hcnt_yr, hm1]
    have htq_pos : 0 < t * C.grid.den := Nat.mul_pos ht hq
    omega
  have hcorr_yL'_low :
      3 * (B : ℝ) * ((t : ℝ) * C.grid.delta) - 1 < 3 * (B : ℝ) * corr y L' := by
    have hmono : corr y r ≤ corr y L' := Grid.corr_mono hy0 (Nat.le_add_right r (m + 1))
    have h1 := mul_le_mul_of_nonneg_left hcorr_xn_ge h3B_pos.le
    have h2 := mul_le_mul_of_nonneg_left hmono h3B_pos.le
    have hsplit_mul : 3 * (B : ℝ) * corr x n =
        3 * (B : ℝ) * corr x (j₀ + 1) + 3 * (B : ℝ) * corr y r := by rw [hcorr_split, mul_add]
    linarith
  have block_upper : ∀ i k, oddCount (T₁^[i] y) k = C.grid.den →
      corr (T₁^[i] y) k < C.grid.delta - 1 / (3 * (B : ℝ)) := by
    intro i k hk
    have hw0 : 0 < T₁^[i] y := iterate_T₁_pos hy0 i
    have hu' : ∀ j, T₁^[j] (T₁^[i] y) % 3 ≠ 0 := fun j => by
      rw [← Function.iterate_add_apply]; exact not_dvd_three_after_odd hj₀_odd (j + i)
    have ha' : 4 < B → ∀ j, ¬ ReachesOne (T₁^[j] (T₁^[i] y)) := fun _ j => by
      rw [← Function.iterate_add_apply]; exact W85.avoids hy_not (j + i)
    have hg' : ∀ j, B ≤ T₁^[j] (T₁^[i] y) := fun j => by
      rw [← Function.iterate_add_apply]; exact hy_ge (j + i)
    have upper := meanRefined_of_level C cs hB v (ok.trans hcs) hv hk hu' ha' hstep hg'
    by_contra! hge
    have hge_mul : 3 * (B : ℝ) * C.grid.delta - 1 ≤ 3 * (B : ℝ) * corr (T₁^[i] y) k := by
      have hmul := mul_le_mul_of_nonneg_left hge h3B_pos.le
      have hcancel : 3 * (B : ℝ) * (1 / (3 * (B : ℝ))) = 1 := by field_simp
      linarith
    have low : 3 * (B : ℝ) * C.grid.delta - 1 ≤ total B (T₁^[i] y) k :=
      hge_mul.trans (corr_le_total hw0)
    have hw : 0 ≤ Grid.weight := by norm_num [Grid.weight]
    exact gap.not_ge (le_trans (by gcongr) upper)
  have hblocks := blocks hq block_upper ht L' hcnt_yL'
  have hblocks_mul := mul_lt_mul_of_pos_left hblocks h3B_pos
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hcancel_t :
      3 * (B : ℝ) * ((t : ℝ) * (C.grid.delta - 1 / (3 * (B : ℝ)))) =
        3 * (B : ℝ) * ((t : ℝ) * C.grid.delta) - (t : ℝ) := by field_simp
  rw [hcancel_t] at hblocks_mul
  linarith

private lemma two_pow_ne_three_pow' {n k : ℕ} (hn1 : 1 ≤ n) : 2 ^ n ≠ 3 ^ k := by
  have h2 : (2 ^ n) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [pow_add]; omega
  have h3 : (3 ^ k) % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  intro heq; omega

private lemma least_prefix_of_descent' {x n : ℕ} (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (hmin : VerifiedBelow x) (hn1 : 1 ≤ n)
    (hdesc : 3 ^ oddCount x n < 2 ^ n → T₁^[n] x < x) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x := by
  rcases lt_trichotomy (2 ^ n) (3 ^ oddCount x n) with hlt | heq | hgt
  · exact ⟨hlt, lt_iterate_of_two_pow_lt_three_pow hx0 hlt⟩
  · exact (two_pow_ne_three_pow' hn1 heq).elim
  · exact absurd (hmin _ (iterate_T₁_pos hx0 n) (hdesc hgt)) (W85.avoids hx n)

/-- **Unconditional open-path descent below `217,976,794,617` shortcut steps** from
    `VerifiedBelow (2151 * 2 ^ 60)` alone (zero `W85Cover`, lowering `2159 * 2 ^ 60` to `2151 * 2 ^ 60`). -/
theorem descent_before_217B_of_verified_2151
    (hV : VerifiedBelow (L_A * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (_hn1 : 1 ≤ n) (hn : n < 217976794617)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x := by
  by_contra! he
  have hV71 : VerifiedBelow (2 ^ 71) := verifiedBelow_mono (by decide +kernel) hV
  obtain ⟨hK, hpos, hlt⟩ := open_window (by norm_num) hV71 hx0 hx ha he
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, _⟩ | ⟨_, hLge⟩
  · apply excludeOpenRefined (need := 470329766749821) coverARefined0 (fun _ => ⟨by decide, hV⟩)
      (by unfold Scheme.valid; decide +kernel) _ _ hx
      (orbit_ge_of_verified hV hx0 hx) ht hL hKt he
    · norm_num [levelA_refined, L_A, schemeRefined, Row.d, Row.delta, Row.num, Row.den, P, Q]
      linarith only [log_two_gt, log_three_lt]
    · norm_num [levelA_refined, L_A, schemeRefined, Scheme.slots, Scheme.len, Scheme.last,
        Row.delta, Row.num, Row.den, P, Q, Grid.weight]
      linarith only [log_two_gt, log_three_lt]
  · omega

/-- **Least-counterexample multiplier and trajectory floor across `217,976,794,616` steps**
    from `VerifiedBelow (2151 * 2 ^ 60)` alone. -/
theorem multiplier_gt_before_217B_of_least_2151
    (hV : VerifiedBelow (L_A * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 217976794617) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x :=
  least_prefix_of_descent' hx0 hx hmin hn1
    (descent_before_217B_of_verified_2151 hV x hx0 hx n hn1 hn)

/-- **Sharp integer odd-step count at `n = 217,976,794,616`** for any least counterexample
    under `VerifiedBelow (2151 * 2 ^ 60)`: at least `137,528,045,312` odd steps occur in the first
    `217,976,794,616` shortcut steps. -/
theorem oddCount_at_217B_pred_of_least_2151
    (hV : VerifiedBelow (L_A * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x) :
    137528045312 ≤ oddCount x 217976794616 := by
  have hlog := log_density_gt_of_two_pow_lt_three_pow
    (multiplier_gt_before_217B_of_least_2151 hV x hx0 hx hmin
      217976794616 (by decide) (by decide)).1
  by_contra! hlt
  have hle : (oddCount x 217976794616 : ℝ) ≤ 137528045311 := by
    exact_mod_cast Nat.le_of_lt_succ hlt
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : (oddCount x 217976794616 : ℝ) * Real.log 3 ≤ 137528045311 * Real.log 3 :=
    mul_le_mul_of_nonneg_right hle hl3.le
  push_cast at hlog
  linarith only [hlog, hmul, log_two_gt, log_three_lt]

/-- **Unconditional open-path descent below `1,411,629,234,715` shortcut steps (`1.41` trillion)**
    from `VerifiedBelow (25505 * 2 ^ 60)` alone (zero `W85Cover` and zero `N13WindowBound`,
    lowering `25529 * 2 ^ 60` to `25505 * 2 ^ 60`). -/
theorem descent_before_1411B_of_verified_25505
    (hV : VerifiedBelow (L_B * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (_hn1 : 1 ≤ n) (hn : n < 1411629234715)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x := by
  by_contra! he
  obtain ⟨hK, hpos, hlt⟩ := open_window (by norm_num) hV hx0 hx ha he
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certC_left)
      (by push_cast; linarith only [log_two_gt, log_three_lt])
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, _⟩ | ⟨_, hLge⟩
  · apply excludeOpenRefined (need := 914819731083317) coverBRefined0 (fun _ => ⟨by decide, hV⟩)
      (by unfold Scheme.valid; decide +kernel) _ _ hx
      (orbit_ge_of_verified hV hx0 hx) ht hL hKt he
    · norm_num [levelB_refined, L_B, schemeRefined, Row.d, Row.delta, Row.num, Row.den]
      linarith only [log_two_gt, log_three_lt]
    · norm_num [levelB_refined, L_B, schemeRefined, Scheme.slots, Scheme.len, Scheme.last,
        Row.delta, Row.num, Row.den, Grid.weight]
      linarith only [log_two_gt, log_three_lt]
  · omega

/-- **Least-counterexample multiplier and trajectory floor across `1,411,629,234,714` steps**
    from `VerifiedBelow (25505 * 2 ^ 60)` alone. -/
theorem multiplier_gt_before_1411B_of_least_25505
    (hV : VerifiedBelow (L_B * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 1411629234715) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x :=
  least_prefix_of_descent' hx0 hx hmin hn1
    (descent_before_1411B_of_verified_25505 hV x hx0 hx n hn1 hn)

/-- **Sharp integer odd-step count at `n = 1,411,629,234,714`** for any least counterexample
    under `VerifiedBelow (25505 * 2 ^ 60)`: at least `890,638,885,193` odd steps occur in the first
    `1,411,629,234,714` shortcut steps. -/
theorem oddCount_at_1411B_pred_of_least_25505
    (hV : VerifiedBelow (L_B * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x) :
    890638885193 ≤ oddCount x 1411629234714 := by
  have hlog := log_density_gt_of_two_pow_lt_three_pow
    (multiplier_gt_before_1411B_of_least_25505 hV x hx0 hx hmin
      1411629234714 (by decide) (by decide)).1
  by_contra! hlt
  have hle : (oddCount x 1411629234714 : ℝ) ≤ 890638885192 := by
    exact_mod_cast Nat.le_of_lt_succ hlt
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : (oddCount x 1411629234714 : ℝ) * Real.log 3 ≤ 890638885192 * Real.log 3 :=
    mul_le_mul_of_nonneg_right hle hl3.le
  push_cast at hlog
  linarith only [hlog, hmul, log_two_gt, log_three_lt]

/-! ### Full `T`-Cycle to `T₁`-Cycle Exact Period + OddCount Bridge -/

private lemma T_pos' {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T; split_ifs <;> omega

private lemma iterate_T_pos' {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos' ih

private lemma exists_odd_iterate_T : ∀ n : ℕ, 0 < n → ∃ r : ℕ, T^[r] n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · obtain ⟨r, hr⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨r + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hTn : T n = n / 2 := by simp [T, he]
      rwa [hTn]
    · exact ⟨0, ho⟩

private lemma oddCount_succ_left' (z m : ℕ) :
    oddCount z (m + 1) = z % 2 + oddCount (T₁ z) m := by
  unfold oddCount
  rw [show m + 1 = 1 + m by omega, sum_range_add]
  simp [add_comm]

private lemma exists_iterate_T₁_of_odd_target :
    ∀ k z : ℕ, 0 < z → T^[k] z % 2 = 1 →
      ∃ p : ℕ, p + oddCount z p = k ∧ T₁^[p] z = T^[k] z := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hz hodd
    match k with
    | 0 => exact ⟨0, by simp [oddCount], rfl⟩
    | 1 =>
      rcases Nat.mod_two_eq_zero_or_one z with he | ho
      · refine ⟨1, by simp [oddCount, he], ?_⟩
        simp [T, T₁, he]
      · simp [T, ho] at hodd
        omega
    | k' + 2 =>
      rcases Nat.mod_two_eq_zero_or_one z with he | ho
      · have hTz : T z = T₁ z := by simp [T, T₁, he]
        have hodd' : T^[k' + 1] (T₁ z) % 2 = 1 := by
          rw [← hTz, ← Function.iterate_succ_apply]
          exact hodd
        obtain ⟨p', hp', heq⟩ := ih (k' + 1) (by omega) (T₁ z) (T₁_pos hz) hodd'
        refine ⟨p' + 1, ?_, ?_⟩
        · rw [oddCount_succ_left', he]; omega
        · rw [Function.iterate_succ_apply, heq, ← hTz, ← Function.iterate_succ_apply]
      · have hT2z : T (T z) = T₁ z := by
          have h3 : (3 * z + 1) % 2 = 0 := by omega
          simp [T, T₁, ho, h3]
        have hodd' : T^[k'] (T₁ z) % 2 = 1 := by
          rw [← hT2z, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
          exact hodd
        obtain ⟨p', hp', heq⟩ := ih k' (by omega) (T₁ z) (T₁_pos hz) hodd'
        refine ⟨p' + 1, ?_, ?_⟩
        · rw [oddCount_succ_left', ho]; omega
        · rw [Function.iterate_succ_apply, heq, ← hT2z,
            ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

/-- Every nontrivial full Collatz `T`-cycle (`T^[k] n = n`, `n ∉ {1, 2, 4}`) contains an odd cycle
    point `m > 2` which is `T₁`-periodic of positive period `p` satisfying `p + oddCount m p = k`. -/
theorem extract_T₁_cycle_of_T_cycle {n k : ℕ} (hn0 : 0 < n) (hk : 0 < k)
    (hper : T^[k] n = n) (hnt : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ m p : ℕ, 2 < m ∧ 0 < p ∧ p + oddCount m p = k ∧ T₁^[p] m = m := by
  obtain ⟨r, hr_odd⟩ := exists_odd_iterate_T n hn0
  let m := T^[r] n
  have hm_pos : 0 < m := iterate_T_pos' hn0 r
  have hm_per : T^[k] m = m := by
    dsimp [m]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hm_gt2 : 2 < m := by
    by_contra! hle
    have hm1 : m = 1 := by omega
    have hmul : r ≤ k * (r + 1) := by nlinarith
    have hback : n = T^[k * (r + 1) - r] 1 := by
      have hiter := iterate_mul_eq hper (r + 1)
      rw [show k * (r + 1) = (k * (r + 1) - r) + r by omega,
        Function.iterate_add_apply, show T^[r] n = 1 from hm1] at hiter
      exact hiter.symm
    rcases iterate_T_one (k * (r + 1) - r) with h1 | h4 | h2
    · exact hnt (Or.inl (hback.trans h1))
    · exact hnt (Or.inr (Or.inr (hback.trans h4)))
    · exact hnt (Or.inr (Or.inl (hback.trans h2)))
  have hm_target_odd : T^[k] m % 2 = 1 := by rw [hm_per]; exact hr_odd
  obtain ⟨p, hp_sum, hp_eq⟩ := exists_iterate_T₁_of_odd_target k m hm_pos hm_target_odd
  rw [hm_per] at hp_eq
  have hp_pos : 0 < p := by
    by_contra! hp0
    have : p = 0 := by omega
    subst p
    simp [oddCount] at hp_sum
    omega
  exact ⟨m, p, hm_gt2, hp_pos, hp_sum, hp_eq⟩

/-- **Full Collatz `T`-cycle period lower bound at `2151 * 2 ^ 60`**:
    every nontrivial `T`-cycle has period `k ≥ 217,976,794,617 + 137,528,045,312 = 355,504,839,929`. -/
theorem T_period_ge_of_verified_2151
    (hV : VerifiedBelow (L_A * 2 ^ 60)) {n k : ℕ} (hn0 : 0 < n) (hk : 0 < k)
    (hper : T^[k] n = n) (hnt : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    355504839929 ≤ k := by
  obtain ⟨m, p, hm, hp, hsum, hper₁⟩ := extract_T₁_cycle_of_T_cycle hn0 hk hper hnt
  have ⟨hp_ge, hodd_ge⟩ := period_and_oddCount_ge_of_verified_rowA_refined hV hm hp hper₁
  omega

/-- **Full Collatz `T`-cycle period lower bound at `25505 * 2 ^ 60`**:
    every nontrivial `T`-cycle has period `k ≥ 1,411,629,234,715 + 890,638,885,193 = 2,302,268,119,908`. -/
theorem T_period_ge_of_verified_25505
    (hV : VerifiedBelow (L_B * 2 ^ 60)) {n k : ℕ} (hn0 : 0 < n) (hk : 0 < k)
    (hper : T^[k] n = n) (hnt : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    2302268119908 ≤ k := by
  obtain ⟨m, p, hm, hp, hsum, hper₁⟩ := extract_T₁_cycle_of_T_cycle hn0 hk hper hnt
  have ⟨hp_ge, hodd_ge⟩ := period_and_oddCount_ge_of_verified_rowB_refined hV hm hp hper₁
  omega

/-- **`Collatz.NoNontrivialCycles` reduction at `2151 * 2 ^ 60`**:
    excluding `T₁`-cycles of period `p ≥ 217,976,794,617` suffices for `NoNontrivialCycles`. -/
theorem noNontrivialCycles_of_verified_2151
    (hV : VerifiedBelow (L_A * 2 ^ 60))
    (hlong : ∀ m p : ℕ, 2 < m → 217976794617 ≤ p → T₁^[p] m ≠ m) :
    Collatz.NoNontrivialCycles := by
  intro n k hn0 hk hper
  by_contra hnt
  obtain ⟨m, p, hm, hp, _, hper₁⟩ := extract_T₁_cycle_of_T_cycle hn0 hk hper hnt
  have hp_ge := period_ge_of_verified_rowA_refined hV hm hp hper₁
  exact hlong m p hm hp_ge hper₁

/-- **`Collatz.NoNontrivialCycles` reduction at `25505 * 2 ^ 60`**:
    excluding `T₁`-cycles of period `p ≥ 1,411,629,234,715` suffices for `NoNontrivialCycles`. -/
theorem noNontrivialCycles_of_verified_25505
    (hV : VerifiedBelow (L_B * 2 ^ 60))
    (hlong : ∀ m p : ℕ, 2 < m → 1411629234715 ≤ p → T₁^[p] m ≠ m) :
    Collatz.NoNontrivialCycles := by
  intro n k hn0 hk hper
  by_contra hnt
  obtain ⟨m, p, hm, hp, _, hper₁⟩ := extract_T₁_cycle_of_T_cycle hn0 hk hper hnt
  have hp_ge := period_ge_of_verified_rowB_refined hV hm hp hper₁
  exact hlong m p hm hp_ge hper₁

private lemma conjecture_of_noCycles_and_bounded
    (hcyc : Collatz.NoNontrivialCycles) (hbnd : Collatz.NoDivergentOrbits) :
    Collatz.Conjecture := by
  intro n hn
  obtain ⟨B, hB⟩ := hbnd n hn
  obtain ⟨i, _, j, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (B + 2)) (t := range (B + 1))
      (by simp) (fun k _ => mem_range.mpr (Nat.lt_succ_of_le (hB k)))
  have hex : ∃ a d : ℕ, 0 < d ∧ T^[d] (T^[a] n) = T^[a] n := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨i, j - i, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, heq]
    · exact (hne rfl).elim
    · refine ⟨j, i - j, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hji.le, heq]
  obtain ⟨a, d, hd, hper⟩ := hex
  rcases hcyc (T^[a] n) d (iterate_T_pos' hn a) hd hper with h1 | h2 | h4
  · exact ⟨a, h1⟩
  · refine ⟨a + 1, ?_⟩
    rw [Function.iterate_succ_apply', h2]; decide
  · refine ⟨a + 2, ?_⟩
    rw [show a + 2 = (a + 1) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', h4]; decide

/-- **`Collatz.Conjecture` composition at `2151 * 2 ^ 60`**. -/
theorem conjecture_of_verified_2151
    (hV : VerifiedBelow (L_A * 2 ^ 60))
    (hlong : ∀ m p : ℕ, 2 < m → 217976794617 ≤ p → T₁^[p] m ≠ m)
    (hbnd : Collatz.NoDivergentOrbits) :
    Collatz.Conjecture :=
  conjecture_of_noCycles_and_bounded (noNontrivialCycles_of_verified_2151 hV hlong) hbnd

/-- **`Collatz.Conjecture` composition at `25505 * 2 ^ 60`**. -/
theorem conjecture_of_verified_25505
    (hV : VerifiedBelow (L_B * 2 ^ 60))
    (hlong : ∀ m p : ℕ, 2 < m → 1411629234715 ≤ p → T₁^[p] m ≠ m)
    (hbnd : Collatz.NoDivergentOrbits) :
    Collatz.Conjecture :=
  conjecture_of_noCycles_and_bounded (noNontrivialCycles_of_verified_25505 hV hlong) hbnd

end Collatz.WindowCeilingRefined

/-! ## Top-Level Convenience Re-Exports in `namespace Collatz` -/

namespace Collatz

export WindowCeilingRefined
  (L_A L_B
   period_and_oddCount_ge_of_verified_rowA_refined
   period_ge_of_verified_rowA_refined
   oddCount_ge_of_verified_rowA_refined
   period_ge_of_verified_2151
   period_ge_of_verified_2153
   period_ge_of_verified_2154
   period_and_oddCount_ge_of_verified_rowB_refined
   period_ge_of_verified_rowB_refined
   oddCount_ge_of_verified_rowB_refined
   period_ge_of_verified_25505
   c08_entry_deletion_barrier
   c08_entry_zero_h01_barrier_2075
   c08_entry_third_h01_barrier_2075
   c08_entry_deletion_continuous_floor_gt_2077
   hercherCor29_of_verified_2151
   n13WindowBound_of_verified_25505
   descent_before_217B_of_verified_2151
   multiplier_gt_before_217B_of_least_2151
   oddCount_at_217B_pred_of_least_2151
   descent_before_1411B_of_verified_25505
   multiplier_gt_before_1411B_of_least_25505
   oddCount_at_1411B_pred_of_least_25505
   extract_T₁_cycle_of_T_cycle
   T_period_ge_of_verified_2151
   T_period_ge_of_verified_25505
   noNontrivialCycles_of_verified_2151
   noNontrivialCycles_of_verified_25505
   conjecture_of_verified_2151
   conjecture_of_verified_25505)

end Collatz
