import Collatz.Statements
import Collatz.Cycles
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ENat.Basic

/-!
# W1982: Exact Terminal Cuts, Two-Color Hit Decomposition, and Slope Stability

Lean `v4.33.1` formalization of the deterministic, combinatorial, variation-analytic, and
replay-certificate pillars of **W1982** (*"The two last success branches separately force both
quartet signs at the central deadline and at infinity"*, Solver 10 · TK536 for Solver 4):

1. **§1 Exact Terminal Cuts `C_r` and Disjoint Two-Color Decomposition (`W1982` Eq. (1))**:
   - First hitting times `tauSet E n : ℕ∞` and `tau12 n : ℕ∞` (into `{1, 2}`) under `Collatz.T₁`,
     together with finite-deadline hit indicators `hitIndSet E w n`, `hitInd12 t n` and eventual
     (`w = ∞`) hit indicators `hitEverSet E n`, `hitEver12 n`.
   - Executable backward terminal cuts `terminalCut r : Finset ℕ` generated from `{2}` keeping
     `{z > 2}`, with the exact equivalence `z ∈ terminalCut r ↔ 2 < z ∧ tau12 z = (r : ℕ∞)` for all
     `r ≥ 1`, `terminalCut 3 = {5, 16}`, forward invariance of `{1, 2}`, downward speed bound
     `z ≤ 2 ^ k * T₁^[k] z` (`2 ^ (r + 1) < n → (r : ℕ∞) < tau12 n`), and unique cut crossing.
   - Unconditional hitting-time identities `min (tauSet E n) (tauSet (terminalCut r \ E) n) + r = tau12 n`
     and `max (tauSet E n) (tauSet (terminalCut r \ E) n) = ⊤` for all `r ≥ 1`, `E ⊆ terminalCut r`,
     and `n > 2 ^ (r + 1)`, yielding the exact disjoint decomposition **Eq. (1)** at all finite
     deadlines `t ≥ r` and at `t = ∞`.

2. **§2–§3 Parent/Child Hit Monotonicity, Cutoff Complement Variation, and Dyadic Band Thresholds**:
   - High-level parent/child hit monotonicity (`∀ u ∈ E, u < 2 * n`): even-child hits force parent
     hits at `w - 1` and `w` (and `w = ∞`), odd-child hits force `3 * n + 2` hits at `w - 1` and
     `w` (and `w = ∞`), and `(1 - g(n)) * g(2 * n + 1) = 1` forces `g(n) = 0 ∧ g(3 * n + 2) = 1`.
   - Cutoff complement variation invariance (`g ↦ 1 - g` on `I_m = [a, b)`): exact sibling-gap
     invariance (`q_m` unchanged), exact interior variation invariance, pointwise boundary-indicator
     majorization, two-strip boundary support decomposition, arbitrary-mesh `2 * |d * δ|` shift
     bound, and abstract integral `2 * |z|` (in particular `2 * B * α`) shift bound.
   - Dyadic band threshold extraction (**Eq. (5) → Eq. (2)**) in both direct and harmonic-coefficient
     `U(1, 2) > 0` forms.

3. **§5 Infinite Sequence of Pairwise-Disjoint Coprime-to-3 Terminal Root Branches `v_r` (`r = 6k + 3`)**:
   - Symbolic proofs for all `k : ℕ` (`r = 6 * k + 3`) that `2 ^ (r + 1) ≡ 7 [MOD 9]`,
     `3 ∣ (2 ^ (r + 1) - 1)`, `v_r := (2 ^ (r + 1) - 1) / 3` satisfies `v_r ≥ 5`, `v_r % 2 = 1`,
     `¬ (3 ∣ v_r)`, `T₁ v_r = 2 ^ r`, `v_r ∈ terminalCut r`, `2 ^ (r + 1) ∈ terminalCut r`,
     `¬ (3 ∣ 2 ^ (r + 1))`, and `v_r ≠ 2 ^ (r + 1)` (`2 ^ (r + 1) ∈ terminalCut r \ {v_r}`).
   - Symbolic proof that the root visit sets `A_{6k+3} = {n | ∃ j, T₁^[j] n = v_{6k+3}}` are
     **pairwise disjoint** across all `k₁ ≠ k₂ : ℕ`, giving `∑_{k ∈ S} card(A_{6k+3} ∩ [1, N]) ≤ N`,
     plus uniform-in-deadline discrepancy containment into `A_{6k+3}` for any input-dependent
     deadline `t : ℕ → ℕ` with `∀ n, 6 * k + 3 ≤ t n`.

4. **§6 Unnormalized Slope Stability (`Eq. (6)`), Quartet Product Telescoping, Disjoint Two-Color
   Algebra, and In-Kernel `decide +kernel` Replay Certificates**:
   - `|Γ⁰ - Γ⁺| ≤ Γ⁻` and the choice-of-`k` (`k = ⌈√(π_r * m)⌉₊`) optimization **Eq. (6)** giving
     explicit `O(√π_r)` bounds on `Γ⁻` and `|Γ⁰ - Γ⁺|`.
   - 4-factor quartet product telescoping on `[-1, 1]` and weighted kernel corollary.
   - Exact two-site disjoint color identities `Δg⁺ * Δg⁻ ≤ 0`,
     `|Δg⁺ + Δg⁻| = |Δg⁺| + |Δg⁻| - 2 * 1_{cross}`, and `(Δg⁺ + Δg⁻)^2 = (Δg⁺)^2 + (Δg⁻)^2 + 2 Δg⁺ Δg⁻`
     for both 3-color tags and general disjoint `{0, 1}` hit indicators, plus permanent-label
     increment cancellation under convergence.
   - Fast in-kernel `decide +kernel` replay certificates verifying `W1982`'s exact Python checks.
-/

namespace Collatz.TwoTerminalColors

open Finset

/-! ## §1. Shortcut Dynamics, First Hitting Times, and Exact Terminal Cuts `C_r` -/

/-- The terminal cycle target `{1, 2}` of the shortcut map `T₁`. -/
def terminalSet : Finset ℕ := {1, 2}

theorem mem_terminalSet_iff {x : ℕ} : x ∈ terminalSet ↔ x = 1 ∨ x = 2 := by
  simp [terminalSet]

theorem T₁_even (m : ℕ) : T₁ (2 * m) = m := by
  unfold T₁
  have h0 : (2 * m) % 2 = 0 := by omega
  rw [if_pos h0]
  omega

theorem T₁_odd (m : ℕ) : T₁ (2 * m + 1) = 3 * m + 2 := by
  unfold T₁
  have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [if_neg h1]
  omega

theorem T₁_one : T₁ 1 = 2 := by
  simpa using T₁_odd 0

theorem T₁_two : T₁ 2 = 1 := by
  simpa using T₁_even 1

theorem T₁_pos {n : ℕ} (hn : 0 < n) : 0 < T₁ n := by
  unfold T₁
  split_ifs with h
  · omega
  · omega

theorem iterate_T₁_pos {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, 0 < T₁^[k] n
  | 0 => hn
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact T₁_pos (iterate_T₁_pos hn k)

/-- Downward speed bound: every `T₁` step divides by at most `2` (`z ≤ 2 * T₁ z`). -/
theorem le_two_mul_T₁ (z : ℕ) : z ≤ 2 * T₁ z := by
  unfold T₁
  split_ifs with h
  · omega
  · omega

theorem div_two_le_T₁ (z : ℕ) : z / 2 ≤ T₁ z := by
  have h := le_two_mul_T₁ z
  omega

/-- Iterated downward speed bound: `z ≤ 2 ^ k * T₁^[k] z` for all `z, k : ℕ`. -/
theorem le_two_pow_mul_iterate_T₁ (z : ℕ) : ∀ k : ℕ, z ≤ 2 ^ k * T₁^[k] z
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', pow_succ]
      have ih := le_two_pow_mul_iterate_T₁ z k
      have hstep := le_two_mul_T₁ (T₁^[k] z)
      calc
        z ≤ 2 ^ k * T₁^[k] z := ih
        _ ≤ 2 ^ k * (2 * T₁ (T₁^[k] z)) := Nat.mul_le_mul_left (2 ^ k) hstep
        _ = 2 ^ k * 2 * T₁ (T₁^[k] z) := by ring

/-- `{1, 2}` is forward-invariant under `T₁`. -/
theorem T₁_mem_terminalSet {x : ℕ} (hx : x ∈ terminalSet) : T₁ x ∈ terminalSet := by
  rw [mem_terminalSet_iff] at hx ⊢
  rcases hx with rfl | rfl
  · right; exact T₁_one
  · left; exact T₁_two

/-- Once an orbit enters `{1, 2}`, all forward `T₁` iterates remain in `{1, 2}`. -/
theorem iterate_T₁_mem_terminalSet {x : ℕ} (hx : x ∈ terminalSet) :
    ∀ k : ℕ, T₁^[k] x ∈ terminalSet
  | 0 => hx
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact T₁_mem_terminalSet (iterate_T₁_mem_terminalSet hx k)

theorem iterate_T₁_le_two_of_mem_terminalSet {x : ℕ} (hx : x ∈ terminalSet) (k : ℕ) :
    T₁^[k] x ≤ 2 := by
  have hmem := iterate_T₁_mem_terminalSet hx k
  rw [mem_terminalSet_iff] at hmem
  omega

theorem two_lt_iff_not_mem_terminalSet {z : ℕ} (hz : 0 < z) :
    2 < z ↔ z ∉ terminalSet := by
  rw [mem_terminalSet_iff]
  omega

/-- First hitting time of a finite target set `E : Finset ℕ` under `T₁`, or `⊤` if never hit. -/
noncomputable def tauSet (E : Finset ℕ) (n : ℕ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, T₁^[k] n ∈ E then (Nat.find h : ℕ∞) else ⊤

/-- First hitting time `τ(n)` of `{1, 2}` under `T₁`, or `⊤` if `{1, 2}` is never visited. -/
noncomputable def tau12 (n : ℕ) : ℕ∞ :=
  tauSet terminalSet n

/-- Finite-deadline hit indicator `g^E_w(n) = 1_{τ_E(n) ≤ w}` (`{0, 1}`-valued in `ℕ`). -/
noncomputable def hitIndSet (E : Finset ℕ) (w n : ℕ) : ℕ :=
  open Classical in
  if tauSet E n ≤ (w : ℕ∞) then 1 else 0

/-- Finite-deadline hit indicator `1_{τ(n) ≤ t}` into `{1, 2}`. -/
noncomputable def hitInd12 (t n : ℕ) : ℕ :=
  hitIndSet terminalSet t n

/-- Eventual hit indicator `g^E_∞(n) = 1_{τ_E(n) < ⊤}` (`W1982` §1 at `w = ∞`). -/
noncomputable def hitEverSet (E : Finset ℕ) (n : ℕ) : ℕ :=
  open Classical in
  if tauSet E n < ⊤ then 1 else 0

/-- Eventual hit indicator `1_{τ(n) < ⊤}` into `{1, 2}` (`w = ∞`). -/
noncomputable def hitEver12 (n : ℕ) : ℕ :=
  hitEverSet terminalSet n

theorem tauSet_eq_top_iff (E : Finset ℕ) (n : ℕ) :
    tauSet E n = ⊤ ↔ ∀ k : ℕ, T₁^[k] n ∉ E := by
  classical
  unfold tauSet
  by_cases h : ∃ k : ℕ, T₁^[k] n ∈ E
  · rw [dif_pos h]
    constructor
    · intro htop
      exact absurd htop (ne_of_lt (ENat.natCast_lt_top (Nat.find h)))
    · intro hall
      rcases h with ⟨k, hk⟩
      exact absurd hk (hall k)
  · rw [dif_neg h]
    constructor
    · intro _ k hk
      exact h ⟨k, hk⟩
    · intro _
      rfl

theorem tauSet_lt_top_iff (E : Finset ℕ) (n : ℕ) :
    tauSet E n < ⊤ ↔ ∃ k : ℕ, T₁^[k] n ∈ E := by
  classical
  unfold tauSet
  by_cases h : ∃ k : ℕ, T₁^[k] n ∈ E
  · rw [dif_pos h]
    exact ⟨fun _ => h, fun _ => ENat.natCast_lt_top (Nat.find h)⟩
  · rw [dif_neg h]
    exact ⟨fun hlt => absurd hlt (lt_irrefl ⊤), fun hex => absurd hex h⟩

theorem tauSet_eq_coe_iff (E : Finset ℕ) (n k : ℕ) :
    tauSet E n = (k : ℕ∞) ↔ T₁^[k] n ∈ E ∧ ∀ j < k, T₁^[j] n ∉ E := by
  classical
  unfold tauSet
  by_cases h : ∃ m : ℕ, T₁^[m] n ∈ E
  · rw [dif_pos h, Nat.cast_inj]
    exact Nat.find_eq_iff h
  · rw [dif_neg h]
    constructor
    · intro htop
      exact absurd htop.symm (ne_of_lt (ENat.natCast_lt_top k))
    · rintro ⟨hk, _⟩
      exact absurd ⟨k, hk⟩ h

theorem tauSet_le_coe_iff (E : Finset ℕ) (n w : ℕ) :
    tauSet E n ≤ (w : ℕ∞) ↔ ∃ k ≤ w, T₁^[k] n ∈ E := by
  classical
  unfold tauSet
  by_cases h : ∃ m : ℕ, T₁^[m] n ∈ E
  · rw [dif_pos h, Nat.cast_le, Nat.find_le_iff]
  · rw [dif_neg h]
    constructor
    · intro hle
      exact absurd (lt_of_le_of_lt hle (ENat.natCast_lt_top w)) (lt_irrefl ⊤)
    · rintro ⟨k, _, hk⟩
      exact absurd ⟨k, hk⟩ h

theorem tauSet_eq_zero_iff (E : Finset ℕ) (n : ℕ) :
    tauSet E n = 0 ↔ n ∈ E := by
  have h := tauSet_eq_coe_iff E n 0
  simpa using h

/-- One-step first-entry recurrence outside `E`: `τ_E(n) = τ_E(T₁ n) + 1`. -/
theorem tauSet_of_not_mem {E : Finset ℕ} {n : ℕ} (hn : n ∉ E) :
    tauSet E n = tauSet E (T₁ n) + 1 := by
  classical
  by_cases h : ∃ k : ℕ, T₁^[k] (T₁ n) ∈ E
  · have h' : ∃ m : ℕ, T₁^[m] n ∈ E := by
      rcases h with ⟨k, hk⟩
      exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
    let k₀ := Nat.find h
    have hk₀ : T₁^[k₀] (T₁ n) ∈ E := Nat.find_spec h
    have hmin : ∀ j < k₀, T₁^[j] (T₁ n) ∉ E := fun j hj => Nat.find_min h hj
    have htau_step : tauSet E (T₁ n) = (k₀ : ℕ∞) :=
      (tauSet_eq_coe_iff E (T₁ n) k₀).mpr ⟨hk₀, hmin⟩
    have htau_n : tauSet E n = ((k₀ + 1 : ℕ) : ℕ∞) := by
      rw [tauSet_eq_coe_iff]
      refine ⟨by simpa [Function.iterate_succ_apply] using hk₀, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hn
      | succ j' =>
          have hj' : j' < k₀ := by omega
          simpa [Function.iterate_succ_apply] using hmin j' hj'
    rw [htau_n, htau_step]
    norm_cast
  · have htop_step : tauSet E (T₁ n) = ⊤ :=
      (tauSet_eq_top_iff E (T₁ n)).mpr fun k hk => h ⟨k, hk⟩
    have htop_n : tauSet E n = ⊤ := by
      rw [tauSet_eq_top_iff]
      intro j
      cases j with
      | zero => simpa using hn
      | succ j' =>
          rw [Function.iterate_succ_apply]
          exact fun hj' => h ⟨j', hj'⟩
    rw [htop_n, htop_step]
    exact (le_antisymm le_top le_self_add).symm

theorem hitIndSet_eq_one_iff (E : Finset ℕ) (w n : ℕ) :
    hitIndSet E w n = 1 ↔ tauSet E n ≤ (w : ℕ∞) := by
  classical
  unfold hitIndSet
  by_cases h : tauSet E n ≤ (w : ℕ∞)
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem hitIndSet_eq_zero_iff (E : Finset ℕ) (w n : ℕ) :
    hitIndSet E w n = 0 ↔ ¬ tauSet E n ≤ (w : ℕ∞) := by
  classical
  unfold hitIndSet
  by_cases h : tauSet E n ≤ (w : ℕ∞)
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem hitIndSet_eq_zero_or_one (E : Finset ℕ) (w n : ℕ) :
    hitIndSet E w n = 0 ∨ hitIndSet E w n = 1 := by
  classical
  unfold hitIndSet
  split_ifs <;> simp

theorem hitIndSet_le_one (E : Finset ℕ) (w n : ℕ) :
    hitIndSet E w n ≤ 1 := by
  rcases hitIndSet_eq_zero_or_one E w n with h | h <;> omega

theorem hitEverSet_eq_one_iff (E : Finset ℕ) (n : ℕ) :
    hitEverSet E n = 1 ↔ tauSet E n < ⊤ := by
  classical
  unfold hitEverSet
  by_cases h : tauSet E n < ⊤
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem hitEverSet_eq_zero_or_one (E : Finset ℕ) (n : ℕ) :
    hitEverSet E n = 0 ∨ hitEverSet E n = 1 := by
  classical
  unfold hitEverSet
  split_ifs <;> simp

theorem hitIndSet_mono_deadline {E : Finset ℕ} {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (n : ℕ) :
    hitIndSet E w₁ n ≤ hitIndSet E w₂ n := by
  by_cases h1 : hitIndSet E w₁ n = 1
  · have hle1 : tauSet E n ≤ (w₁ : ℕ∞) := (hitIndSet_eq_one_iff E w₁ n).mp h1
    have hle2 : tauSet E n ≤ (w₂ : ℕ∞) := le_trans hle1 (Nat.cast_le.mpr hw)
    have h2 : hitIndSet E w₂ n = 1 := (hitIndSet_eq_one_iff E w₂ n).mpr hle2
    omega
  · rcases hitIndSet_eq_zero_or_one E w₁ n with h0 | h1'
    · omega
    · exact absurd h1' h1

theorem hitIndSet_le_hitEverSet (E : Finset ℕ) (w n : ℕ) :
    hitIndSet E w n ≤ hitEverSet E n := by
  by_cases h1 : hitIndSet E w n = 1
  · have hle : tauSet E n ≤ (w : ℕ∞) := (hitIndSet_eq_one_iff E w n).mp h1
    have hlt : tauSet E n < ⊤ := lt_of_le_of_lt hle (ENat.natCast_lt_top w)
    have hev : hitEverSet E n = 1 := (hitEverSet_eq_one_iff E n).mpr hlt
    omega
  · rcases hitIndSet_eq_zero_or_one E w n with h0 | h1'
    · omega
    · exact absurd h1' h1

/-- Backward one-step preimage operator of `W1982`'s `terminal_cut`:
even parents `2 * x` and odd parents `(2 * x - 1) / 3` (when `x % 3 = 2`), filtered to `z > 2`. -/
def terminalCutStep (sites : Finset ℕ) : Finset ℕ :=
  ((sites.image fun x => 2 * x) ∪
    ((sites.filter fun x => x % 3 = 2).image fun x => (2 * x - 1) / 3)).filter
    fun z => 2 < z

/-- Exact depth-`r` terminal cut `C_r` generated backward from `{2}` keeping `{z > 2}`. -/
def terminalCut : ℕ → Finset ℕ
  | 0 => {2}
  | r + 1 => terminalCutStep (terminalCut r)

/-- Exact characterization of `terminalCutStep`: for every `sites : Finset ℕ` and `z : ℕ`,
`z ∈ terminalCutStep sites ↔ 2 < z ∧ T₁ z ∈ sites`. -/
theorem mem_terminalCutStep_iff (sites : Finset ℕ) (z : ℕ) :
    z ∈ terminalCutStep sites ↔ 2 < z ∧ T₁ z ∈ sites := by
  unfold terminalCutStep
  simp only [mem_filter, mem_union, mem_image]
  constructor
  · rintro ⟨hpar, hz⟩
    refine ⟨hz, ?_⟩
    rcases hpar with ⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hmod⟩, rfl⟩
    · rw [T₁_even]; exact hx
    · have hdecomp : (2 * x - 1) / 3 = 2 * (x / 3) + 1 := by omega
      have hx_eq : 3 * (x / 3) + 2 = x := by omega
      rw [hdecomp, T₁_odd, hx_eq]
      exact hx
  · rintro ⟨hz, hTz⟩
    refine ⟨?_, hz⟩
    by_cases heven : z % 2 = 0
    · left
      refine ⟨T₁ z, hTz, ?_⟩
      unfold T₁
      rw [if_pos heven]
      omega
    · right
      refine ⟨T₁ z, ⟨hTz, ?_⟩, ?_⟩
      · have hz_odd : z = 2 * (z / 2) + 1 := by omega
        rw [hz_odd, T₁_odd]
        omega
      · have hz_odd : z = 2 * (z / 2) + 1 := by omega
        rw [hz_odd, T₁_odd]
        omega

theorem two_lt_of_mem_terminalCut {r : ℕ} (hr : 1 ≤ r) {z : ℕ} (hz : z ∈ terminalCut r) :
    2 < z := by
  cases r with
  | zero => omega
  | succ r' =>
      simpa [terminalCut, mem_terminalCutStep_iff] using (mem_terminalCutStep_iff (terminalCut r') z).mp hz |>.1

/-- No integer `z > 2` maps to `1` in one `T₁` step; every entry from `{z > 2}` into `{1, 2}`
enters at `2` (via `z = 4`). -/
theorem T₁_eq_two_of_two_lt_of_mem_terminalSet {z : ℕ} (hz : 2 < z) (ht : T₁ z ∈ terminalSet) :
    T₁ z = 2 := by
  rw [mem_terminalSet_iff] at ht
  unfold T₁ at ht ⊢
  split_ifs at ht ⊢ with heven <;> omega

/-- Exact characterization of `W1982`'s terminal cuts `C_r` (`r ≥ 1`):
`z ∈ terminalCut r ↔ 2 < z ∧ tau12 z = (r : ℕ∞)`. -/
theorem mem_terminalCut_iff {r : ℕ} (hr : 1 ≤ r) (z : ℕ) :
    z ∈ terminalCut r ↔ 2 < z ∧ tau12 z = (r : ℕ∞) := by
  induction r generalizing z with
  | zero => omega
  | succ r' ih =>
      cases r' with
      | zero =>
          simp only [terminalCut, mem_terminalCutStep_iff, mem_singleton]
          constructor
          · rintro ⟨hz, hTz⟩
            refine ⟨hz, ?_⟩
            unfold tau12
            have hnot : z ∉ terminalSet := (two_lt_iff_not_mem_terminalSet (by omega)).mp hz
            rw [tauSet_of_not_mem hnot, hTz]
            have h2 : tauSet terminalSet 2 = 0 :=
              (tauSet_eq_zero_iff terminalSet 2).mpr (by simp [terminalSet])
            rw [h2]
            simp
          · rintro ⟨hz, htau⟩
            refine ⟨hz, ?_⟩
            unfold tau12 at htau
            rw [tauSet_eq_coe_iff] at htau
            exact T₁_eq_two_of_two_lt_of_mem_terminalSet hz htau.1
      | succ m =>
          have hm1 : 1 ≤ m + 1 := by omega
          rw [terminalCut, mem_terminalCutStep_iff, ih hm1 (T₁ z)]
          constructor
          · rintro ⟨hz, hTz_gt, htau_step⟩
            refine ⟨hz, ?_⟩
            have hnot : z ∉ terminalSet := (two_lt_iff_not_mem_terminalSet (by omega)).mp hz
            unfold tau12 at htau_step ⊢
            rw [tauSet_of_not_mem hnot, htau_step]
            norm_cast
          · rintro ⟨hz, htau⟩
            refine ⟨hz, ?_⟩
            have hnot : z ∉ terminalSet := (two_lt_iff_not_mem_terminalSet (by omega)).mp hz
            unfold tau12 at htau ⊢
            rw [tauSet_of_not_mem hnot] at htau
            have htau_step : tauSet terminalSet (T₁ z) = ((m + 1 : ℕ) : ℕ∞) := by
              by_cases htop : tauSet terminalSet (T₁ z) = ⊤
              · rw [htop] at htau
                have htop1 : (⊤ : ℕ∞) + 1 = ⊤ := le_antisymm le_top le_self_add
                rw [htop1] at htau
                exact absurd htau (ne_of_lt (ENat.natCast_lt_top (m + 1 + 1))).symm
              · have hlt : tauSet terminalSet (T₁ z) < ⊤ := lt_top_iff_ne_top.mpr htop
                rcases (tauSet_lt_top_iff terminalSet (T₁ z)).mp hlt with ⟨k, hk⟩
                unfold tauSet at htau ⊢
                have hex : ∃ k : ℕ, T₁^[k] (T₁ z) ∈ terminalSet := ⟨k, hk⟩
                rw [dif_pos hex] at htau ⊢
                norm_cast at htau ⊢
                omega
            have hTz_not : T₁ z ∉ terminalSet := by
              intro hmem
              have h0 : tauSet terminalSet (T₁ z) = 0 :=
                (tauSet_eq_zero_iff terminalSet (T₁ z)).mpr hmem
              rw [h0] at htau_step
              norm_cast at htau_step
            have hTz_pos : 0 < T₁ z := T₁_pos (by omega)
            exact ⟨(two_lt_iff_not_mem_terminalSet hTz_pos).mpr hTz_not, htau_step⟩

/-- Exact check `C_3 = {5, 16}` (`W1982` §1 line 22 & `check()` line 227). -/
theorem terminalCut_three : terminalCut 3 = ({5, 16} : Finset ℕ) := by
  decide +kernel

/-- Once an orbit reaches `{1, 2}`, no forward iterate can ever enter `terminalCut r` (`r ≥ 1`). -/
theorem terminalCut_disjoint_after_terminalSet {r : ℕ} (hr : 1 ≤ r)
    {x : ℕ} (hx : x ∈ terminalSet) (k : ℕ) :
    T₁^[k] x ∉ terminalCut r := by
  intro hmem
  have hgt : 2 < T₁^[k] x := two_lt_of_mem_terminalCut hr hmem
  have hle : T₁^[k] x ≤ 2 := iterate_T₁_le_two_of_mem_terminalSet hx k
  omega

/-- For `n > 2 ^ (r + 1)` and every `k ≤ r`, `T₁^[k] n > 2` (by the downward speed bound). -/
theorem iterate_T₁_gt_two_of_le {r n k : ℕ} (hn : 2 ^ (r + 1) < n) (hk : k ≤ r) :
    2 < T₁^[k] n := by
  have hspeed : n ≤ 2 ^ k * T₁^[k] n := le_two_pow_mul_iterate_T₁ n k
  have hpow : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hk
  have hlt : 2 ^ r * 2 < 2 ^ r * T₁^[k] n := by
    calc
      2 ^ r * 2 = 2 ^ (r + 1) := by rw [pow_succ]
      _ < n := hn
      _ ≤ 2 ^ k * T₁^[k] n := hspeed
      _ ≤ 2 ^ r * T₁^[k] n := Nat.mul_le_mul_right (T₁^[k] n) hpow
  exact (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero (by positivity))).mp hlt

/-- Every `n > 2 ^ (r + 1)` has `τ(n) > r`. -/
theorem lt_tau12_of_two_pow_succ_lt {r n : ℕ} (hn : 2 ^ (r + 1) < n) :
    (r : ℕ∞) < tau12 n := by
  by_contra hnot
  have hle : tau12 n ≤ (r : ℕ∞) := not_lt.mp hnot
  unfold tau12 at hle
  rcases (tauSet_le_coe_iff terminalSet n r).mp hle with ⟨k, hk, hmem⟩
  have hgt : 2 < T₁^[k] n := iterate_T₁_gt_two_of_le hn hk
  rw [mem_terminalSet_iff] at hmem
  omega

/-! ## §1b. Unique Cut Crossing and Disjoint Two-Color Decomposition (`W1982` Eq. (1)) -/

/-- Exact clock shift along an arriving trajectory: if `τ(n) = m` and `k ≤ m`, then
`τ(T₁^[k] n) = m - k`. -/
theorem tau12_iterate_sub {n m k : ℕ} (htau : tau12 n = (m : ℕ∞)) (hk : k ≤ m) :
    tau12 (T₁^[k] n) = ((m - k : ℕ) : ℕ∞) := by
  unfold tau12 at htau ⊢
  rw [tauSet_eq_coe_iff] at htau ⊢
  rcases htau with ⟨hm_mem, hm_min⟩
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    exact hm_mem
  · intro j hj
    rw [← Function.iterate_add_apply]
    exact hm_min (j + k) (by omega)

/-- If `τ(n) = ⊤`, no iterate of `n` ever enters `terminalCut r` (`r ≥ 1`). -/
theorem not_mem_terminalCut_of_tau12_eq_top {r n : ℕ} (hr : 1 ≤ r) (htop : tau12 n = ⊤) (k : ℕ) :
    T₁^[k] n ∉ terminalCut r := by
  intro hmem
  have htau_k : tau12 (T₁^[k] n) = (r : ℕ∞) := ((mem_terminalCut_iff hr (T₁^[k] n)).mp hmem).2
  unfold tau12 at htau_k htop
  rcases (tauSet_eq_coe_iff terminalSet (T₁^[k] n) r).mp htau_k with ⟨hr_mem, _⟩
  rw [← Function.iterate_add_apply] at hr_mem
  exact ((tauSet_eq_top_iff terminalSet n).mp htop (r + k)) hr_mem

/-- **Unique Cut Crossing Theorem**: for `r ≥ 1` and `n > 2 ^ (r + 1)` with `τ(n) = m < ∞`,
`r < m` and the infinite trajectory `{T₁^[k] n}_{k ≥ 0}` visits `terminalCut r` at the **unique**
time `k = m - r` (and never at any `k ≠ m - r`). -/
theorem mem_terminalCut_iterate_iff_of_tau12_eq_coe {r n m : ℕ}
    (hr : 1 ≤ r) (hn : 2 ^ (r + 1) < n) (htau : tau12 n = (m : ℕ∞)) (k : ℕ) :
    T₁^[k] n ∈ terminalCut r ↔ k = m - r := by
  have hrm : r < m := by
    have hlt := lt_tau12_of_two_pow_succ_lt hn
    rw [htau, Nat.cast_lt] at hlt
    exact hlt
  have hpos_n : 0 < n := by
    have : 0 < 2 ^ (r + 1) := by positivity
    omega
  constructor
  · intro hmem
    by_cases hkm : k < m
    · have htau_k : tau12 (T₁^[k] n) = ((m - k : ℕ) : ℕ∞) :=
        tau12_iterate_sub htau (Nat.le_of_lt hkm)
      have htau_r : tau12 (T₁^[k] n) = (r : ℕ∞) :=
        ((mem_terminalCut_iff hr (T₁^[k] n)).mp hmem).2
      rw [htau_k, Nat.cast_inj] at htau_r
      omega
    · have hmk : m ≤ k := not_lt.mp hkm
      have hm_mem : T₁^[m] n ∈ terminalSet := by
        unfold tau12 at htau
        exact ((tauSet_eq_coe_iff terminalSet n m).mp htau).1
      have hsplit : T₁^[k] n = T₁^[k - m] (T₁^[m] n) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmk]
      rw [hsplit] at hmem
      exact absurd hmem (terminalCut_disjoint_after_terminalSet hr hm_mem (k - m))
  · rintro rfl
    rw [mem_terminalCut_iff hr]
    have hkm : m - r < m := by omega
    have hnot_term : T₁^[m - r] n ∉ terminalSet := by
      unfold tau12 at htau
      exact ((tauSet_eq_coe_iff terminalSet n m).mp htau).2 (m - r) hkm
    have hpos_k : 0 < T₁^[m - r] n := iterate_T₁_pos hpos_n (m - r)
    refine ⟨(two_lt_iff_not_mem_terminalSet hpos_k).mpr hnot_term, ?_⟩
    have hsub : tau12 (T₁^[m - r] n) = ((m - (m - r) : ℕ) : ℕ∞) :=
      tau12_iterate_sub htau (by omega)
    have heq : m - (m - r) = r := by omega
    simpa [heq] using hsub

/-- Every arrival at `{1, 2}` from `n > 2 ^ (r + 1)` visits a **unique** site `u ∈ terminalCut r`,
at the **unique** date `k = m - r`. -/
theorem existsUnique_site_and_time_in_terminalCut {r n m : ℕ}
    (hr : 1 ≤ r) (hn : 2 ^ (r + 1) < n) (htau : tau12 n = (m : ℕ∞)) :
    T₁^[m - r] n ∈ terminalCut r ∧
      ∀ k : ℕ, ∀ v ∈ terminalCut r,
        T₁^[k] n = v ↔ k = m - r ∧ v = T₁^[m - r] n := by
  have hmem0 : T₁^[m - r] n ∈ terminalCut r :=
    (mem_terminalCut_iterate_iff_of_tau12_eq_coe hr hn htau (m - r)).mpr rfl
  refine ⟨hmem0, ?_⟩
  intro k v hv
  constructor
  · intro heq
    have hk : k = m - r := by
      apply (mem_terminalCut_iterate_iff_of_tau12_eq_coe hr hn htau k).mp
      simpa [heq] using hv
    exact ⟨hk, by rw [← heq, hk]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Exact two-color dichotomy of hitting times for `E ⊆ terminalCut r` and `n > 2 ^ (r + 1)`:
- if `τ(n) = ⊤`, then `τ_E(n) = ⊤` and `τ_{C_r \ E}(n) = ⊤`;
- if `τ(n) = m < ∞`, then `r < m` and either `(τ_E(n), τ_{C_r \ E}(n)) = (m - r, ⊤)` (when
  `T₁^[m - r] n ∈ E`) or `(τ_E(n), τ_{C_r \ E}(n)) = (⊤, m - r)` (when `T₁^[m - r] n ∈ C_r \ E`). -/
theorem two_color_tauSet_dichotomy {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r) {n : ℕ} (hn : 2 ^ (r + 1) < n) :
    (tau12 n = ⊤ ∧ tauSet E n = ⊤ ∧ tauSet (terminalCut r \ E) n = ⊤) ∨
      ∃ m : ℕ, r < m ∧ tau12 n = (m : ℕ∞) ∧
        ((T₁^[m - r] n ∈ E ∧
            tauSet E n = ((m - r : ℕ) : ℕ∞) ∧ tauSet (terminalCut r \ E) n = ⊤) ∨
          (T₁^[m - r] n ∈ terminalCut r \ E ∧
            tauSet E n = ⊤ ∧ tauSet (terminalCut r \ E) n = ((m - r : ℕ) : ℕ∞))) := by
  classical
  by_cases htop : tau12 n = ⊤
  · left
    refine ⟨htop, ?_, ?_⟩
    · rw [tauSet_eq_top_iff]
      intro k hk
      exact not_mem_terminalCut_of_tau12_eq_top hr htop k (hE hk)
    · rw [tauSet_eq_top_iff]
      intro k hk
      exact not_mem_terminalCut_of_tau12_eq_top hr htop k ((mem_sdiff.mp hk).1)
  · right
    have hlt : tau12 n < ⊤ := lt_top_iff_ne_top.mpr htop
    rcases (tauSet_lt_top_iff terminalSet n).mp hlt with ⟨k, hk⟩
    have hex : ∃ k : ℕ, T₁^[k] n ∈ terminalSet := ⟨k, hk⟩
    let m := Nat.find hex
    have htau : tau12 n = (m : ℕ∞) := by
      unfold tau12 tauSet
      rw [dif_pos hex]
    have hrm : r < m := by
      have h1 := lt_tau12_of_two_pow_succ_lt hn
      rw [htau, Nat.cast_lt] at h1
      exact h1
    refine ⟨m, hrm, htau, ?_⟩
    have hu_cut : T₁^[m - r] n ∈ terminalCut r :=
      (mem_terminalCut_iterate_iff_of_tau12_eq_coe hr hn htau (m - r)).mpr rfl
    by_cases huE : T₁^[m - r] n ∈ E
    · left
      refine ⟨huE, ?_, ?_⟩
      · rw [tauSet_eq_coe_iff]
        refine ⟨huE, fun j hj hjE => ?_⟩
        have hjeq := (mem_terminalCut_iterate_iff_of_tau12_eq_coe hr hn htau j).mp (hE hjE)
        omega
      · rw [tauSet_eq_top_iff]
        intro j hjC
        rcases mem_sdiff.mp hjC with ⟨hjCut, hjNotE⟩
        have hjeq := (mem_terminalCut_iterate_iff_of_tau12_eq_coe hr hn htau j).mp hjCut
        rw [hjeq] at hjNotE
        exact hjNotE huE
    · right
      have huC : T₁^[m - r] n ∈ terminalCut r \ E := mem_sdiff.mpr ⟨hu_cut, huE⟩
      refine ⟨huC, ?_, ?_⟩
      · rw [tauSet_eq_top_iff]
        intro j hjE
        have hjeq := (mem_terminalCut_iterate_iff_of_tau12_eq_coe hr hn htau j).mp (hE hjE)
        rw [hjeq] at hjE
        exact huE hjE
      · rw [tauSet_eq_coe_iff]
        refine ⟨huC, fun j hj hjC => ?_⟩
        have hjeq := (mem_terminalCut_iterate_iff_of_tau12_eq_coe hr hn htau j).mp
          ((mem_sdiff.mp hjC).1)
        omega

/-- Unconditional minimum hitting-time identity (`W1982` §1 & Python `check()` line 245):
for all `r ≥ 1`, `E ⊆ terminalCut r`, and `n > 2 ^ (r + 1)`,
`min (tauSet E n) (tauSet (terminalCut r \ E) n) + (r : ℕ∞) = tau12 n`. -/
theorem min_tauSet_add_eq_tau12 {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r) {n : ℕ} (hn : 2 ^ (r + 1) < n) :
    min (tauSet E n) (tauSet (terminalCut r \ E) n) + (r : ℕ∞) = tau12 n := by
  rcases two_color_tauSet_dichotomy hr hE hn with
    ⟨htop, hE_top, hC_top⟩ | ⟨m, hrm, htau, ⟨_, hE_eq, hC_top⟩ | ⟨_, hE_top, hC_eq⟩⟩
  · rw [htop, hE_top, hC_top, min_self]
    exact le_antisymm le_top le_self_add
  · rw [htau, hE_eq, hC_top, min_eq_left le_top]
    norm_cast
    omega
  · rw [htau, hE_top, hC_eq, min_eq_right le_top]
    norm_cast
    omega

/-- Unconditional maximum hitting-time identity (`W1982` §1 & Python `check()` line 245):
for all `r ≥ 1`, `E ⊆ terminalCut r`, and `n > 2 ^ (r + 1)`, at least one of the two colors is
never visited (`max (tauSet E n) (tauSet (terminalCut r \ E) n) = ⊤`). -/
theorem max_tauSet_eq_top {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r) {n : ℕ} (hn : 2 ^ (r + 1) < n) :
    max (tauSet E n) (tauSet (terminalCut r \ E) n) = ⊤ := by
  rcases two_color_tauSet_dichotomy hr hE hn with
    ⟨_, hE_top, hC_top⟩ | ⟨_, _, _, ⟨_, _, hC_top⟩ | ⟨_, hE_top, _⟩⟩
  · rw [hE_top, hC_top, max_self]
  · rw [hC_top, max_eq_right le_top]
  · rw [hE_top, max_eq_left le_top]

/-- Disjointness of the two terminal colors at any finite deadline `w` for `n > 2 ^ (r + 1)`. -/
theorem hitIndSet_mul_compl_eq_zero {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r) {n : ℕ} (hn : 2 ^ (r + 1) < n) (w : ℕ) :
    hitIndSet E w n * hitIndSet (terminalCut r \ E) w n = 0 := by
  have hmax := max_tauSet_eq_top hr hE hn
  rcases max_choice (tauSet E n) (tauSet (terminalCut r \ E) n) with h1 | h2
  · rw [h1] at hmax
    have h0 : hitIndSet E w n = 0 := by
      rw [hitIndSet_eq_zero_iff, hmax]
      intro hle
      exact absurd (lt_of_le_of_lt hle (ENat.natCast_lt_top w)) (lt_irrefl ⊤)
    rw [h0, zero_mul]
  · rw [h2] at hmax
    have h0 : hitIndSet (terminalCut r \ E) w n = 0 := by
      rw [hitIndSet_eq_zero_iff, hmax]
      intro hle
      exact absurd (lt_of_le_of_lt hle (ENat.natCast_lt_top w)) (lt_irrefl ⊤)
    rw [h0, mul_zero]

/-- Disjointness of the two terminal colors at `w = ∞` for `n > 2 ^ (r + 1)`. -/
theorem hitEverSet_mul_compl_eq_zero {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r) {n : ℕ} (hn : 2 ^ (r + 1) < n) :
    hitEverSet E n * hitEverSet (terminalCut r \ E) n = 0 := by
  have hmax := max_tauSet_eq_top hr hE hn
  rcases max_choice (tauSet E n) (tauSet (terminalCut r \ E) n) with h1 | h2
  · rw [h1] at hmax
    have h0 : hitEverSet E n = 0 := by
      unfold hitEverSet
      rw [hmax, if_neg (lt_irrefl ⊤)]
    rw [h0, zero_mul]
  · rw [h2] at hmax
    have h0 : hitEverSet (terminalCut r \ E) n = 0 := by
      unfold hitEverSet
      rw [hmax, if_neg (lt_irrefl ⊤)]
    rw [h0, mul_zero]

/-- **W1982 Eq. (1) (Finite Deadlines `t ≥ r`)**:
For every `r ≥ 1`, `E ⊆ terminalCut r`, `n > 2 ^ (r + 1)`, and `t ≥ r`,
`1_{τ(n) ≤ t} = g^E_{t - r}(n) + g^{C_r \ E}_{t - r}(n)`. -/
theorem eq_one_indicator_decomp {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r)
    {n : ℕ} (hn : 2 ^ (r + 1) < n) {t : ℕ} (ht : r ≤ t) :
    hitInd12 t n = hitIndSet E (t - r) n + hitIndSet (terminalCut r \ E) (t - r) n := by
  unfold hitInd12
  rcases two_color_tauSet_dichotomy hr hE hn with
    ⟨htop, hE_top, hC_top⟩ | ⟨m, hrm, htau, ⟨_, hE_eq, hC_top⟩ | ⟨_, hE_top, hC_eq⟩⟩
  · unfold tau12 at htop
    unfold hitIndSet
    rw [htop, hE_top, hC_top]
    have hnt : ¬ (⊤ : ℕ∞) ≤ (t : ℕ∞) := fun h =>
      absurd (lt_of_le_of_lt h (ENat.natCast_lt_top t)) (lt_irrefl ⊤)
    have hntr : ¬ (⊤ : ℕ∞) ≤ ((t - r : ℕ) : ℕ∞) := fun h =>
      absurd (lt_of_le_of_lt h (ENat.natCast_lt_top (t - r))) (lt_irrefl ⊤)
    rw [if_neg hnt, if_neg hntr]
  · unfold tau12 at htau
    unfold hitIndSet
    rw [htau, hE_eq, hC_top]
    have hntr : ¬ (⊤ : ℕ∞) ≤ ((t - r : ℕ) : ℕ∞) := fun h =>
      absurd (lt_of_le_of_lt h (ENat.natCast_lt_top (t - r))) (lt_irrefl ⊤)
    rw [if_neg hntr, add_zero]
    by_cases hmt : m ≤ t
    · have h1 : (m : ℕ∞) ≤ (t : ℕ∞) := Nat.cast_le.mpr hmt
      have h2 : ((m - r : ℕ) : ℕ∞) ≤ ((t - r : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      rw [if_pos h1, if_pos h2]
    · have h1 : ¬ (m : ℕ∞) ≤ (t : ℕ∞) := by rw [Nat.cast_le]; exact hmt
      have h2 : ¬ ((m - r : ℕ) : ℕ∞) ≤ ((t - r : ℕ) : ℕ∞) := by
        rw [Nat.cast_le]; omega
      rw [if_neg h1, if_neg h2]
  · unfold tau12 at htau
    unfold hitIndSet
    rw [htau, hE_top, hC_eq]
    have hntr : ¬ (⊤ : ℕ∞) ≤ ((t - r : ℕ) : ℕ∞) := fun h =>
      absurd (lt_of_le_of_lt h (ENat.natCast_lt_top (t - r))) (lt_irrefl ⊤)
    rw [if_neg hntr, zero_add]
    by_cases hmt : m ≤ t
    · have h1 : (m : ℕ∞) ≤ (t : ℕ∞) := Nat.cast_le.mpr hmt
      have h2 : ((m - r : ℕ) : ℕ∞) ≤ ((t - r : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      rw [if_pos h1, if_pos h2]
    · have h1 : ¬ (m : ℕ∞) ≤ (t : ℕ∞) := by rw [Nat.cast_le]; exact hmt
      have h2 : ¬ ((m - r : ℕ) : ℕ∞) ≤ ((t - r : ℕ) : ℕ∞) := by
        rw [Nat.cast_le]; omega
      rw [if_neg h1, if_neg h2]

/-- Real-valued cast of **W1982 Eq. (1)** at finite deadlines `t ≥ r`. -/
theorem eq_one_indicator_decomp_real {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r)
    {n : ℕ} (hn : 2 ^ (r + 1) < n) {t : ℕ} (ht : r ≤ t) :
    (hitInd12 t n : ℝ) =
      (hitIndSet E (t - r) n : ℝ) + (hitIndSet (terminalCut r \ E) (t - r) n : ℝ) := by
  exact_mod_cast eq_one_indicator_decomp hr hE hn ht

/-- **W1982 Eq. (1) at `t = ∞` (`w = ∞`)**:
For every `r ≥ 1`, `E ⊆ terminalCut r`, and `n > 2 ^ (r + 1)`,
`1_{τ(n) < ⊤} = g^E_∞(n) + g^{C_r \ E}_∞(n)`. -/
theorem eq_one_indicator_decomp_top {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r) {n : ℕ} (hn : 2 ^ (r + 1) < n) :
    hitEver12 n = hitEverSet E n + hitEverSet (terminalCut r \ E) n := by
  unfold hitEver12
  rcases two_color_tauSet_dichotomy hr hE hn with
    ⟨htop, hE_top, hC_top⟩ | ⟨m, _, htau, ⟨_, hE_eq, hC_top⟩ | ⟨_, hE_top, hC_eq⟩⟩
  · unfold tau12 at htop
    unfold hitEverSet
    rw [htop, hE_top, hC_top, if_neg (lt_irrefl ⊤)]
  · unfold tau12 at htau
    unfold hitEverSet
    rw [htau, hE_eq, hC_top,
      if_pos (ENat.natCast_lt_top m),
      if_pos (ENat.natCast_lt_top (m - r)),
      if_neg (lt_irrefl ⊤)]
  · unfold tau12 at htau
    unfold hitEverSet
    rw [htau, hE_top, hC_eq,
      if_pos (ENat.natCast_lt_top m),
      if_neg (lt_irrefl ⊤),
      if_pos (ENat.natCast_lt_top (m - r))]

/-! ## §2–§3. High-Level Parent/Child Hit Monotonicity, Cutoff Complement Variation, and
Dyadic Band Threshold Extraction (`W1982` Eqs. (2), (4), (5)) -/

/-- On any high level above `E` (`∀ u ∈ E, u < 2 * n`), `τ_E(2 * n) = τ_E(n) + 1`. -/
theorem tauSet_even_child {E : Finset ℕ} {n : ℕ} (hE : ∀ u ∈ E, u < 2 * n) :
    tauSet E (2 * n) = tauSet E n + 1 := by
  have hnot : 2 * n ∉ E := fun hmem => Nat.lt_irrefl (2 * n) (hE (2 * n) hmem)
  rw [tauSet_of_not_mem hnot, T₁_even]

/-- On any high level above `E` (`∀ u ∈ E, u < 2 * n`), `τ_E(2 * n + 1) = τ_E(3 * n + 2) + 1`. -/
theorem tauSet_odd_child {E : Finset ℕ} {n : ℕ} (hE : ∀ u ∈ E, u < 2 * n) :
    tauSet E (2 * n + 1) = tauSet E (3 * n + 2) + 1 := by
  have hnot : 2 * n + 1 ∉ E := fun hmem => by
    have hlt := hE (2 * n + 1) hmem
    omega
  rw [tauSet_of_not_mem hnot, T₁_odd]

/-- **W1982 §2 Item 1 (Even Child → Parent at `w - 1`)**:
If `∀ u ∈ E, u < 2 * n` and `w ≥ 1`, then `g^E_w(2 * n) = 1 → g^E_{w - 1}(n) = 1`. -/
theorem even_child_hit_imp_parent_prev {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n) (hw : 1 ≤ w)
    (hhit : hitIndSet E w (2 * n) = 1) :
    hitIndSet E (w - 1) n = 1 := by
  rw [hitIndSet_eq_one_iff] at hhit ⊢
  rw [tauSet_even_child hE] at hhit
  have hlt : tauSet E n < ⊤ := by
    have hlt1 : tauSet E n + 1 < ⊤ := lt_of_le_of_lt hhit (ENat.natCast_lt_top w)
    exact lt_of_le_of_lt le_self_add hlt1
  rcases (tauSet_lt_top_iff E n).mp hlt with ⟨k, hk⟩
  have hex : ∃ k : ℕ, T₁^[k] n ∈ E := ⟨k, hk⟩
  unfold tauSet at hhit ⊢
  rw [dif_pos hex] at hhit ⊢
  have hw_eq : (w : ℕ∞) = ((w - 1 + 1 : ℕ) : ℕ∞) := by congr 1; omega
  rw [hw_eq] at hhit
  norm_cast at hhit ⊢
  omega

/-- **W1982 §2 Item 1 (Even Child → Parent at `w`)**:
If `∀ u ∈ E, u < 2 * n`, an even child `2 * n` cannot be a hit at deadline `w` unless its parent
`n` is already a hit at deadline `w`. -/
theorem even_child_hit_imp_parent {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n) (hhit : hitIndSet E w (2 * n) = 1) :
    hitIndSet E w n = 1 := by
  cases w with
  | zero =>
      rw [hitIndSet_eq_one_iff, tauSet_even_child hE] at hhit
      have h1 : (1 : ℕ∞) ≤ (0 : ℕ∞) := le_trans le_add_self hhit
      norm_cast at h1
  | succ w' =>
      have hprev := even_child_hit_imp_parent_prev hE (by omega : 1 ≤ w' + 1) hhit
      have hmono := hitIndSet_mono_deadline (E := E) (by omega : w' ≤ w' + 1) n
      have hle1 := hitIndSet_le_one E (w' + 1) n
      simpa using le_antisymm hle1 (by simpa using hprev.symm.le.trans hmono)

theorem hitIndSet_even_child_le_parent {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n) :
    hitIndSet E w (2 * n) ≤ hitIndSet E w n := by
  rcases hitIndSet_eq_zero_or_one E w (2 * n) with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · rw [h1, even_child_hit_imp_parent hE h1]

/-- Even-child hit equivalence at `w = ∞`: `g^E_∞(2 * n) = g^E_∞(n)` for `∀ u ∈ E, u < 2 * n`. -/
theorem hitEverSet_even_child {E : Finset ℕ} {n : ℕ} (hE : ∀ u ∈ E, u < 2 * n) :
    hitEverSet E (2 * n) = hitEverSet E n := by
  unfold hitEverSet
  rw [tauSet_even_child hE]
  by_cases h : tauSet E n < ⊤
  · have h1 : tauSet E n + 1 < ⊤ := by
      rcases (tauSet_lt_top_iff E n).mp h with ⟨k, hk⟩
      have hex : ∃ k : ℕ, T₁^[k] n ∈ E := ⟨k, hk⟩
      unfold tauSet
      rw [dif_pos hex]
      exact_mod_cast ENat.natCast_lt_top (Nat.find hex + 1)
    rw [if_pos h1, if_pos h]
  · have htop : tauSet E n = ⊤ := not_lt_top_iff.mp h
    have htop1 : tauSet E n + 1 = ⊤ := by
      rw [htop]
      exact le_antisymm le_top le_self_add
    have hnot1 : ¬ tauSet E n + 1 < ⊤ := by rw [htop1]; exact lt_irrefl ⊤
    rw [if_neg hnot1, if_neg h]

/-- **W1982 §2 Item 1 (Odd Child → `3 * n + 2` at `w - 1`)**:
If `∀ u ∈ E, u < 2 * n` and `w ≥ 1`, then `g^E_w(2 * n + 1) = 1 → g^E_{w - 1}(3 * n + 2) = 1`. -/
theorem odd_child_hit_imp_step_prev {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n) (hw : 1 ≤ w)
    (hhit : hitIndSet E w (2 * n + 1) = 1) :
    hitIndSet E (w - 1) (3 * n + 2) = 1 := by
  rw [hitIndSet_eq_one_iff] at hhit ⊢
  rw [tauSet_odd_child hE] at hhit
  have hlt : tauSet E (3 * n + 2) < ⊤ := by
    have hlt1 : tauSet E (3 * n + 2) + 1 < ⊤ := lt_of_le_of_lt hhit (ENat.natCast_lt_top w)
    exact lt_of_le_of_lt le_self_add hlt1
  rcases (tauSet_lt_top_iff E (3 * n + 2)).mp hlt with ⟨k, hk⟩
  have hex : ∃ k : ℕ, T₁^[k] (3 * n + 2) ∈ E := ⟨k, hk⟩
  unfold tauSet at hhit ⊢
  rw [dif_pos hex] at hhit ⊢
  have hw_eq : (w : ℕ∞) = ((w - 1 + 1 : ℕ) : ℕ∞) := by congr 1; omega
  rw [hw_eq] at hhit
  norm_cast at hhit ⊢
  omega

/-- **W1982 §2 Item 1 (Odd Child → `3 * n + 2` at `w`)**:
If `∀ u ∈ E, u < 2 * n`, a hit on the odd child `2 * n + 1` at deadline `w` implies a hit at
`3 * n + 2` by the same deadline `w`. -/
theorem odd_child_hit_imp_step {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n) (hhit : hitIndSet E w (2 * n + 1) = 1) :
    hitIndSet E w (3 * n + 2) = 1 := by
  cases w with
  | zero =>
      rw [hitIndSet_eq_one_iff, tauSet_odd_child hE] at hhit
      have h1 : (1 : ℕ∞) ≤ (0 : ℕ∞) := le_trans le_add_self hhit
      norm_cast at h1
  | succ w' =>
      have hprev := odd_child_hit_imp_step_prev hE (by omega : 1 ≤ w' + 1) hhit
      have hmono := hitIndSet_mono_deadline (E := E) (by omega : w' ≤ w' + 1) (3 * n + 2)
      have hle1 := hitIndSet_le_one E (w' + 1) (3 * n + 2)
      simpa using le_antisymm hle1 (by simpa using hprev.symm.le.trans hmono)

theorem hitIndSet_odd_child_le_step {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n) :
    hitIndSet E w (2 * n + 1) ≤ hitIndSet E w (3 * n + 2) := by
  rcases hitIndSet_eq_zero_or_one E w (2 * n + 1) with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · rw [h1, odd_child_hit_imp_step hE h1]

/-- Odd-child hit equivalence at `w = ∞`: `g^E_∞(2 * n + 1) = g^E_∞(3 * n + 2)` for
`∀ u ∈ E, u < 2 * n`. -/
theorem hitEverSet_odd_child {E : Finset ℕ} {n : ℕ} (hE : ∀ u ∈ E, u < 2 * n) :
    hitEverSet E (2 * n + 1) = hitEverSet E (3 * n + 2) := by
  unfold hitEverSet
  rw [tauSet_odd_child hE]
  by_cases h : tauSet E (3 * n + 2) < ⊤
  · have h1 : tauSet E (3 * n + 2) + 1 < ⊤ := by
      rcases (tauSet_lt_top_iff E (3 * n + 2)).mp h with ⟨k, hk⟩
      have hex : ∃ k : ℕ, T₁^[k] (3 * n + 2) ∈ E := ⟨k, hk⟩
      unfold tauSet
      rw [dif_pos hex]
      exact_mod_cast ENat.natCast_lt_top (Nat.find hex + 1)
    rw [if_pos h1, if_pos h]
  · have htop : tauSet E (3 * n + 2) = ⊤ := not_lt_top_iff.mp h
    have htop1 : tauSet E (3 * n + 2) + 1 = ⊤ := by
      rw [htop]
      exact le_antisymm le_top le_self_add
    have hnot1 : ¬ tauSet E (3 * n + 2) + 1 < ⊤ := by rw [htop1]; exact lt_irrefl ⊤
    rw [if_neg hnot1, if_neg h]

/-- **W1982 §2 Eq. (4) & §3 Line 96 (Disagreement Summand Forces Sibling Jump)**:
Whenever `∀ u ∈ E, u < 2 * n`, every contribution `(1 - g(n)) * g(2 * n + 1) = 1` in `D` forces
`g(n) = 0 ∧ g(3 * n + 2) = 1` (and hence `|g(3 * n + 2) - g(n)| = 1`). -/
theorem disagreement_term_forces_sibling_jump {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n)
    (hterm : (1 - hitIndSet E w n) * hitIndSet E w (2 * n + 1) = 1) :
    hitIndSet E w n = 0 ∧ hitIndSet E w (3 * n + 2) = 1 := by
  rcases hitIndSet_eq_zero_or_one E w n with hn0 | hn1
  · rcases hitIndSet_eq_zero_or_one E w (2 * n + 1) with ho0 | ho1
    · rw [hn0, ho0] at hterm; omega
    · exact ⟨hn0, odd_child_hit_imp_step hE ho1⟩
  · rw [hn1] at hterm; omega

/-- Pointwise dominance of the disagreement summand in `D` (`W1982` line 69) by the sibling jump
integrand `|g(3 * n + 2) - g(n)|` of `q_m` (`W1982` line 93). -/
theorem disagreement_term_le_sibling_gap_real {E : Finset ℕ} {n w : ℕ}
    (hE : ∀ u ∈ E, u < 2 * n) :
    (1 - (hitIndSet E w n : ℝ)) * (hitIndSet E w (2 * n + 1) : ℝ) ≤
      |(hitIndSet E w (3 * n + 2) : ℝ) - (hitIndSet E w n : ℝ)| := by
  rcases hitIndSet_eq_zero_or_one E w n with hn0 | hn1
  · rcases hitIndSet_eq_zero_or_one E w (2 * n + 1) with ho0 | ho1
    · rw [hn0, ho0]; norm_num
    · have h3 := odd_child_hit_imp_step hE ho1
      rw [hn0, ho1, h3]; norm_num
  · rw [hn1]; norm_num

/-! ### §3b. Cutoff Complement Variation Invariance (`g ↦ 1 - g` inside `I_m = [a, b)`) -/

/-- Indicator `1_{[a, b)}(y)` of a half-open real dyadic band `I_m = [a, b)`. -/
noncomputable def bandInd (a b y : ℝ) : ℝ :=
  open Classical in
  if a ≤ y ∧ y < b then 1 else 0

/-- Cutoff function `F(y) = 1_{[a, b)}(y) * g(y)` (`W1982` §1 line 37). -/
noncomputable def cutoffFn (a b : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  bandInd a b y * g y

/-- Complemented cutoff function `F_comp(y) = 1_{[a, b)}(y) * (1 - g(y))` (`W1982` §1 line 52). -/
noncomputable def cutoffCompFn (a b : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  bandInd a b y * (1 - g y)

/-- **W1982 §3 Line 110 (`q_m` Invariance under Complement)**:
Complementing `g ↦ 1 - g` leaves every sibling difference `|g(x₁) - g(x₂)|` strictly identical. -/
theorem sibling_gap_complement_inv {α : Type*} (g : α → ℝ) (x₁ x₂ : α) :
    |(1 - g x₁) - (1 - g x₂)| = |g x₁ - g x₂| := by
  have h : (1 - g x₁) - (1 - g x₂) = -(g x₁ - g x₂) := by ring
  rw [h, abs_neg]

/-- **W1982 §1 Line 52 (Interior Cutoff Variation Invariance)**:
Whenever `y` and `y + z` both lie inside `[a, b)` (or more generally have identical membership in
`[a, b)`), complementing `g ↦ 1 - g` negates the increment and leaves `|F(y + z) - F(y)|`
identically unchanged. -/
theorem cutoff_variation_eq_of_same_band {a b y z : ℝ} (g : ℝ → ℝ)
    (hsame : (a ≤ y ∧ y < b) ↔ (a ≤ y + z ∧ y + z < b)) :
    |cutoffCompFn a b g (y + z) - cutoffCompFn a b g y| =
      |cutoffFn a b g (y + z) - cutoffFn a b g y| := by
  classical
  unfold cutoffCompFn cutoffFn bandInd
  by_cases hy : a ≤ y ∧ y < b
  · have hyz : a ≤ y + z ∧ y + z < b := hsame.mp hy
    rw [if_pos hy, if_pos hyz]
    have hneg : 1 * (1 - g (y + z)) - 1 * (1 - g y) = -(1 * g (y + z) - 1 * g y) := by ring
    rw [hneg, abs_neg]
  · have hyz : ¬ (a ≤ y + z ∧ y + z < b) := fun h => hy (hsame.mpr h)
    rw [if_neg hy, if_neg hyz]
    simp

theorem cutoff_interior_variation_inv {a b y z : ℝ} (g : ℝ → ℝ)
    (hy : a ≤ y ∧ y < b) (hyz : a ≤ y + z ∧ y + z < b) :
    |cutoffCompFn a b g (y + z) - cutoffCompFn a b g y| =
      |cutoffFn a b g (y + z) - cutoffFn a b g y| :=
  cutoff_variation_eq_of_same_band g ⟨fun _ => hyz, fun _ => hy⟩

/-- **Pointwise Cutoff Complement Difference Bound**:
Whenever `0 ≤ g(y) ≤ 1` for all `y`, the pointwise change in `|F(y + z) - F(y)|` under
`g ↦ 1 - g` is bounded everywhere by `|1_{[a, b)}(y + z) - 1_{[a, b)}(y)|`. -/
theorem cutoff_pointwise_variation_diff_le {a b : ℝ} {g : ℝ → ℝ}
    (hg : ∀ u : ℝ, 0 ≤ g u ∧ g u ≤ 1) (y z : ℝ) :
    |(|cutoffCompFn a b g (y + z) - cutoffCompFn a b g y| -
        |cutoffFn a b g (y + z) - cutoffFn a b g y|)| ≤
      |bandInd a b (y + z) - bandInd a b y| := by
  classical
  unfold cutoffCompFn cutoffFn bandInd
  by_cases hy : a ≤ y ∧ y < b
  · by_cases hyz : a ≤ y + z ∧ y + z < b
    · rw [if_pos hy, if_pos hyz]
      have hneg : 1 * (1 - g (y + z)) - 1 * (1 - g y) = -(1 * g (y + z) - 1 * g y) := by ring
      rw [hneg, abs_neg]
      simp
    · rw [if_pos hy, if_neg hyz]
      rcases hg y with ⟨h0, h1⟩
      have ha1 : |0 * (1 - g (y + z)) - 1 * (1 - g y)| = 1 - g y := by
        have : 0 * (1 - g (y + z)) - 1 * (1 - g y) = -(1 - g y) := by ring
        rw [this, abs_neg, abs_of_nonneg (by linarith)]
      have ha2 : |0 * g (y + z) - 1 * g y| = g y := by
        have : 0 * g (y + z) - 1 * g y = -g y := by ring
        rw [this, abs_neg, abs_of_nonneg h0]
      have ha3 : |(0 : ℝ) - 1| = 1 := by norm_num
      rw [ha1, ha2, ha3, abs_le]
      constructor <;> linarith
  · by_cases hyz : a ≤ y + z ∧ y + z < b
    · rw [if_neg hy, if_pos hyz]
      rcases hg (y + z) with ⟨h0, h1⟩
      have ha1 : |1 * (1 - g (y + z)) - 0 * (1 - g y)| = 1 - g (y + z) := by
        have : 1 * (1 - g (y + z)) - 0 * (1 - g y) = 1 - g (y + z) := by ring
        rw [this, abs_of_nonneg (by linarith)]
      have ha2 : |1 * g (y + z) - 0 * g y| = g (y + z) := by
        have : 1 * g (y + z) - 0 * g y = g (y + z) := by ring
        rw [this, abs_of_nonneg h0]
      have ha3 : |(1 : ℝ) - 0| = 1 := by norm_num
      rw [ha1, ha2, ha3, abs_le]
      constructor <;> linarith
    · rw [if_neg hy, if_neg hyz]
      simp

/-- Exact two-strip support bound for `|1_{[a, b)}(y + z) - 1_{[a, b)}(y)|` when `0 ≤ z` and
`a ≤ b`: the boundary discrepancy is majorized by `1_{[a - z, a)}(y) + 1_{[b - z, b)}(y)`,
two strips of length `z` each (total length `2 * z = 2 * |z|`). -/
theorem bandInd_diff_le_two_strips_nonneg {a b z : ℝ} (_hab : a ≤ b) (hz : 0 ≤ z) (y : ℝ) :
    |bandInd a b (y + z) - bandInd a b y| ≤
      bandInd (a - z) a y + bandInd (b - z) b y := by
  classical
  unfold bandInd
  by_cases hy : a ≤ y ∧ y < b
  · by_cases hyz : a ≤ y + z ∧ y + z < b
    · rw [if_pos hy, if_pos hyz]
      split_ifs <;> norm_num
    · rw [if_pos hy, if_neg hyz]
      have hstrip2 : b - z ≤ y ∧ y < b := by
        refine ⟨?_, hy.2⟩
        by_contra hlt
        apply hyz
        exact ⟨by linarith [hy.1], by linarith⟩
      rw [if_pos hstrip2]
      split_ifs <;> norm_num
  · by_cases hyz : a ≤ y + z ∧ y + z < b
    · rw [if_neg hy, if_pos hyz]
      have hstrip1 : a - z ≤ y ∧ y < a := by
        refine ⟨by linarith [hyz.1], ?_⟩
        by_contra hge
        apply hy
        exact ⟨by linarith, by linarith [hyz.2]⟩
      rw [if_pos hstrip1]
      split_ifs <;> norm_num
    · rw [if_neg hy, if_neg hyz]
      split_ifs <;> norm_num

/-- Exact two-strip support bound for `|1_{[a, b)}(y + z) - 1_{[a, b)}(y)|` when `z ≤ 0` and
`a ≤ b`: the boundary discrepancy is majorized by `1_{[a, a - z)}(y) + 1_{[b, b - z)}(y)`,
two strips of length `-z = |z|` each (total length `2 * |z|`). -/
theorem bandInd_diff_le_two_strips_nonpos {a b z : ℝ} (_hab : a ≤ b) (hz : z ≤ 0) (y : ℝ) :
    |bandInd a b (y + z) - bandInd a b y| ≤
      bandInd a (a - z) y + bandInd b (b - z) y := by
  classical
  unfold bandInd
  by_cases hy : a ≤ y ∧ y < b
  · by_cases hyz : a ≤ y + z ∧ y + z < b
    · rw [if_pos hy, if_pos hyz]
      split_ifs <;> norm_num
    · rw [if_pos hy, if_neg hyz]
      have hstrip1 : a ≤ y ∧ y < a - z := by
        refine ⟨hy.1, ?_⟩
        by_contra hge
        apply hyz
        exact ⟨by linarith, by linarith [hy.2]⟩
      rw [if_pos hstrip1]
      split_ifs <;> norm_num
  · by_cases hyz : a ≤ y + z ∧ y + z < b
    · rw [if_neg hy, if_pos hyz]
      have hstrip2 : b ≤ y ∧ y < b - z := by
        refine ⟨?_, by linarith [hyz.2]⟩
        by_contra hlt
        apply hy
        exact ⟨by linarith [hyz.1], by linarith⟩
      rw [if_pos hstrip2]
      split_ifs <;> norm_num
    · rw [if_neg hy, if_neg hyz]
      split_ifs <;> norm_num

/-- **W1982 §1 Line 52 & §3 Line 110 (Integral `2 * |z|` Cutoff Shift Bound)**:
For any monotone additive integral functional `I : (ℝ → ℝ) → ℝ` assigning length at most `v - u`
to every half-open interval `[u, v)` (`u ≤ v`), complementing `g ↦ 1 - g` (`0 ≤ g ≤ 1`) inside
`I_m = [a, b)` (`a ≤ b`) shifts `W(z) = I (fun y => |F(y + z) - F(y)|)` by at most `2 * |z|`
(in particular by at most `2 * B * α` at `z = B * α ≥ 0`). -/
theorem cutoff_integral_variation_shift_le_two_abs
    (I : (ℝ → ℝ) → ℝ)
    (hmono : ∀ f₁ f₂ : ℝ → ℝ, (∀ y, f₁ y ≤ f₂ y) → I f₁ ≤ I f₂)
    (hadd : ∀ f₁ f₂ : ℝ → ℝ, I (fun y => f₁ y + f₂ y) = I f₁ + I f₂)
    (hsub : ∀ f₁ f₂ : ℝ → ℝ, I (fun y => f₁ y - f₂ y) = I f₁ - I f₂)
    (hband : ∀ u v : ℝ, u ≤ v → I (bandInd u v) ≤ v - u)
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ∀ u : ℝ, 0 ≤ g u ∧ g u ≤ 1) (z : ℝ) :
    |I (fun y => |cutoffCompFn a b g (y + z) - cutoffCompFn a b g y|) -
        I (fun y => |cutoffFn a b g (y + z) - cutoffFn a b g y|)| ≤ 2 * |z| := by
  let fc : ℝ → ℝ := fun y => |cutoffCompFn a b g (y + z) - cutoffCompFn a b g y|
  let f0 : ℝ → ℝ := fun y => |cutoffFn a b g (y + z) - cutoffFn a b g y|
  let dB : ℝ → ℝ := fun y => |bandInd a b (y + z) - bandInd a b y|
  have hpt : ∀ y, |fc y - f0 y| ≤ dB y := fun y => cutoff_pointwise_variation_diff_le hg y z
  have hIdB : I dB ≤ 2 * |z| := by
    by_cases hz : 0 ≤ z
    · have hle : I dB ≤ I (fun y => bandInd (a - z) a y + bandInd (b - z) b y) :=
        hmono dB _ (bandInd_diff_le_two_strips_nonneg hab hz)
      rw [hadd] at hle
      have hb1 := hband (a - z) a (by linarith)
      have hb2 := hband (b - z) b (by linarith)
      rw [abs_of_nonneg hz]
      linarith
    · have hz' : z ≤ 0 := le_of_not_ge hz
      have hle : I dB ≤ I (fun y => bandInd a (a - z) y + bandInd b (b - z) y) :=
        hmono dB _ (bandInd_diff_le_two_strips_nonpos hab hz')
      rw [hadd] at hle
      have hb1 := hband a (a - z) (by linarith)
      have hb2 := hband b (b - z) (by linarith)
      rw [abs_of_nonpos hz']
      linarith
  rw [abs_le]
  constructor
  · have h1 : I (fun y => f0 y - fc y) ≤ I dB :=
      hmono _ dB fun y => le_trans (le_abs_self (f0 y - fc y)) (by simpa [abs_sub_comm] using hpt y)
    rw [hsub] at h1
    linarith
  · have h1 : I (fun y => fc y - f0 y) ≤ I dB :=
      hmono _ dB fun y => le_trans (le_abs_self (fc y - f0 y)) (hpt y)
    rw [hsub] at h1
    linarith

/-- Any half-open strip `[u, u + m * δ)` (`δ > 0`) contains at most `m` points of an arbitrary
shifted integer mesh `y₀ + i * δ`. -/
theorem card_filter_int_mesh_strip_le (S : Finset ℤ) (u y₀ δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    (S.filter fun i : ℤ => u ≤ y₀ + (i : ℝ) * δ ∧ y₀ + (i : ℝ) * δ < u + (m : ℝ) * δ).card ≤ m := by
  let A := S.filter fun i : ℤ => u ≤ y₀ + (i : ℝ) * δ ∧ y₀ + (i : ℝ) * δ < u + (m : ℝ) * δ
  change A.card ≤ m
  by_cases hA : A.Nonempty
  · let i₀ := A.min' hA
    have hi₀ : i₀ ∈ A := Finset.min'_mem A hA
    have hi₀_low : u ≤ y₀ + (i₀ : ℝ) * δ := (Finset.mem_filter.mp hi₀).2.1
    have hsub : A ⊆ Finset.Ico i₀ (i₀ + (m : ℤ)) := by
      intro i hi
      rw [Finset.mem_Ico]
      refine ⟨Finset.min'_le A i hi, ?_⟩
      have hi_high : y₀ + (i : ℝ) * δ < u + (m : ℝ) * δ := (Finset.mem_filter.mp hi).2.2
      have hmul : (i : ℝ) * δ < ((i₀ + (m : ℤ) : ℤ) : ℝ) * δ := by
        push_cast
        linarith
      have hcast : ((i : ℤ) : ℝ) < ((i₀ + (m : ℤ) : ℤ) : ℝ) :=
        lt_of_mul_lt_mul_right hmul (le_of_lt hδ)
      exact Int.cast_lt.mp hcast
    calc
      A.card ≤ (Finset.Ico i₀ (i₀ + (m : ℤ))).card := Finset.card_le_card hsub
      _ = m := by simp [Int.card_Ico]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

/-- **Uniform-Mesh `2 * |d * δ|` Cutoff Variation Shift Bound**:
On any finite uniform grid `{y₀ + i * δ : i ∈ S}` (`δ > 0`) and integer step shift `z = d * δ`,
complementing `g ↦ 1 - g` (`0 ≤ g ≤ 1`) inside `[a, b)` (`a ≤ b`) shifts the Riemann-sum variation
`δ * ∑_{i ∈ S} |F(y_i + d * δ) - F(y_i)|` by at most `2 * |d * δ|`. -/
theorem cutoff_mesh_variation_shift_le_two_abs
    (S : Finset ℤ) {a b y₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : ∀ u : ℝ, 0 ≤ g u ∧ g u ≤ 1) (d : ℤ) :
    |δ * (∑ i ∈ S, |cutoffCompFn a b g (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
            cutoffCompFn a b g (y₀ + (i : ℝ) * δ)|) -
        δ * (∑ i ∈ S, |cutoffFn a b g (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
            cutoffFn a b g (y₀ + (i : ℝ) * δ)|)| ≤
      2 * |(d : ℝ) * δ| := by
  have hdiff :
      |δ * (∑ i ∈ S, |cutoffCompFn a b g (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
              cutoffCompFn a b g (y₀ + (i : ℝ) * δ)|) -
          δ * (∑ i ∈ S, |cutoffFn a b g (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
              cutoffFn a b g (y₀ + (i : ℝ) * δ)|)| ≤
        δ * ∑ i ∈ S, |bandInd a b (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
            bandInd a b (y₀ + (i : ℝ) * δ)| := by
    rw [← mul_sub, abs_mul, abs_of_pos hδ]
    gcongr
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum fun i _ =>
      cutoff_pointwise_variation_diff_le hg (y₀ + (i : ℝ) * δ) ((d : ℝ) * δ)
  refine le_trans hdiff ?_
  have hsum_strip : ∀ u : ℝ, ∀ m : ℕ,
      (∑ i ∈ S, bandInd u (u + (m : ℝ) * δ) (y₀ + (i : ℝ) * δ)) ≤ (m : ℝ) := by
    intro u m
    classical
    have hrew : (∑ i ∈ S, bandInd u (u + (m : ℝ) * δ) (y₀ + (i : ℝ) * δ)) =
        ((S.filter fun i : ℤ =>
          u ≤ y₀ + (i : ℝ) * δ ∧ y₀ + (i : ℝ) * δ < u + (m : ℝ) * δ).card : ℝ) := by
      unfold bandInd
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hrew]
    exact_mod_cast card_filter_int_mesh_strip_le S u y₀ δ hδ m
  by_cases hd : 0 ≤ d
  · let m : ℕ := d.natAbs
    have hdm : (d : ℝ) = (m : ℝ) := by
      have : (m : ℤ) = d := Int.natAbs_of_nonneg hd
      exact_mod_cast this.symm
    have hle_sum :
        (∑ i ∈ S, |bandInd a b (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
            bandInd a b (y₀ + (i : ℝ) * δ)|) ≤ 2 * (m : ℝ) := by
      have h1 :
          (∑ i ∈ S, |bandInd a b (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
              bandInd a b (y₀ + (i : ℝ) * δ)|) ≤
            (∑ i ∈ S, bandInd (a - (m : ℝ) * δ) a (y₀ + (i : ℝ) * δ)) +
              (∑ i ∈ S, bandInd (b - (m : ℝ) * δ) b (y₀ + (i : ℝ) * δ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdm]
        exact bandInd_diff_le_two_strips_nonneg hab (by positivity) (y₀ + (i : ℝ) * δ)
      have hsA : (∑ i ∈ S, bandInd (a - (m : ℝ) * δ) a (y₀ + (i : ℝ) * δ)) ≤ (m : ℝ) := by
        have hrewA : ∀ y : ℝ,
            bandInd (a - (m : ℝ) * δ) a y =
              bandInd (a - (m : ℝ) * δ) ((a - (m : ℝ) * δ) + (m : ℝ) * δ) y := fun y => by
          congr 1; ring
        simp_rw [hrewA]
        exact hsum_strip (a - (m : ℝ) * δ) m
      have hsB : (∑ i ∈ S, bandInd (b - (m : ℝ) * δ) b (y₀ + (i : ℝ) * δ)) ≤ (m : ℝ) := by
        have hrewB : ∀ y : ℝ,
            bandInd (b - (m : ℝ) * δ) b y =
              bandInd (b - (m : ℝ) * δ) ((b - (m : ℝ) * δ) + (m : ℝ) * δ) y := fun y => by
          congr 1; ring
        simp_rw [hrewB]
        exact hsum_strip (b - (m : ℝ) * δ) m
      linarith
    have habs : |(d : ℝ) * δ| = (m : ℝ) * δ := by
      rw [hdm, abs_of_nonneg (by positivity)]
    rw [habs]
    nlinarith
  · have hdneg : d ≤ 0 := le_of_not_ge hd
    let m : ℕ := d.natAbs
    have hdm : (d : ℝ) = -(m : ℝ) := by
      have : -(m : ℤ) = d := by
        have h := Int.ofNat_natAbs_of_nonpos hdneg
        omega
      exact_mod_cast this.symm
    have hle_sum :
        (∑ i ∈ S, |bandInd a b (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
            bandInd a b (y₀ + (i : ℝ) * δ)|) ≤ 2 * (m : ℝ) := by
      have h1 :
          (∑ i ∈ S, |bandInd a b (y₀ + (i : ℝ) * δ + (d : ℝ) * δ) -
              bandInd a b (y₀ + (i : ℝ) * δ)|) ≤
            (∑ i ∈ S, bandInd a (a + (m : ℝ) * δ) (y₀ + (i : ℝ) * δ)) +
              (∑ i ∈ S, bandInd b (b + (m : ℝ) * δ) (y₀ + (i : ℝ) * δ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hstep := bandInd_diff_le_two_strips_nonpos hab
          (by rw [hdm]; nlinarith : (d : ℝ) * δ ≤ 0) (y₀ + (i : ℝ) * δ)
        have ha_eq : a - (d : ℝ) * δ = a + (m : ℝ) * δ := by rw [hdm]; ring
        have hb_eq : b - (d : ℝ) * δ = b + (m : ℝ) * δ := by rw [hdm]; ring
        simpa [ha_eq, hb_eq] using hstep
      have hsA := hsum_strip a m
      have hsB := hsum_strip b m
      linarith
    have habs : |(d : ℝ) * δ| = (m : ℝ) * δ := by
      rw [hdm, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs]
    nlinarith

/-! ### §3c. Dyadic Band Threshold Extraction (`W1982` Eq. (5) → Eq. (2)) -/

/-- **W1982 §3 Dyadic Band Threshold Extraction (Direct Form)**:
Whenever `D ≤ C₁ * ∑_{m ∈ bands} (Γ_m + err_m)` with `C₁ > 0`, `∑ err_m ≤ E_tot`, and
`∑_{Γ_m < thr_m} Γ_m ≤ T_tot`, the surviving dyadic bands `{m ∈ bands : thr_m ≤ Γ_m}` satisfy
`D / C₁ - E_tot - T_tot ≤ ∑_{m ∈ bands, thr_m ≤ Γ_m} Γ_m`. -/
theorem dyadic_band_threshold_lower_bound
    (bands : Finset ℕ) (Γ err thr : ℕ → ℝ) {D C₁ E_tot T_tot : ℝ}
    (hC₁ : 0 < C₁)
    (hD : D ≤ C₁ * ∑ m ∈ bands, (Γ m + err m))
    (herr : (∑ m ∈ bands, err m) ≤ E_tot)
    (hthr : (∑ m ∈ bands.filter (fun m => Γ m < thr m), Γ m) ≤ T_tot) :
    D / C₁ - E_tot - T_tot ≤ ∑ m ∈ bands.filter (fun m => thr m ≤ Γ m), Γ m := by
  have hsplit :
      (∑ m ∈ bands, Γ m) =
        (∑ m ∈ bands.filter (fun m => thr m ≤ Γ m), Γ m) +
          (∑ m ∈ bands.filter (fun m => Γ m < thr m), Γ m) := by
    have hpart := Finset.sum_filter_add_sum_filter_not bands (fun m => thr m ≤ Γ m) Γ
    have hnot : bands.filter (fun m => ¬ thr m ≤ Γ m) = bands.filter (fun m => Γ m < thr m) := by
      ext m
      simp [not_le]
    rw [hnot] at hpart
    exact hpart.symm
  have hsum_add : (∑ m ∈ bands, (Γ m + err m)) = (∑ m ∈ bands, Γ m) + (∑ m ∈ bands, err m) :=
    Finset.sum_add_distrib
  have hdiv : D / C₁ ≤ ∑ m ∈ bands, (Γ m + err m) := by
    rw [div_le_iff₀ hC₁]
    linarith
  linarith

/-- Strict positivity and nonemptiness of surviving dyadic bands when `C₁ * (E_tot + T_tot) < D`. -/
theorem dyadic_band_threshold_pos_of_small_errors
    (bands : Finset ℕ) (Γ err thr : ℕ → ℝ) {D C₁ E_tot T_tot : ℝ}
    (hC₁ : 0 < C₁)
    (hD : D ≤ C₁ * ∑ m ∈ bands, (Γ m + err m))
    (herr : (∑ m ∈ bands, err m) ≤ E_tot)
    (hthr : (∑ m ∈ bands.filter (fun m => Γ m < thr m), Γ m) ≤ T_tot)
    (hgap : C₁ * (E_tot + T_tot) < D) :
    0 < D / C₁ - E_tot - T_tot ∧
      0 < (∑ m ∈ bands.filter (fun m => thr m ≤ Γ m), Γ m) ∧
      (bands.filter (fun m => thr m ≤ Γ m)).Nonempty := by
  have hlb := dyadic_band_threshold_lower_bound bands Γ err thr hC₁ hD herr hthr
  have hpos_margin : 0 < D / C₁ - E_tot - T_tot := by
    have hdiv : E_tot + T_tot < D / C₁ := (lt_div_iff₀ hC₁).mpr (by linarith)
    linarith
  have hpos_sum : 0 < ∑ m ∈ bands.filter (fun m => thr m ≤ Γ m), Γ m :=
    lt_of_lt_of_le hpos_margin hlb
  refine ⟨hpos_margin, hpos_sum, ?_⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hpos_sum
  linarith

/-- **W1982 §3 Eq. (5) → Eq. (2) (Full Harmonic-Coefficient Form with `U = U(1, 2) > 0`)**:
If `D ≤ C₁ * ∑_{m ∈ bands} qNorm_m` and `qNorm_m ≤ U * Γ_m + err_m` (`U > 0`, `0 ≤ thr_m`) with
`∑ err_m ≤ E_tot` and `∑ thr_m ≤ T_tot`, then
`(D / C₁ - E_tot) / U - T_tot ≤ ∑_{m ∈ bands, thr_m ≤ Γ_m} Γ_m`. -/
theorem dyadic_band_threshold_from_harmonic_eq5
    (bands : Finset ℕ) (qNorm Γ err thr : ℕ → ℝ) {D C₁ U E_tot T_tot : ℝ}
    (hC₁ : 0 < C₁) (hU : 0 < U)
    (hthr_nn : ∀ m ∈ bands, 0 ≤ thr m)
    (hD : D ≤ C₁ * ∑ m ∈ bands, qNorm m)
    (heq5 : ∀ m ∈ bands, qNorm m ≤ U * Γ m + err m)
    (herr : (∑ m ∈ bands, err m) ≤ E_tot)
    (hthr_sum : (∑ m ∈ bands, thr m) ≤ T_tot) :
    (D / C₁ - E_tot) / U - T_tot ≤ ∑ m ∈ bands.filter (fun m => thr m ≤ Γ m), Γ m := by
  have hq_le : (∑ m ∈ bands, qNorm m) ≤ U * (∑ m ∈ bands, Γ m) + (∑ m ∈ bands, err m) := by
    calc
      (∑ m ∈ bands, qNorm m) ≤ ∑ m ∈ bands, (U * Γ m + err m) := Finset.sum_le_sum heq5
      _ = (∑ m ∈ bands, U * Γ m) + (∑ m ∈ bands, err m) := Finset.sum_add_distrib
      _ = U * (∑ m ∈ bands, Γ m) + (∑ m ∈ bands, err m) := by rw [← Finset.mul_sum]
  have hdivC : D / C₁ ≤ U * (∑ m ∈ bands, Γ m) + E_tot := by
    have h1 : D / C₁ ≤ ∑ m ∈ bands, qNorm m := (div_le_iff₀ hC₁).mpr (by linarith)
    linarith
  have hdivU : (D / C₁ - E_tot) / U ≤ ∑ m ∈ bands, Γ m := by
    rw [div_le_iff₀ hU]
    linarith
  have hlow_bands :
      (∑ m ∈ bands.filter (fun m => Γ m < thr m), Γ m) ≤ T_tot := by
    have h1 : (∑ m ∈ bands.filter (fun m => Γ m < thr m), Γ m) ≤
        ∑ m ∈ bands.filter (fun m => Γ m < thr m), thr m :=
      Finset.sum_le_sum fun m hm => le_of_lt (Finset.mem_filter.mp hm).2
    have h2 : (∑ m ∈ bands.filter (fun m => Γ m < thr m), thr m) ≤ ∑ m ∈ bands, thr m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => hthr_nn m hm
    linarith
  have hsplit :
      (∑ m ∈ bands, Γ m) =
        (∑ m ∈ bands.filter (fun m => thr m ≤ Γ m), Γ m) +
          (∑ m ∈ bands.filter (fun m => Γ m < thr m), Γ m) := by
    have hpart := Finset.sum_filter_add_sum_filter_not bands (fun m => thr m ≤ Γ m) Γ
    have hnot : bands.filter (fun m => ¬ thr m ≤ Γ m) = bands.filter (fun m => Γ m < thr m) := by
      ext m
      simp [not_le]
    rw [hnot] at hpart
    exact hpart.symm
  linarith

/-! ## §5. Infinite Sequence of Pairwise-Disjoint Coprime-to-3 Terminal Root Branches
`v_r = (2 ^ (r + 1) - 1) / 3` (`r = 6 * k + 3`) -/

/-- Terminal cut depth sequence `r_k = 6 * k + 3` (`3, 9, 15, 21, 27, ...`). -/
def cutDepth (k : ℕ) : ℕ := 6 * k + 3

/-- Terminal branch root formula `v(r) = (2 ^ (r + 1) - 1) / 3`. -/
def terminalRoot (r : ℕ) : ℕ := (2 ^ (r + 1) - 1) / 3

/-- The `k`-th omitted terminal branch root `v_{6k+3} = (2 ^ (6 * k + 4) - 1) / 3`. -/
def branchRoot (k : ℕ) : ℕ := terminalRoot (cutDepth k)

/-- Retained terminal cut `E_{6k+3} = C_{6k+3} \ {v_{6k+3}}` (`W1982` §5 line 132). -/
def retainedCut (k : ℕ) : Finset ℕ :=
  terminalCut (cutDepth k) \ {branchRoot k}

/-- Orbit visit event `A_{6k+3} = {n : ℕ | ∃ j, T₁^[j] n = v_{6k+3}}` (`W1982` §5 line 138). -/
def rootVisitSet (k : ℕ) : Set ℕ :=
  {n : ℕ | ∃ j : ℕ, T₁^[j] n = branchRoot k}

/-- For all `k : ℕ` (`r = 6 * k + 3`), `2 ^ (r + 1) % 9 = 7`. -/
theorem two_pow_cutDepth_succ_mod_nine (k : ℕ) :
    2 ^ (cutDepth k + 1) % 9 = 7 := by
  unfold cutDepth
  induction k with
  | zero => decide
  | succ k' ih =>
      have hexp : 6 * (k' + 1) + 3 + 1 = (6 * k' + 3 + 1) + 6 := by omega
      rw [hexp, pow_add, Nat.mul_mod, ih]
      decide

/-- `Nat.ModEq` form: `2 ^ (r + 1) ≡ 7 [MOD 9]` for `r = 6 * k + 3`. -/
theorem two_pow_cutDepth_succ_modEq_nine (k : ℕ) :
    2 ^ (cutDepth k + 1) ≡ 7 [MOD 9] := by
  change 2 ^ (cutDepth k + 1) % 9 = 7 % 9
  rw [two_pow_cutDepth_succ_mod_nine]

/-- `3 ∣ (2 ^ (r + 1) - 1)` for all `r = 6 * k + 3`. -/
theorem three_dvd_two_pow_cutDepth_succ_sub_one (k : ℕ) :
    3 ∣ (2 ^ (cutDepth k + 1) - 1) := by
  have h9 := two_pow_cutDepth_succ_mod_nine k
  have hge : 16 ≤ 2 ^ (cutDepth k + 1) := by
    unfold cutDepth
    have : 2 ^ 4 ≤ 2 ^ (6 * k + 3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Exact identity `3 * v_{6k+3} + 1 = 2 ^ (6 * k + 4)`. -/
theorem three_mul_branchRoot_add_one (k : ℕ) :
    3 * branchRoot k + 1 = 2 ^ (cutDepth k + 1) := by
  unfold branchRoot terminalRoot
  have hdvd := three_dvd_two_pow_cutDepth_succ_sub_one k
  have hpos : 1 ≤ 2 ^ (cutDepth k + 1) := Nat.one_le_pow _ _ (by omega)
  have hmul : 3 * ((2 ^ (cutDepth k + 1) - 1) / 3) = 2 ^ (cutDepth k + 1) - 1 :=
    Nat.mul_div_cancel' hdvd
  omega

theorem five_le_branchRoot (k : ℕ) : 5 ≤ branchRoot k := by
  have h16 : 16 ≤ 2 ^ (cutDepth k + 1) := by
    unfold cutDepth
    have : 2 ^ 4 ≤ 2 ^ (6 * k + 3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have heq := three_mul_branchRoot_add_one k
  omega

theorem two_lt_branchRoot (k : ℕ) : 2 < branchRoot k := by
  have h := five_le_branchRoot k
  omega

theorem branchRoot_strictMono : StrictMono branchRoot := by
  intro k₁ k₂ hlt
  have hpow : 2 ^ (cutDepth k₁ + 1) < 2 ^ (cutDepth k₂ + 1) := by
    unfold cutDepth
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have h1 := three_mul_branchRoot_add_one k₁
  have h2 := three_mul_branchRoot_add_one k₂
  omega

theorem branchRoot_injective : Function.Injective branchRoot :=
  branchRoot_strictMono.injective

/-- Every root `v_{6k+3}` is odd (`v_r % 2 = 1`). -/
theorem branchRoot_mod_two (k : ℕ) : branchRoot k % 2 = 1 := by
  have heq := three_mul_branchRoot_add_one k
  have heven : 2 ^ (cutDepth k + 1) % 2 = 0 := by
    rw [pow_succ]
    omega
  omega

/-- Every root `v_{6k+3}` satisfies `v_r % 3 = 2`. -/
theorem branchRoot_mod_three (k : ℕ) : branchRoot k % 3 = 2 := by
  have heq := three_mul_branchRoot_add_one k
  have h9 := two_pow_cutDepth_succ_mod_nine k
  omega

/-- Every root `v_{6k+3}` is coprime to `3` (`¬ (3 ∣ v_r)`). -/
theorem not_three_dvd_branchRoot (k : ℕ) : ¬ (3 ∣ branchRoot k) := by
  intro hdvd
  have h0 : branchRoot k % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h2 := branchRoot_mod_three k
  omega

/-- One shortcut step from `v_{6k+3}` lands on `2 ^ (6 * k + 3)` (`T₁ v_r = 2 ^ r`). -/
theorem T₁_branchRoot (k : ℕ) : T₁ (branchRoot k) = 2 ^ cutDepth k := by
  unfold T₁
  have hodd : branchRoot k % 2 ≠ 0 := by
    rw [branchRoot_mod_two]
    omega
  rw [if_neg hodd, three_mul_branchRoot_add_one, pow_succ]
  omega

/-- Pure power-of-2 descent under `T₁`: for `s ≤ m`, `T₁^[s] (2 ^ m) = 2 ^ (m - s)` whenever
`s < m` (so all intermediate powers remain `≥ 2`). -/
theorem iterate_T₁_two_pow : ∀ {m s : ℕ}, s < m → T₁^[s] (2 ^ m) = 2 ^ (m - s)
  | m, 0, _ => by simp
  | m, s + 1, hs => by
      have hm2 : 2 ≤ m := by omega
      have hstep : T₁ (2 ^ m) = 2 ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, pow_succ, mul_comm]
        exact T₁_even (2 ^ (m - 1))
      rw [Function.iterate_succ_apply, hstep, iterate_T₁_two_pow (by omega : s < m - 1)]
      congr 1
      omega

/-- Exact hitting time of `2 ^ (r + 1)` into `{1, 2}`: `τ(2 ^ (r + 1)) = r` for all `r ≥ 0`. -/
theorem tau12_two_pow_succ (r : ℕ) : tau12 (2 ^ (r + 1)) = (r : ℕ∞) := by
  unfold tau12
  rw [tauSet_eq_coe_iff]
  refine ⟨?_, ?_⟩
  · have hr_eq := iterate_T₁_two_pow (by omega : r < r + 1)
    rw [hr_eq]
    have hsub : r + 1 - r = 1 := by omega
    rw [hsub]
    simp [terminalSet]
  · intro j hj
    have hj_eq := iterate_T₁_two_pow (by omega : j < r + 1)
    rw [hj_eq, mem_terminalSet_iff]
    have hge4 : 4 ≤ 2 ^ (r + 1 - j) := by
      have : 2 ^ 2 ≤ 2 ^ (r + 1 - j) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega

/-- For every `r ≥ 1`, `2 ^ (r + 1) ∈ terminalCut r`. -/
theorem two_pow_succ_mem_terminalCut {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (r + 1) ∈ terminalCut r := by
  rw [mem_terminalCut_iff hr]
  refine ⟨?_, tau12_two_pow_succ r⟩
  have : 2 ^ 2 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- For all `k : ℕ`, `2 ^ (r + 1) ∈ terminalCut r` (`r = 6 * k + 3`). -/
theorem two_pow_cutDepth_succ_mem_terminalCut (k : ℕ) :
    2 ^ (cutDepth k + 1) ∈ terminalCut (cutDepth k) :=
  two_pow_succ_mem_terminalCut (by unfold cutDepth; omega)

/-- Exact hitting time `τ(v_{6k+3}) = 6 * k + 3`. -/
theorem tau12_branchRoot (k : ℕ) :
    tau12 (branchRoot k) = (cutDepth k : ℕ∞) := by
  unfold tau12
  have hnot : branchRoot k ∉ terminalSet :=
    (two_lt_iff_not_mem_terminalSet (by have := five_le_branchRoot k; omega)).mp
      (two_lt_branchRoot k)
  rw [tauSet_of_not_mem hnot, T₁_branchRoot]
  have hr_eq : cutDepth k = (6 * k + 2) + 1 := by unfold cutDepth; omega
  rw [hr_eq]
  have hpow := tau12_two_pow_succ (6 * k + 2)
  unfold tau12 at hpow
  rw [hpow]
  norm_cast

/-- Every root `v_{6k+3}` belongs to `terminalCut (6 * k + 3)`. -/
theorem branchRoot_mem_terminalCut (k : ℕ) :
    branchRoot k ∈ terminalCut (cutDepth k) := by
  rw [mem_terminalCut_iff (by unfold cutDepth; omega)]
  exact ⟨two_lt_branchRoot k, tau12_branchRoot k⟩

/-- No power of `2` is divisible by `3`. -/
theorem not_three_dvd_two_pow (m : ℕ) : ¬ (3 ∣ 2 ^ m) := by
  have hmod : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
    induction m with
    | zero => left; rfl
    | succ m' ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with h1 | h2 <;> [right; left] <;> omega
  intro hdvd
  have h0 : 2 ^ m % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases hmod with h1 | h2 <;> omega

theorem not_three_dvd_two_pow_cutDepth_succ (k : ℕ) :
    ¬ (3 ∣ 2 ^ (cutDepth k + 1)) :=
  not_three_dvd_two_pow (cutDepth k + 1)

theorem branchRoot_ne_two_pow_cutDepth_succ (k : ℕ) :
    branchRoot k ≠ 2 ^ (cutDepth k + 1) := by
  have heq := three_mul_branchRoot_add_one k
  have hge := five_le_branchRoot k
  omega

/-- `2 ^ (6 * k + 4)` belongs to the retained cut `E_{6k+3} = C_{6k+3} \ {v_{6k+3}}`. -/
theorem two_pow_cutDepth_succ_mem_retainedCut (k : ℕ) :
    2 ^ (cutDepth k + 1) ∈ retainedCut k := by
  unfold retainedCut
  rw [mem_sdiff, mem_singleton]
  exact ⟨two_pow_cutDepth_succ_mem_terminalCut k,
    (branchRoot_ne_two_pow_cutDepth_succ k).symm⟩

/-- Both colors `{v_r}` and `E_r = C_r \ {v_r}` (`r = 6 * k + 3`) are subsets of `C_r` containing
a site prime to `3` (`W1982` §1 line 34 & §5 lines 135–136). -/
theorem both_terminal_colors_have_coprime_to_three_site (k : ℕ) :
    ({branchRoot k} : Finset ℕ) ⊆ terminalCut (cutDepth k) ∧
      retainedCut k ⊆ terminalCut (cutDepth k) ∧
      terminalCut (cutDepth k) \ retainedCut k = {branchRoot k} ∧
      (∃ u ∈ ({branchRoot k} : Finset ℕ), ¬ (3 ∣ u)) ∧
      (∃ u ∈ retainedCut k, ¬ (3 ∣ u)) := by
  have hmem := branchRoot_mem_terminalCut k
  refine ⟨Finset.singleton_subset_iff.mpr hmem, sdiff_subset, ?_,
    ⟨branchRoot k, mem_singleton_self _, not_three_dvd_branchRoot k⟩,
    ⟨2 ^ (cutDepth k + 1), two_pow_cutDepth_succ_mem_retainedCut k,
      not_three_dvd_two_pow_cutDepth_succ k⟩⟩
  ext x
  simp only [retainedCut, mem_sdiff, mem_singleton]
  constructor
  · rintro ⟨_, hnot⟩
    by_contra hne
    exact hnot ⟨‹x ∈ terminalCut (cutDepth k)›, hne⟩
  · rintro rfl
    exact ⟨hmem, fun h => h.2 rfl⟩

/-- No positive forward iterate of `v_{6k₁+3}` ever equals any `v_{6k₂+3}`: after `v_r`, the orbit
descends through even powers of `2` down to `{2, 1}`, whereas every `v_{r'}` is odd and `≥ 5`. -/
theorem iterate_T₁_branchRoot_eq_iff (k₁ k₂ d : ℕ) :
    T₁^[d] (branchRoot k₁) = branchRoot k₂ ↔ d = 0 ∧ k₁ = k₂ := by
  constructor
  · intro heq
    cases d with
    | zero =>
        exact ⟨rfl, branchRoot_injective (by simpa using heq)⟩
    | succ s =>
        rw [Function.iterate_succ_apply, T₁_branchRoot] at heq
        by_cases hs : s < cutDepth k₁
        · rw [iterate_T₁_two_pow hs] at heq
          have heven : 2 ^ (cutDepth k₁ - s) % 2 = 0 := by
            have hpos : 1 ≤ cutDepth k₁ - s := by omega
            have hsplit : cutDepth k₁ - s = (cutDepth k₁ - s - 1) + 1 := by omega
            rw [hsplit, pow_succ]
            omega
          have hodd := branchRoot_mod_two k₂
          rw [← heq] at hodd
          omega
        · have hge : cutDepth k₁ - 1 ≤ s := by unfold cutDepth at hs ⊢; omega
          have hsplit : T₁^[s] (2 ^ cutDepth k₁) =
              T₁^[s - (cutDepth k₁ - 1)] (T₁^[cutDepth k₁ - 1] (2 ^ cutDepth k₁)) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
          have hbase : T₁^[cutDepth k₁ - 1] (2 ^ cutDepth k₁) = 2 := by
            have hlt : cutDepth k₁ - 1 < cutDepth k₁ := by unfold cutDepth; omega
            rw [iterate_T₁_two_pow hlt]
            have hsub : cutDepth k₁ - (cutDepth k₁ - 1) = 1 := by unfold cutDepth; omega
            rw [hsub, pow_one]
          rw [hsplit, hbase] at heq
          have hle2 : T₁^[s - (cutDepth k₁ - 1)] 2 ≤ 2 :=
            iterate_T₁_le_two_of_mem_terminalSet (by simp [terminalSet]) _
          have hge5 := five_le_branchRoot k₂
          omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- If an integer `n` visits both `v_{6k₁+3}` and `v_{6k₂+3}`, then `k₁ = k₂`. -/
theorem eq_of_mem_rootVisitSet {k₁ k₂ n : ℕ}
    (h1 : n ∈ rootVisitSet k₁) (h2 : n ∈ rootVisitSet k₂) :
    k₁ = k₂ := by
  rcases h1 with ⟨j₁, hj₁⟩
  rcases h2 with ⟨j₂, hj₂⟩
  by_cases hle : j₁ ≤ j₂
  · have hiter : T₁^[j₂ - j₁] (branchRoot k₁) = branchRoot k₂ := by
      rw [← hj₁, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hj₂]
    exact ((iterate_T₁_branchRoot_eq_iff k₁ k₂ (j₂ - j₁)).mp hiter).2
  · have hle' : j₂ ≤ j₁ := by omega
    have hiter : T₁^[j₁ - j₂] (branchRoot k₂) = branchRoot k₁ := by
      rw [← hj₂, ← Function.iterate_add_apply, Nat.sub_add_cancel hle', hj₁]
    exact ((iterate_T₁_branchRoot_eq_iff k₂ k₁ (j₁ - j₂)).mp hiter).2.symm

/-- **W1982 §5 Line 141 (Pairwise Disjointness of Root Visit Events `A_{6k+3}`)**:
The sets `A_{6k+3} = rootVisitSet k` are pairwise disjoint across all `k₁ ≠ k₂ : ℕ`. -/
theorem rootVisitSet_pairwise_disjoint :
    Pairwise fun k₁ k₂ => Disjoint (rootVisitSet k₁) (rootVisitSet k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro n h1 h2
  exact hne (eq_of_mem_rootVisitSet h1 h2)

/-- Finite-sample sum bound on `[1, N]`: across any finite family `S : Finset ℕ` of depths
`r_k = 6 * k + 3`, `∑_{k ∈ S} card(A_{6k+3} ∩ [1, N]) ≤ N`. -/
theorem sum_card_rootVisitSet_Icc_le (S : Finset ℕ) (N : ℕ) :
    open Classical in
    (∑ k ∈ S, ((Finset.Icc 1 N).filter (fun n => n ∈ rootVisitSet k)).card) ≤ N := by
  classical
  let F : ℕ → Finset ℕ := fun k => (Finset.Icc 1 N).filter (fun n => n ∈ rootVisitSet k)
  have hdisj : (S : Set ℕ).PairwiseDisjoint F := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn₁ hn₂
    exact hne (eq_of_mem_rootVisitSet (Finset.mem_filter.mp hn₁).2 (Finset.mem_filter.mp hn₂).2)
  have hbi : (∑ k ∈ S, (F k).card) = (S.biUnion F).card :=
    (Finset.card_biUnion hdisj).symm
  have hsub : S.biUnion F ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨k, _, hnk⟩
    exact (Finset.mem_filter.mp hnk).1
  calc
    (∑ k ∈ S, (F k).card) = (S.biUnion F).card := hbi
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

/-- Normalized empirical density sum bound `≤ 1` on `[1, N]` (`N > 0`). -/
theorem sum_density_rootVisitSet_Icc_le_one (S : Finset ℕ) {N : ℕ} (hN : 0 < N) :
    open Classical in
    (∑ k ∈ S,
      (((Finset.Icc 1 N).filter (fun n => n ∈ rootVisitSet k)).card : ℝ) / (N : ℝ)) ≤ 1 := by
  classical
  have hrew :
      (∑ k ∈ S,
          (((Finset.Icc 1 N).filter (fun n => n ∈ rootVisitSet k)).card : ℝ) / (N : ℝ)) =
        (∑ k ∈ S, (((Finset.Icc 1 N).filter (fun n => n ∈ rootVisitSet k)).card : ℝ)) / (N : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hrew, div_le_one (by exact_mod_cast hN)]
  exact_mod_cast sum_card_rootVisitSet_Icc_le S N

/-- **W1982 §5 Line 151 (Uniform-in-Deadline Discrepancy Containment)**:
For any `k : ℕ`, any **input-dependent** deadline function `t : ℕ → ℕ` with
`∀ n, cutDepth k ≤ t n`, and any `n > 2 ^ (cutDepth k + 1)`, if the true hit bit `1_{τ(n) ≤ t(n)}`
disagrees with the retained color bit `g^{C_r \ {v_r}}_{t(n) - r}(n)`, then `n ∈ A_r`
(`∃ j, T₁^[j] n = branchRoot k`). -/
theorem discrepancy_mem_rootVisitSet_uniform_deadline (k : ℕ)
    {t : ℕ → ℕ} (ht : ∀ n : ℕ, cutDepth k ≤ t n)
    {n : ℕ} (hn : 2 ^ (cutDepth k + 1) < n)
    (hdiff : hitInd12 (t n) n ≠ hitIndSet (retainedCut k) (t n - cutDepth k) n) :
    n ∈ rootVisitSet k := by
  have hr : 1 ≤ cutDepth k := by unfold cutDepth; omega
  have hsub : retainedCut k ⊆ terminalCut (cutDepth k) := sdiff_subset
  have hcomp : terminalCut (cutDepth k) \ retainedCut k = {branchRoot k} :=
    (both_terminal_colors_have_coprime_to_three_site k).2.2.1
  have heq1 := eq_one_indicator_decomp hr hsub hn (ht n)
  rw [hcomp] at heq1
  have hpos : hitIndSet {branchRoot k} (t n - cutDepth k) n ≠ 0 := by omega
  have hone : hitIndSet {branchRoot k} (t n - cutDepth k) n = 1 := by
    rcases hitIndSet_eq_zero_or_one {branchRoot k} (t n - cutDepth k) n with h0 | h1
    · exact absurd h0 hpos
    · exact h1
  have hle : tauSet {branchRoot k} n ≤ ((t n - cutDepth k : ℕ) : ℕ∞) :=
    (hitIndSet_eq_one_iff {branchRoot k} (t n - cutDepth k) n).mp hone
  rcases (tauSet_le_coe_iff {branchRoot k} n (t n - cutDepth k)).mp hle with ⟨j, _, hj⟩
  exact ⟨j, by simpa using hj⟩

/-- Discrepancy containment at `t = ∞` (`w = ∞`): for `n > 2 ^ (cutDepth k + 1)`,
`hitEver12 n ≠ hitEverSet (retainedCut k) n → n ∈ rootVisitSet k`. -/
theorem discrepancy_mem_rootVisitSet_top (k : ℕ)
    {n : ℕ} (hn : 2 ^ (cutDepth k + 1) < n)
    (hdiff : hitEver12 n ≠ hitEverSet (retainedCut k) n) :
    n ∈ rootVisitSet k := by
  have hr : 1 ≤ cutDepth k := by unfold cutDepth; omega
  have hsub : retainedCut k ⊆ terminalCut (cutDepth k) := sdiff_subset
  have hcomp : terminalCut (cutDepth k) \ retainedCut k = {branchRoot k} :=
    (both_terminal_colors_have_coprime_to_three_site k).2.2.1
  have heq1 := eq_one_indicator_decomp_top hr hsub hn
  rw [hcomp] at heq1
  have hpos : hitEverSet {branchRoot k} n ≠ 0 := by omega
  have hone : hitEverSet {branchRoot k} n = 1 := by
    rcases hitEverSet_eq_zero_or_one {branchRoot k} n with h0 | h1
    · exact absurd h0 hpos
    · exact h1
  have hlt : tauSet {branchRoot k} n < ⊤ := (hitEverSet_eq_one_iff {branchRoot k} n).mp hone
  rcases (tauSet_lt_top_iff {branchRoot k} n).mp hlt with ⟨j, hj⟩
  exact ⟨j, by simpa using hj⟩

/-- Finite-sample discrepancy count bound on `[1, N]` uniformly over ANY input-dependent deadline
`t : ℕ → ℕ` (`∀ n, cutDepth k ≤ t n`): all exceptions above `2 ^ (cutDepth k + 1)` lie in `A_r`. -/
theorem card_discrepancy_Icc_le_initial_add_rootVisitSet (k : ℕ)
    {t : ℕ → ℕ} (ht : ∀ n : ℕ, cutDepth k ≤ t n) (N : ℕ) :
    open Classical in
    ((Finset.Icc 1 N).filter
      (fun n => hitInd12 (t n) n ≠ hitIndSet (retainedCut k) (t n - cutDepth k) n)).card ≤
      2 ^ (cutDepth k + 1) +
        ((Finset.Icc 1 N).filter (fun n => n ∈ rootVisitSet k)).card := by
  classical
  let M := 2 ^ (cutDepth k + 1)
  let Dset := (Finset.Icc 1 N).filter
    (fun n => hitInd12 (t n) n ≠ hitIndSet (retainedCut k) (t n - cutDepth k) n)
  let Aset := (Finset.Icc 1 N).filter (fun n => n ∈ rootVisitSet k)
  have hsub : Dset ⊆ Finset.Icc 1 M ∪ Aset := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hdiff⟩
    by_cases hle : n ≤ M
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hle⟩)
    · have hgt : M < n := not_le.mp hle
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hnIcc, discrepancy_mem_rootVisitSet_uniform_deadline k ht hgt hdiff⟩)
  calc
    Dset.card ≤ (Finset.Icc 1 M ∪ Aset).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 M).card + Aset.card := Finset.card_union_le _ _
    _ = M + Aset.card := by simp

/-! ## §6. Unnormalized Slope Stability (`W1982` Eq. (6)), Quartet Product Telescoping, and
Disjoint Two-Color Algebra -/

/-- Pointwise variation reverse-triangle inequality for `F⁰ = F⁺ + F⁻`. -/
theorem pointwise_variation_diff_le_omitted {F0 Fpos Fneg : ℝ → ℝ}
    (hsum : ∀ y : ℝ, F0 y = Fpos y + Fneg y) (y z : ℝ) :
    |(|F0 (y + z) - F0 y| - |Fpos (y + z) - Fpos y|)| ≤ |Fneg (y + z) - Fneg y| := by
  have hinc : F0 (y + z) - F0 y = (Fpos (y + z) - Fpos y) + (Fneg (y + z) - Fneg y) := by
    rw [hsum (y + z), hsum y]
    ring
  rw [hinc, abs_le]
  have hA := abs_sub_abs_le_abs_sub
    ((Fpos (y + z) - Fpos y) + (Fneg (y + z) - Fneg y)) (Fpos (y + z) - Fpos y)
  have hB := abs_sub_abs_le_abs_sub
    (Fpos (y + z) - Fpos y) ((Fpos (y + z) - Fpos y) + (Fneg (y + z) - Fneg y))
  have hsA : ((Fpos (y + z) - Fpos y) + (Fneg (y + z) - Fneg y)) - (Fpos (y + z) - Fpos y) =
      Fneg (y + z) - Fneg y := by ring
  have hsB : (Fpos (y + z) - Fpos y) - ((Fpos (y + z) - Fpos y) + (Fneg (y + z) - Fneg y)) =
      -(Fneg (y + z) - Fneg y) := by ring
  rw [hsA] at hA
  rw [hsB, abs_neg] at hB
  constructor <;> linarith

/-- **W1982 §6 Line 158 (Unnormalized Slope Stability Triangle Inequality `|Γ_m⁰ - Γ_m⁺| ≤ Γ_m⁻`)**:
Whenever `|W0 - Wpos| ≤ Wneg`, `B > 0`, and `m > 0`, the unnormalized slopes
`Γ = W / (B * √m)` satisfy `|Γ⁰ - Γ⁺| ≤ Γ⁻`. -/
theorem unnormalized_slope_diff_le {W0 Wpos Wneg B m : ℝ}
    (hB : 0 < B) (hm : 0 < m) (hW : |W0 - Wpos| ≤ Wneg) :
    |W0 / (B * Real.sqrt m) - Wpos / (B * Real.sqrt m)| ≤ Wneg / (B * Real.sqrt m) := by
  have hden : 0 < B * Real.sqrt m := mul_pos hB (Real.sqrt_pos.mpr hm)
  rw [← sub_div, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hW (le_of_lt hden)

/-- **W1982 §6 Choice-of-`k` Omitted-Slope Bound (General `k > 0`)**:
If `W⁻ ≤ 2 * mass` and `√m * Γ⁻ * k - C * (√m + k ^ 2) ≤ W⁻` (`m > 0`, `k > 0`), then
`Γ⁻ ≤ 2 * mass / (k * √m) + C / k + C * k / √m`. -/
theorem omitted_slope_upper_bound_of_step {m k C mass Wneg Γneg : ℝ}
    (hm : 0 < m) (hk : 0 < k)
    (hW_upper : Wneg ≤ 2 * mass)
    (hW_lower : Real.sqrt m * Γneg * k - C * (Real.sqrt m + k ^ 2) ≤ Wneg) :
    Γneg ≤ 2 * mass / (k * Real.sqrt m) + C / k + C * k / Real.sqrt m := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hksm : 0 < k * Real.sqrt m := mul_pos hk hsm
  have hmul : Γneg * (k * Real.sqrt m) ≤ 2 * mass + C * (Real.sqrt m + k ^ 2) := by
    linarith
  have hdiv : Γneg ≤ (2 * mass + C * (Real.sqrt m + k ^ 2)) / (k * Real.sqrt m) :=
    (le_div_iff₀ hksm).mpr hmul
  have hsm_ne : Real.sqrt m ≠ 0 := ne_of_gt hsm
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hsplit :
      (2 * mass + C * (Real.sqrt m + k ^ 2)) / (k * Real.sqrt m) =
        2 * mass / (k * Real.sqrt m) + C / k + C * k / Real.sqrt m := by
    field_simp [hsm_ne, hk_ne]
    ring
  linarith

/-- **W1982 §6 Eq. (6) (Explicit `k = ⌈√(π_r * m)⌉₊` Choice for All `m > 0, π_r > 0`)**:
With `k = (⌈√(π_r * m)⌉₊ : ℝ)` and `mass ≤ π_r * m` (`C ≥ 0`),
`Γ⁻ ≤ (2 + C) * √π_r + C / √(π_r * m) + C / √m`. -/
theorem omitted_slope_ceil_sqrt_bound {m π_r C mass Wneg Γneg : ℝ}
    (hm : 0 < m) (hπ : 0 < π_r) (hC : 0 ≤ C)
    (hmass : mass ≤ π_r * m)
    (hW_upper : Wneg ≤ 2 * mass)
    (hW_lower :
      Real.sqrt m * Γneg * (Nat.ceil (Real.sqrt (π_r * m)) : ℝ) -
          C * (Real.sqrt m + (Nat.ceil (Real.sqrt (π_r * m)) : ℝ) ^ 2) ≤ Wneg) :
    Γneg ≤ (2 + C) * Real.sqrt π_r + C / Real.sqrt (π_r * m) + C / Real.sqrt m := by
  let s := Real.sqrt (π_r * m)
  let k : ℝ := (Nat.ceil s : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hπ hm)
  have hsk : s ≤ k := Nat.le_ceil s
  have hk_pos : 0 < k := lt_of_lt_of_le hs_pos hsk
  have hk_lt : k < s + 1 := Nat.ceil_lt_add_one (le_of_lt hs_pos)
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs_mul : s = Real.sqrt π_r * Real.sqrt m := Real.sqrt_mul (le_of_lt hπ) m
  have hstep := omitted_slope_upper_bound_of_step hm hk_pos hW_upper hW_lower
  have hterm1 : 2 * mass / (k * Real.sqrt m) ≤ 2 * Real.sqrt π_r := by
    have h1 : 2 * mass / (k * Real.sqrt m) ≤ 2 * (π_r * m) / (s * Real.sqrt m) := by
      have hnum : 2 * mass ≤ 2 * (π_r * m) := by linarith
      have h2m_nonneg : 0 ≤ 2 * (π_r * m) := by positivity
      have hden_le : s * Real.sqrt m ≤ k * Real.sqrt m :=
        mul_le_mul_of_nonneg_right hsk (le_of_lt hsm_pos)
      calc
        2 * mass / (k * Real.sqrt m) ≤ 2 * (π_r * m) / (k * Real.sqrt m) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hk_pos hsm_pos))
        _ ≤ 2 * (π_r * m) / (s * Real.sqrt m) :=
          div_le_div_of_nonneg_left h2m_nonneg (mul_pos hs_pos hsm_pos) hden_le
    have h2 : 2 * (π_r * m) / (s * Real.sqrt m) = 2 * Real.sqrt π_r := by
      rw [hs_mul]
      have hπ_sq : Real.sqrt π_r * Real.sqrt π_r = π_r := Real.mul_self_sqrt (le_of_lt hπ)
      have hm_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (le_of_lt hm)
      have hden_eq : Real.sqrt π_r * Real.sqrt m * Real.sqrt m = Real.sqrt π_r * m := by
        calc
          Real.sqrt π_r * Real.sqrt m * Real.sqrt m =
              Real.sqrt π_r * (Real.sqrt m * Real.sqrt m) := by ring
          _ = Real.sqrt π_r * m := by rw [hm_sq]
      rw [hden_eq]
      have hsπ_ne : Real.sqrt π_r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hπ)
      have hm_ne : m ≠ 0 := ne_of_gt hm
      rw [div_eq_iff (mul_ne_zero hsπ_ne hm_ne)]
      calc
        2 * (π_r * m) = 2 * ((Real.sqrt π_r * Real.sqrt π_r) * m) := by rw [hπ_sq]
        _ = 2 * Real.sqrt π_r * (Real.sqrt π_r * m) := by ring
    linarith
  have hterm2 : C / k ≤ C / s :=
    div_le_div_of_nonneg_left hC hs_pos hsk
  have hterm3 : C * k / Real.sqrt m ≤ C * Real.sqrt π_r + C / Real.sqrt m := by
    have hk_le : C * k ≤ C * (s + 1) := mul_le_mul_of_nonneg_left (le_of_lt hk_lt) hC
    have hdiv : C * k / Real.sqrt m ≤ C * (s + 1) / Real.sqrt m :=
      div_le_div_of_nonneg_right hk_le (le_of_lt hsm_pos)
    have hrew : C * (s + 1) / Real.sqrt m = C * Real.sqrt π_r + C / Real.sqrt m := by
      rw [hs_mul]
      have hsm_ne : Real.sqrt m ≠ 0 := ne_of_gt hsm_pos
      field_simp [hsm_ne]
    linarith
  linarith

/-- **W1982 §6 Eq. (6) (Clean Absolute-Constant `O(√π_r)` Regime for `m ≥ π_r⁻²`)**:
When `0 < π_r ≤ 1` and `1 ≤ π_r ^ 2 * m` (explicit onset depending only on fixed `r`), the omitted
band slope satisfies `Γ⁻ ≤ (2 + 3 * C) * √π_r` with absolute implied constant `2 + 3 * C`. -/
theorem omitted_slope_eq6_sqrt_bound {m π_r C mass Wneg Γneg : ℝ}
    (hm : 0 < m) (hπ : 0 < π_r) (hπ1 : π_r ≤ 1) (hC : 0 ≤ C)
    (honset : 1 ≤ π_r ^ 2 * m)
    (hmass : mass ≤ π_r * m)
    (hW_upper : Wneg ≤ 2 * mass)
    (hW_lower :
      Real.sqrt m * Γneg * (Nat.ceil (Real.sqrt (π_r * m)) : ℝ) -
          C * (Real.sqrt m + (Nat.ceil (Real.sqrt (π_r * m)) : ℝ) ^ 2) ≤ Wneg) :
    Γneg ≤ (2 + 3 * C) * Real.sqrt π_r := by
  have hbase := omitted_slope_ceil_sqrt_bound hm hπ hC hmass hW_upper hW_lower
  have hs_pos : 0 < Real.sqrt (π_r * m) := Real.sqrt_pos.mpr (mul_pos hπ hm)
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h1 : 1 ≤ Real.sqrt π_r * Real.sqrt (π_r * m) := by
    rw [Real.sqrt_mul (le_of_lt hπ) m]
    have hπ_sq : Real.sqrt π_r * (Real.sqrt π_r * Real.sqrt m) = π_r * Real.sqrt m := by
      calc
        Real.sqrt π_r * (Real.sqrt π_r * Real.sqrt m) =
            (Real.sqrt π_r * Real.sqrt π_r) * Real.sqrt m := by ring
        _ = π_r * Real.sqrt m := by rw [Real.mul_self_sqrt (le_of_lt hπ)]
    rw [hπ_sq]
    have hsq : 1 ≤ (π_r * Real.sqrt m) ^ 2 := by
      have : (π_r * Real.sqrt m) ^ 2 = π_r ^ 2 * (Real.sqrt m * Real.sqrt m) := by ring
      rw [this, Real.mul_self_sqrt (le_of_lt hm)]
      exact honset
    nlinarith [mul_pos hπ hsm_pos]
  have hrem1 : C / Real.sqrt (π_r * m) ≤ C * Real.sqrt π_r := by
    rw [div_le_iff₀ hs_pos]
    nlinarith
  have hrem2 : C / Real.sqrt m ≤ C * Real.sqrt π_r := by
    rw [div_le_iff₀ hsm_pos]
    have hle_s : Real.sqrt (π_r * m) ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h2 : 1 ≤ Real.sqrt π_r * Real.sqrt m :=
      le_trans h1 (mul_le_mul_of_nonneg_left hle_s (Real.sqrt_nonneg π_r))
    nlinarith
  linarith

/-- Direct unnormalized-slope stability corollary combining `|Γ⁰ - Γ⁺| ≤ Γ⁻` and **Eq. (6)**:
`|Γ⁰ - Γ⁺| ≤ (2 + 3 * C) * √π_r` for `1 ≤ π_r ^ 2 * m`. -/
theorem unnormalized_slope_stability_eq6 {W0 Wpos Wneg B m π_r C mass : ℝ}
    (hB : 0 < B) (hm : 0 < m) (hπ : 0 < π_r) (hπ1 : π_r ≤ 1) (hC : 0 ≤ C)
    (honset : 1 ≤ π_r ^ 2 * m)
    (hW_tri : |W0 - Wpos| ≤ Wneg)
    (hmass : mass ≤ π_r * m)
    (hW_upper : Wneg ≤ 2 * mass)
    (hW_lower :
      Real.sqrt m * (Wneg / (B * Real.sqrt m)) * (Nat.ceil (Real.sqrt (π_r * m)) : ℝ) -
          C * (Real.sqrt m + (Nat.ceil (Real.sqrt (π_r * m)) : ℝ) ^ 2) ≤ Wneg) :
    |W0 / (B * Real.sqrt m) - Wpos / (B * Real.sqrt m)| ≤ (2 + 3 * C) * Real.sqrt π_r :=
  le_trans (unnormalized_slope_diff_le hB hm hW_tri)
    (omitted_slope_eq6_sqrt_bound hm hπ hπ1 hC honset hmass hW_upper hW_lower)

/-! ### §6b. Four-Factor Quartet Product Telescoping -/

/-- Exact 4-factor telescoping ring identity for quartet numerators (`W1982` §6 line 181). -/
theorem quartet_product_telescope_identity (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ) :
    a₀ * b₀ * c₀ * d₀ - a₁ * b₁ * c₁ * d₁ =
      (a₀ - a₁) * b₀ * c₀ * d₀ +
        a₁ * (b₀ - b₁) * c₀ * d₀ +
        a₁ * b₁ * (c₀ - c₁) * d₀ +
        a₁ * b₁ * c₁ * (d₀ - d₁) := by
  ring

/-- **W1982 §6 Line 181 (4-Factor Quartet Product Telescoping Bound on `[-1, 1]`)**:
Whenever all factors lie in `[-1, 1]`,
`|a₀ b₀ c₀ d₀ - a₁ b₁ c₁ d₁| ≤ |a₀ - a₁| + |b₀ - b₁| + |c₀ - c₁| + |d₀ - d₁|`. -/
theorem quartet_product_diff_le {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ}
    (_ha₀ : |a₀| ≤ 1) (hb₀ : |b₀| ≤ 1) (hc₀ : |c₀| ≤ 1) (hd₀ : |d₀| ≤ 1)
    (ha₁ : |a₁| ≤ 1) (hb₁ : |b₁| ≤ 1) (hc₁ : |c₁| ≤ 1) (_hd₁ : |d₁| ≤ 1) :
    |a₀ * b₀ * c₀ * d₀ - a₁ * b₁ * c₁ * d₁| ≤
      |a₀ - a₁| + |b₀ - b₁| + |c₀ - c₁| + |d₀ - d₁| := by
  rw [quartet_product_telescope_identity]
  have htri :
      |(a₀ - a₁) * b₀ * c₀ * d₀ + a₁ * (b₀ - b₁) * c₀ * d₀ +
          a₁ * b₁ * (c₀ - c₁) * d₀ + a₁ * b₁ * c₁ * (d₀ - d₁)| ≤
        |(a₀ - a₁) * b₀ * c₀ * d₀| + |a₁ * (b₀ - b₁) * c₀ * d₀| +
          |a₁ * b₁ * (c₀ - c₁) * d₀| + |a₁ * b₁ * c₁ * (d₀ - d₁)| := by
    have h1 := abs_add_le
      ((a₀ - a₁) * b₀ * c₀ * d₀ + a₁ * (b₀ - b₁) * c₀ * d₀ + a₁ * b₁ * (c₀ - c₁) * d₀)
      (a₁ * b₁ * c₁ * (d₀ - d₁))
    have h2 := abs_add_le
      ((a₀ - a₁) * b₀ * c₀ * d₀ + a₁ * (b₀ - b₁) * c₀ * d₀)
      (a₁ * b₁ * (c₀ - c₁) * d₀)
    have h3 := abs_add_le
      ((a₀ - a₁) * b₀ * c₀ * d₀)
      (a₁ * (b₀ - b₁) * c₀ * d₀)
    linarith
  have hmul3 : ∀ x u v w : ℝ, |u| ≤ 1 → |v| ≤ 1 → |w| ≤ 1 → |x * u * v * w| ≤ |x| := by
    intro x u v w hu hv hw
    rw [abs_mul, abs_mul, abs_mul]
    have huv : |u| * |v| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg v]
    have huvw : |u| * |v| * |w| ≤ 1 := by nlinarith [abs_nonneg w]
    have hrew : |x| * |u| * |v| * |w| = |x| * (|u| * |v| * |w|) := by ring
    rw [hrew]
    nlinarith [abs_nonneg x]
  have t1 : |(a₀ - a₁) * b₀ * c₀ * d₀| ≤ |a₀ - a₁| := hmul3 (a₀ - a₁) b₀ c₀ d₀ hb₀ hc₀ hd₀
  have t2 : |a₁ * (b₀ - b₁) * c₀ * d₀| ≤ |b₀ - b₁| := by
    have : a₁ * (b₀ - b₁) * c₀ * d₀ = (b₀ - b₁) * a₁ * c₀ * d₀ := by ring
    rw [this]; exact hmul3 (b₀ - b₁) a₁ c₀ d₀ ha₁ hc₀ hd₀
  have t3 : |a₁ * b₁ * (c₀ - c₁) * d₀| ≤ |c₀ - c₁| := by
    have : a₁ * b₁ * (c₀ - c₁) * d₀ = (c₀ - c₁) * a₁ * b₁ * d₀ := by ring
    rw [this]; exact hmul3 (c₀ - c₁) a₁ b₁ d₀ ha₁ hb₁ hd₀
  have t4 : |a₁ * b₁ * c₁ * (d₀ - d₁)| ≤ |d₀ - d₁| := by
    have : a₁ * b₁ * c₁ * (d₀ - d₁) = (d₀ - d₁) * a₁ * b₁ * c₁ := by ring
    rw [this]; exact hmul3 (d₀ - d₁) a₁ b₁ c₁ ha₁ hb₁ hc₁
  linarith

/-- Weighted kernel-sum quartet telescoping bound (`W1982` §6 line 181). -/
theorem quartet_weighted_sum_diff_le {ι : Type*} (S : Finset ι) (K : ι → ℝ)
    (A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ : ι → ℝ)
    (hA₀ : ∀ i ∈ S, |A₀ i| ≤ 1) (hB₀ : ∀ i ∈ S, |B₀ i| ≤ 1)
    (hC₀ : ∀ i ∈ S, |C₀ i| ≤ 1) (hD₀ : ∀ i ∈ S, |D₀ i| ≤ 1)
    (hA₁ : ∀ i ∈ S, |A₁ i| ≤ 1) (hB₁ : ∀ i ∈ S, |B₁ i| ≤ 1)
    (hC₁ : ∀ i ∈ S, |C₁ i| ≤ 1) (hD₁ : ∀ i ∈ S, |D₁ i| ≤ 1) :
    |(∑ i ∈ S, K i * (A₀ i * B₀ i * C₀ i * D₀ i)) -
        (∑ i ∈ S, K i * (A₁ i * B₁ i * C₁ i * D₁ i))| ≤
      ∑ i ∈ S, |K i| *
        (|A₀ i - A₁ i| + |B₀ i - B₁ i| + |C₀ i - C₁ i| + |D₀ i - D₁ i|) := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (quartet_product_diff_le (hA₀ i hi) (hB₀ i hi) (hC₀ i hi) (hD₀ i hi)
      (hA₁ i hi) (hB₁ i hi) (hC₁ i hi) (hD₁ i hi))
    (abs_nonneg (K i))

/-! ### §6c. Exact Two-Site Disjoint Color Identities (`W1982` Lines 185–190 & 256–262) -/

/-- Indicator of color `1` (retained hit branch) for a 3-state color tag `c ∈ Fin 3`
(`0` = miss, `1` = color `+`, `2` = color `-`). -/
def colorBit1 (c : Fin 3) : ℤ := if c = 1 then 1 else 0

/-- Indicator of color `2` (omitted hit branch) for a 3-state color tag `c ∈ Fin 3`. -/
def colorBit2 (c : Fin 3) : ℤ := if c = 2 then 1 else 0

/-- Indicator `1_{{cx, cy} = {1, 2}}` that one endpoint has color `1` and the other has color `2`. -/
def colorCross12 (cx cy : Fin 3) : ℤ :=
  if ({cx, cy} : Finset (Fin 3)) = {1, 2} then 1 else 0

theorem colorCross12_eq_ite_pair (cx cy : Fin 3) :
    colorCross12 cx cy = if (cx = 1 ∧ cy = 2) ∨ (cx = 2 ∧ cy = 1) then 1 else 0 := by
  fin_cases cx <;> fin_cases cy <;> decide

/-- Exact product, `L¹` increment cancellation, and `L²` expansion across all 9 two-site color
pairs `(cx, cy) ∈ (Fin 3)²` (`W1982` §6 lines 186–187 & Python lines 256–262). -/
theorem two_site_color_pair_identities (cx cy : Fin 3) :
    let dx := colorBit1 cx - colorBit1 cy
    let dy := colorBit2 cx - colorBit2 cy
    dx * dy = -colorCross12 cx cy ∧
      dx * dy ≤ 0 ∧
      |dx + dy| = |dx| + |dy| - 2 * colorCross12 cx cy ∧
      (dx + dy) ^ 2 = dx ^ 2 + dy ^ 2 + 2 * dx * dy := by
  fin_cases cx <;> fin_cases cy <;> decide

/-- General disjoint `{0, 1}`-valued real indicator two-site identities (`W1982` §6 lines 186–187):
for any `gPos, gNeg : α → ℝ` taking values in `{0, 1}` with `gPos * gNeg = 0` at `x, y`,
`Δg⁺ * Δg⁻ ≤ 0`, `|Δg⁺ + Δg⁻| = |Δg⁺| + |Δg⁻| - 2 * (g⁺(x) g⁻(y) + g⁻(x) g⁺(y))`, and
`(Δg⁺ + Δg⁻)^2 = (Δg⁺)^2 + (Δg⁻)^2 + 2 * Δg⁺ * Δg⁻`. -/
theorem disjoint_indicator_two_site_identities {α : Type*} (gPos gNeg : α → ℝ) (x y : α)
    (hpx : gPos x = 0 ∨ gPos x = 1) (hpy : gPos y = 0 ∨ gPos y = 1)
    (hnx : gNeg x = 0 ∨ gNeg x = 1) (hny : gNeg y = 0 ∨ gNeg y = 1)
    (hdisj_x : gPos x * gNeg x = 0) (hdisj_y : gPos y * gNeg y = 0) :
    let dPos := gPos x - gPos y
    let dNeg := gNeg x - gNeg y
    let cross := gPos x * gNeg y + gNeg x * gPos y
    dPos * dNeg = -cross ∧
      dPos * dNeg ≤ 0 ∧
      |dPos + dNeg| = |dPos| + |dNeg| - 2 * cross ∧
      (dPos + dNeg) ^ 2 = dPos ^ 2 + dNeg ^ 2 + 2 * dPos * dNeg := by
  rcases hpx with hpx | hpx <;>
    rcases hpy with hpy | hpy <;>
    rcases hnx with hnx | hnx <;>
    rcases hny with hny | hny
  all_goals
    dsimp only
    simp only [hpx, hpy, hnx, hny] at hdisj_x hdisj_y ⊢
    try norm_num at hdisj_x
    try norm_num at hdisj_y
    try norm_num

/-- **W1982 §6 Eq. (lines 186–187) Applied Directly to `T₁` Terminal Color Indicators**:
For `r ≥ 1`, `E ⊆ terminalCut r`, `x, y > 2 ^ (r + 1)`, and `t ≥ r`,
`|Δg⁰| = |Δg⁺| + |Δg⁻| - 2 * (g⁺(x) g⁻(y) + g⁻(x) g⁺(y))` with `Δg⁺ * Δg⁻ ≤ 0`. -/
theorem terminal_color_increment_abs_decomp {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r)
    {x y : ℕ} (hx : 2 ^ (r + 1) < x) (hy : 2 ^ (r + 1) < y)
    {t : ℕ} (ht : r ≤ t) :
    let g0 : ℕ → ℝ := fun n => (hitInd12 t n : ℝ)
    let gPos : ℕ → ℝ := fun n => (hitIndSet E (t - r) n : ℝ)
    let gNeg : ℕ → ℝ := fun n => (hitIndSet (terminalCut r \ E) (t - r) n : ℝ)
    (gPos x - gPos y) * (gNeg x - gNeg y) ≤ 0 ∧
      |g0 x - g0 y| =
        |gPos x - gPos y| + |gNeg x - gNeg y| -
          2 * (gPos x * gNeg y + gNeg x * gPos y) := by
  let gPos : ℕ → ℝ := fun n => (hitIndSet E (t - r) n : ℝ)
  let gNeg : ℕ → ℝ := fun n => (hitIndSet (terminalCut r \ E) (t - r) n : ℝ)
  have h01_pos : ∀ z : ℕ, gPos z = 0 ∨ gPos z = 1 := fun z => by
    dsimp only [gPos]
    rcases hitIndSet_eq_zero_or_one E (t - r) z with h0 | h1
    · left; exact_mod_cast h0
    · right; exact_mod_cast h1
  have h01_neg : ∀ z : ℕ, gNeg z = 0 ∨ gNeg z = 1 := fun z => by
    dsimp only [gNeg]
    rcases hitIndSet_eq_zero_or_one (terminalCut r \ E) (t - r) z with h0 | h1
    · left; exact_mod_cast h0
    · right; exact_mod_cast h1
  have hdx : gPos x * gNeg x = 0 := by
    dsimp only [gPos, gNeg]
    rw [← Nat.cast_mul]
    exact_mod_cast hitIndSet_mul_compl_eq_zero hr hE hx (t - r)
  have hdy : gPos y * gNeg y = 0 := by
    dsimp only [gPos, gNeg]
    rw [← Nat.cast_mul]
    exact_mod_cast hitIndSet_mul_compl_eq_zero hr hE hy (t - r)
  have hid := disjoint_indicator_two_site_identities gPos gNeg x y
    (h01_pos x) (h01_pos y) (h01_neg x) (h01_neg y) hdx hdy
  have hx_eq := eq_one_indicator_decomp_real hr hE hx ht
  have hy_eq := eq_one_indicator_decomp_real hr hE hy ht
  refine ⟨hid.2.1, ?_⟩
  have hdiff : (hitInd12 t x : ℝ) - (hitInd12 t y : ℝ) =
      (gPos x - gPos y) + (gNeg x - gNeg y) := by
    dsimp [gPos, gNeg]
    linarith
  rw [hdiff]
  exact hid.2.2.1

/-- **W1982 §6 Line 190 (Permanent-Label Increment Cancellation Under Convergence)**:
For any two high starts `x, y > 2 ^ (r + 1)` that both reach `{1, 2}` (`τ(x) < ⊤`, `τ(y) < ⊤`),
the permanent (`w = ∞`) increments of the two disjoint terminal colors cancel identically:
`(g^E_∞(x) - g^E_∞(y)) + (g^{C_r \ E}_∞(x) - g^{C_r \ E}_∞(y)) = 0`. -/
theorem permanent_color_increments_cancel {r : ℕ} (hr : 1 ≤ r)
    {E : Finset ℕ} (hE : E ⊆ terminalCut r)
    {x y : ℕ} (hx : 2 ^ (r + 1) < x) (hy : 2 ^ (r + 1) < y)
    (hconv_x : tau12 x < ⊤) (hconv_y : tau12 y < ⊤) :
    ((hitEverSet E x : ℤ) - (hitEverSet E y : ℤ)) +
      ((hitEverSet (terminalCut r \ E) x : ℤ) - (hitEverSet (terminalCut r \ E) y : ℤ)) = 0 := by
  have hx_one : hitEver12 x = 1 := (hitEverSet_eq_one_iff terminalSet x).mpr hconv_x
  have hy_one : hitEver12 y = 1 := (hitEverSet_eq_one_iff terminalSet y).mpr hconv_y
  have hx_dec := eq_one_indicator_decomp_top hr hE hx
  have hy_dec := eq_one_indicator_decomp_top hr hE hy
  omega

/-! ## §7. In-Kernel `decide +kernel` Replay Certificates (`W1982` Python `check()`) -/

/-- Exact kernel certificates for `C_1`, `C_2`, `C_3`, and `C_9` (`|C_9| = 12`). -/
theorem terminalCut_one_two_three_nine_cert :
    terminalCut 1 = ({4} : Finset ℕ) ∧
      terminalCut 2 = ({8} : Finset ℕ) ∧
      terminalCut 3 = ({5, 16} : Finset ℕ) ∧
      terminalCut 9 =
        ({11, 34, 35, 96, 104, 106, 113, 320, 336, 340, 341, 1024} : Finset ℕ) := by
  decide +kernel

/-- The five roots `v_r` for `r ∈ [3, 9, 15, 21, 27]` (`k = 0, 1, 2, 3, 4`) printed by `W1982`'s
Python check: `[5, 341, 21845, 1398101, 89478485]`. -/
def w1982FiveRoots : List ℕ := [5, 341, 21845, 1398101, 89478485]

theorem w1982FiveRoots_eq_map_branchRoot :
    [0, 1, 2, 3, 4].map branchRoot = w1982FiveRoots := by
  decide +kernel

/-- Symbolic membership certificate for all five depths `r ∈ {3, 9, 15, 21, 27}`: both `v_r` and
`2 ^ (r + 1)` lie in `terminalCut r` and are prime to `3`. -/
theorem w1982FiveRoots_mem_terminalCut :
    (5 ∈ terminalCut 3 ∧ 16 ∈ terminalCut 3) ∧
      (341 ∈ terminalCut 9 ∧ 1024 ∈ terminalCut 9) ∧
      (21845 ∈ terminalCut 15 ∧ 65536 ∈ terminalCut 15) ∧
      (1398101 ∈ terminalCut 21 ∧ 4194304 ∈ terminalCut 21) ∧
      (89478485 ∈ terminalCut 27 ∧ 268435456 ∈ terminalCut 27) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [branchRoot, terminalRoot, cutDepth] using branchRoot_mem_terminalCut 0
  · simpa [cutDepth] using two_pow_cutDepth_succ_mem_terminalCut 0
  · simpa [branchRoot, terminalRoot, cutDepth] using branchRoot_mem_terminalCut 1
  · simpa [cutDepth] using two_pow_cutDepth_succ_mem_terminalCut 1
  · simpa [branchRoot, terminalRoot, cutDepth] using branchRoot_mem_terminalCut 2
  · simpa [cutDepth] using two_pow_cutDepth_succ_mem_terminalCut 2
  · simpa [branchRoot, terminalRoot, cutDepth] using branchRoot_mem_terminalCut 3
  · simpa [cutDepth] using two_pow_cutDepth_succ_mem_terminalCut 3
  · simpa [branchRoot, terminalRoot, cutDepth] using branchRoot_mem_terminalCut 4
  · simpa [cutDepth] using two_pow_cutDepth_succ_mem_terminalCut 4

/-- Fuel-bounded exact trajectory `history(x)` matching `W1982`'s `history(x)`: returns
`some [x, T₁ x, ..., y]` with terminal `y ≤ 2`, or `none` if `fuel` is exhausted before `≤ 2`. -/
def exactHistory : ℕ → ℕ → Option (List ℕ)
  | 0, x => if x ≤ 2 then some [x] else none
  | fuel + 1, x =>
      if x ≤ 2 then some [x]
      else
        match exactHistory fuel (T₁ x) with
        | some rest => some (x :: rest)
        | none => none

/--Executable replay of `W1982` lines 228–235 for `r ∈ [3, 9, 15, 21, 27]`: checks `v_r % 3 ≠ 0`,
`T₁ v_r = 2 ^ r`, exact length `r + 1` to `2`, and `set(history(v)) ∩ set(roots) == {v}`. -/
def checkFiveDisjointRoots : Bool :=
  let pairs : List (ℕ × ℕ) := [(3, 5), (9, 341), (15, 21845), (21, 1398101), (27, 89478485)]
  pairs.all fun (r, v) =>
    (v == (2 ^ (r + 1) - 1) / 3) &&
      (v % 3 != 0) &&
      (T₁ v == 2 ^ r) &&
      match exactHistory 30 v with
      | some path =>
          (path.length == r + 1) &&
            ((path.filter fun u => w1982FiveRoots.contains u) == [v])
      | none => false

theorem checkFiveDisjointRoots_cert : checkFiveDisjointRoots = true := by
  decide +kernel

/-- First index in `path` belonging to `targets`, or `none` (`∞`). -/
def firstHitIdx (targets : List ℕ) : List ℕ → Option ℕ :=
  let rec go (idx : ℕ) : List ℕ → Option ℕ
    | [] => none
    | x :: xs => if targets.contains x then some idx else go (idx + 1) xs
  go 0

/-- Deduplicate a list of natural numbers preserving first occurrence (for `{r, tau-1, tau, tau+1, tau+20}`). -/
def dedupNats : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
      let rest := dedupNats xs
      if rest.contains x then rest else x :: rest

/-- Executable replay of `W1982` lines 237–252 over `x ∈ [2^(r+1)+1, 2^(r+1)+span]`:
verifies `min(a, b) + r == tau`, `max(a, b) == ∞`, counts `(nTests, hits, misses)`, and checks
`int(tau <= t) == int(a <= t - r) + int(b <= t - r)` across `{r, tau - 1, tau, tau + 1, tau + 20}`. -/
def replayClockShell (r v : ℕ) (other : List ℕ) (x : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ
  | 0, _fuel, nAcc, hitsAcc, missesAcc => (true, nAcc, hitsAcc, missesAcc)
  | count + 1, fuel, nAcc, hitsAcc, missesAcc =>
      match exactHistory fuel x with
      | none => (false, nAcc, hitsAcc, missesAcc)
      | some path =>
          let tau := path.length - 1
          let aOpt := firstHitIdx [v] path
          let bOpt := firstHitIdx other path
          let stepCheck : Bool × ℕ × ℕ :=
            match aOpt, bOpt with
            | some a, none => (a + r == tau, hitsAcc + 1, missesAcc)
            | none, some b => (b + r == tau, hitsAcc, missesAcc + 1)
            | _, _ => (false, hitsAcc, missesAcc)
          if !stepCheck.1 then (false, nAcc, hitsAcc, missesAcc)
          else
            let dates := dedupNats [r, tau - 1, tau, tau + 1, tau + 20]
            let allDatesOk := dates.all fun t =>
              let lhs : ℕ := if tau ≤ t then 1 else 0
              let rhsA : ℕ := match aOpt with
                | some a => if a ≤ t - r then 1 else 0
                | none => 0
              let rhsB : ℕ := match bOpt with
                | some b => if b ≤ t - r then 1 else 0
                | none => 0
              lhs == rhsA + rhsB
            if !allDatesOk then (false, nAcc, hitsAcc, missesAcc)
            else
              replayClockShell r v other (x + 1) count fuel
                (nAcc + dates.length) stepCheck.2.1 stepCheck.2.2

/-- Combined `r = 3` and `r = 9` sample replay on `span = 256` (`512` high trajectories,
`2,559` exact clock-shift assertions, `249` omitted-branch hits, `263` retained-branch hits). -/
def replayW1982ClockSample256 : Bool × ℕ × ℕ × ℕ :=
  let res3 := replayClockShell 3 5 [16] 17 256 120 0 0 0
  if !res3.1 then res3
  else
    let other9 : List ℕ := [11, 34, 35, 96, 104, 106, 113, 320, 336, 340, 1024]
    replayClockShell 9 341 other9 1025 256 120 res3.2.1 res3.2.2.1 res3.2.2.2

theorem replayW1982ClockSample256_cert :
    replayW1982ClockSample256 = (true, 2559, 249, 263) := by
  decide +kernel

/-- Executable replay of all nine two-site color pairs `(x, y) ∈ {0, 1, 2}²` (`W1982` lines 256–262). -/
def checkAllNineColorPairs : Bool :=
  let colors : List ℕ := [0, 1, 2]
  colors.all fun x =>
    colors.all fun y =>
      let dx : ℤ := (if x == 1 then 1 else 0) - (if y == 1 then 1 else 0)
      let dy : ℤ := (if x == 2 then 1 else 0) - (if y == 2 then 1 else 0)
      let cross : ℤ := if (x == 1 && y == 2) || (x == 2 && y == 1) then 1 else 0
      (dx * dy ≤ 0) &&
        (|dx + dy| == |dx| + |dy| - 2 * cross) &&
        ((dx + dy) ^ 2 == dx * dx + dy * dy + 2 * dx * dy)

theorem checkAllNineColorPairs_cert : checkAllNineColorPairs = true := by
  decide +kernel

end Collatz.TwoTerminalColors
