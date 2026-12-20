import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Collatz (3x+1) problem: target statements

These definitions and statements are the fixed targets of the pilot. Do not edit them: prove things about them in
other files. Every `Prop` here is a *statement*, not a claim that it holds; the open ones are marked.
-/

namespace Collatz

/-- The Collatz map: `n / 2` for even `n`, `3n + 1` for odd `n`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The shortcut ("Terras") map: `n / 2` for even `n`, `(3n + 1) / 2` for odd `n`. -/
def T₁ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The Syracuse map on odd numbers: `(3n + 1) / 2^ν`, removing every factor 2. -/
def syracuse (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

/-- `n` reaches 1 under the Collatz map. -/
def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, T^[k] n = 1

/-- **The Collatz conjecture (open).** Every positive integer reaches 1. -/
def Conjecture : Prop := ∀ n : ℕ, 0 < n → ReachesOne n

/-- **No nontrivial cycles (open).** Every periodic point of `T` on the positive integers lies on the cycle 1 → 4 → 2 → 1. -/
def NoNontrivialCycles : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → T^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4

/-- **No divergent orbits (open).** Every orbit of a positive integer is bounded. -/
def NoDivergentOrbits : Prop := ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- The smallest value the orbit of `n` ever takes. -/
noncomputable def orbitMin (n : ℕ) : ℕ := sInf (Set.range fun k : ℕ => T^[k] n)

/-- The stopping time: the first `k ≥ 1` with `T^[k] n < n`, or `⊤` if there is none. -/
noncomputable def stoppingTime (n : ℕ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, 0 < k ∧ T^[k] n < n then (Nat.find h : ℕ∞) else ⊤

/-- Natural density one: the proportion of `n < N` satisfying `P` tends to 1. -/
def NaturalDensityOne (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter P).card : ℝ) / N) Filter.atTop (nhds 1)

/-- Logarithmic density one: `(1 / log N) · Σ_{n < N, P n} 1/n → 1`. -/
def LogDensityOne (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ P n), (1 : ℝ) / n) / Real.log N)
    Filter.atTop (nhds 1)

/-- **Terras (1976), Everett (1977) (known).** Almost every `n`, in natural density, has a finite stopping time. -/
def TerrasEverett : Prop :=
  open Classical in NaturalDensityOne fun n => stoppingTime n < ⊤

/-- **Tao (2019/2022) (known).** For any `f` tending to infinity, almost every `n`, in logarithmic density, has an
orbit that drops below `f n`. -/
def Tao : Prop :=
  ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
    open Classical in LogDensityOne fun n => (orbitMin n : ℝ) < f n

/-- **Verified range (known by computation, not in Lean).** Every `n` below `2^71` reaches 1 (Barina, 2025). -/
def VerifiedBelow (B : ℕ) : Prop := ∀ n : ℕ, 0 < n → n < B → ReachesOne n

/-- The number of `n < X` that reach 1 within `⌊c · log n⌋` steps of `T`. -/
noncomputable def countReachWithin (c : ℝ) (X : ℕ) : ℕ :=
  open Classical in
  ((Finset.range X).filter fun n : ℕ => 0 < n ∧ ∃ k : ℕ, (k : ℝ) ≤ c * Real.log (n : ℝ) ∧ T^[k] n = 1).card

/-- **Positive lower density in logarithmic time (claimed 2026, not checked here).** A positive proportion of
`n < X` reach 1 within `c · log n` steps. Mazur (ProofAtlas, 2026) and Lau (AxiomProver, 2026) report Lean proofs for
`c = 10.46`; Lau's constant is `δ = 2^(-2^(2^163))`. -/
def PositiveDensityLogTime (c : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, δ * X ≤ countReachWithin c X

/-- **Arbitrarily dense convergence (open).** For every `ε > 0` there are arbitrarily large `X` with at least
`(1 - ε) X` of the `n < X` reaching 1. Mazur (2026) reports a Lean proof that this implies `Conjecture`. -/
def ArbitrarilyDenseConvergence : Prop :=
  open Classical in
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
    (1 - ε) * X ≤ (((Finset.range X).filter fun n => 0 < n ∧ ReachesOne n).card : ℝ)

/-- `n` lies on an `m`-cycle of the shortcut map: a periodic orbit with `p` distinct points and exactly `m` local
minima. Same shape as `CollatzConjecture.IsMCycle` in google-deepmind/formal-conjectures (Apache-2.0). -/
def IsMCycle (m n : ℕ) : Prop :=
  0 < n ∧ ∃ p > 0, T₁^[p] n = n ∧
    ((List.range p).map (T₁^[·] n)).Nodup ∧
    ((Finset.range p).filter fun i =>
      T₁^[i + 1] n < T₁^[i] n ∧ T₁^[i + 1] n < T₁^[i + 2] n).card = m

/-- **No `m`-cycles for small `m` (known for `m ≤ 91`, Hercher 2023, given `VerifiedBelow (2^71)`).** -/
def NoMCyclesUpTo (M : ℕ) : Prop := ∀ m ≤ M, ∀ n > 2, ¬ IsMCycle m n

/-- A sanity value: 27 takes 111 steps to reach 1. -/
example : T^[111] 27 = 1 := by decide +kernel

end Collatz
