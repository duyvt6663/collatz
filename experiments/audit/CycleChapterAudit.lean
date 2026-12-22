import Collatz.Statements
import Collatz.ResidueSieve
import Collatz.MCycles

/-!
# Headline Audit: Residue Sieve (`2^26`) and Multi-Minimum Cycle Chapter (`m ≤ 42` Unconditional, `m ≤ 111` Conditional)

Standalone restatement of the headline theorems of this pull request using only the
definitions from `Collatz/Statements.lean` (`T`, `T₁`, `ReachesOne`, `VerifiedBelow`,
`IsMCycle`, `NoMCyclesUpTo`) and standard Mathlib types (`ℕ`, `List.range`, `Finset.range`),
with every definition unfolded by definitional equality (`rfl`-compatible).
-/

namespace CycleChapterAudit

/-- 1. Unconditional orbit verification below `2 ^ 26 = 67,108,864` (`VerifiedBelow` and `ReachesOne` unfolded). -/
theorem headline_verifiedBelow_2pow26 :
    ∀ n : ℕ, 0 < n → n < 2 ^ 26 → ∃ k : ℕ, Collatz.T^[k] n = 1 :=
  Collatz.ResidueSieve.verifiedBelow_2pow26

/-- 2. Unconditional zero-table exclusion of nontrivial `m`-cycles through `m ≤ 21`
(`NoMCyclesUpTo` and `IsMCycle` unfolded to `Collatz.T₁`). -/
theorem headline_noMCyclesUpTo_21_zero_tables :
    ∀ m ≤ 21, ∀ n > 2,
      ¬ (0 < n ∧ ∃ p > 0, Collatz.T₁^[p] n = n ∧
          ((List.range p).map (Collatz.T₁^[·] n)).Nodup ∧
          ((Finset.range p).filter fun i =>
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i] n ∧
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i + 2] n).card = m) :=
  Collatz.MCycles.noMCyclesUpTo_21

/-- 3. Unconditional zero-hypothesis exclusion of nontrivial `m`-cycles through `m ≤ 42`
(`NoMCyclesUpTo` and `IsMCycle` unfolded to `Collatz.T₁`). -/
theorem headline_noMCyclesUpTo_42_unconditional :
    ∀ m ≤ 42, ∀ n > 2,
      ¬ (0 < n ∧ ∃ p > 0, Collatz.T₁^[p] n = n ∧
          ((List.range p).map (Collatz.T₁^[·] n)).Nodup ∧
          ((Finset.range p).filter fun i =>
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i] n ∧
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i + 2] n).card = m) :=
  Collatz.MCycles.noMCyclesUpTo_42

/-- 4. Hercher (2023) zero-table exclusion of nontrivial `m`-cycles through `m ≤ 91`
given `VerifiedBelow (2 ^ 71)` (both `VerifiedBelow` and `NoMCyclesUpTo` unfolded). -/
theorem headline_noMCyclesUpTo_91_of_verified_2pow71 :
    (∀ n : ℕ, 0 < n → n < 2 ^ 71 → ∃ k : ℕ, Collatz.T^[k] n = 1) →
    ∀ m ≤ 91, ∀ n > 2,
      ¬ (0 < n ∧ ∃ p > 0, Collatz.T₁^[p] n = n ∧
          ((List.range p).map (Collatz.T₁^[·] n)).Nodup ∧
          ((Finset.range p).filter fun i =>
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i] n ∧
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i + 2] n).card = m) :=
  Collatz.MCycles.noMCyclesUpTo_91_of_verified_2pow71

/-- 5. Claim C07 exclusion of nontrivial `m`-cycles through `m ≤ 111` given `VerifiedBelow (2 ^ 71)`
alone, with zero cap hypotheses (both `VerifiedBelow` and `NoMCyclesUpTo` unfolded). -/
theorem headline_noMCyclesUpTo_111_of_verified :
    (∀ n : ℕ, 0 < n → n < 2 ^ 71 → ∃ k : ℕ, Collatz.T^[k] n = 1) →
    ∀ m ≤ 111, ∀ n > 2,
      ¬ (0 < n ∧ ∃ p > 0, Collatz.T₁^[p] n = n ∧
          ((List.range p).map (Collatz.T₁^[·] n)).Nodup ∧
          ((Finset.range p).filter fun i =>
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i] n ∧
            Collatz.T₁^[i + 1] n < Collatz.T₁^[i + 2] n).card = m) :=
  Collatz.MCycles.noMCyclesUpTo_111_of_verified

#print axioms headline_verifiedBelow_2pow26
#print axioms headline_noMCyclesUpTo_21_zero_tables
#print axioms headline_noMCyclesUpTo_42_unconditional
#print axioms headline_noMCyclesUpTo_91_of_verified_2pow71
#print axioms headline_noMCyclesUpTo_111_of_verified

end CycleChapterAudit
