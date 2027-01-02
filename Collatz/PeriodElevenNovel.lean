import Collatz.PeriodElevenReuse

/-!
# Which contacts can give first access?

A meeting at positive dates extends an earlier rank-matched meeting exactly
when the two last departures have the same parity. This test survives every
common lift. A different departure rules out earlier meetings of this pair.
Another small input can still give earlier access at the same shift.
-/

namespace Collatz.PeriodEleven.Reuse

open Collatz.Affine Collatz.Cycles

/-- Both paths have the same number of steps left at the earlier meeting. -/
def Earlier (P v j r : ℕ) : Prop :=
  ∃ i < j, ∃ t, t + (j - i) = r ∧ Contact P v i t

variable {P v j r : ℕ}

/-- For a positive reference orbit, rank matching forces the alignment. -/
theorem Contact.earlier_iff (p : Contact P v j r) (hp : 0 < P) :
    Earlier P v j r ↔ ∃ i < j, ∃ t, Contact P v i t := by
  constructor
  · rintro ⟨i, hi, t, _, q⟩
    exact ⟨i, hi, t, q⟩
  · rintro ⟨i, hi, t, q⟩
    exact ⟨i, hi, t, (p.offset hp q hi.le).symm, q⟩

theorem Contact.advance (p : Contact P v j r) (d : ℕ) : Contact P v (j + d) (r + d) := by
  unfold Contact Path
  rw [iterate_add', iterate_add', oddCount_add, oddCount_add, p.1, p.2]
  exact ⟨rfl, rfl⟩

/-- Checking the preceding date suffices for the entire earlier history. -/
theorem earlier_succ_iff : Earlier P v (j + 1) (r + 1) ↔ Contact P v j r := by
  constructor
  · rintro ⟨i, hi, t, ht, q⟩
    have h := q.advance (j - i)
    rwa [show i + (j - i) = j by omega, show t + (j - i) = r by omega] at h
  · intro q
    exact ⟨j, by omega, r, by omega, q⟩

/-- A common last departure cancels from the two equal odd counts. -/
theorem Contact.earlier_iff_state (p : Contact P v (j + 1) (r + 1)) :
    Earlier P v (j + 1) (r + 1) ↔ T₁^[r] v = T₁^[j] P := by
  rw [earlier_succ_iff]
  refine ⟨fun q => q.1, fun h => ⟨h, ?_⟩⟩
  have hc := p.2
  rw [oddCount_succ, oddCount_succ, h] at hc
  exact Nat.add_right_cancel hc

private theorem same_parent {x y : ℕ} (e : T₁ x = T₁ y) (h : x % 2 = y % 2) : x = y := by
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · rw [T₁_even (h.trans hy), T₁_even hy] at e
    omega
  · rw [T₁_odd (h.trans hy), T₁_odd hy] at e
    omega

theorem Contact.earlier_iff_parity (p : Contact P v (j + 1) (r + 1)) :
    Earlier P v (j + 1) (r + 1) ↔ T₁^[r] v % 2 = T₁^[j] P % 2 := by
  have h := p.1
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
  rw [p.earlier_iff_state]
  exact ⟨fun e => by rw [e], same_parent h⟩

/-- A restored cut used at first access must make the opposite departure. -/
theorem FirstContact.opposite (p : FirstContact P v (j + 1) (r + 1)) (hp : 0 < P) :
    T₁^[r] v % 2 ≠ T₁^[j] P % 2 := by
  obtain ⟨q, _, _, _, _, hj, cut, first⟩ := p
  intro h
  have prev := earlier_succ_iff.mp (q.earlier_iff_parity.mpr h)
  have := q.first hp hj cut first prev
  omega

/-- Both translated inputs carry exactly the same extra factor after their
respective clocks. The power of two left at the cut can have any exponent. -/
theorem Contact.translate (p : Contact P v j r) (k u : ℕ) :
    Contact (P + 2 ^ j * (2 ^ k * u)) (v + 2 ^ r * (2 ^ k * u)) j r := by
  unfold Contact
  rw [iterate_add_two_pow_mul, oddCount_eq_of_modEq
    (show P + 2 ^ j * (2 ^ k * u) ≡ P [MOD 2 ^ j] by simp [Nat.ModEq])]
  exact Path.lift p _

/-- The predecessor of the translated contact lies on the translated
reference path exactly for the old contacts. -/
theorem Contact.earlier_iff_translated_state (p : Contact P v (j + 1) (r + 1)) (k u : ℕ) :
    Earlier P v (j + 1) (r + 1) ↔
      T₁^[r] (v + 2 ^ (r + 1) * (2 ^ k * u)) = T₁^[j] (P + 2 ^ (j + 1) * (2 ^ k * u)) := by
  have parity (x n : ℕ) :
      T₁^[n] (x + 2 ^ (n + 1) * (2 ^ k * u)) % 2 = T₁^[n] x % 2 :=
    parity_eq_of_modEq (L := n + 1) (by simp [Nat.ModEq]) n (by omega)
  rw [← (p.translate k u).earlier_iff_state, (p.translate k u).earlier_iff_parity,
    parity, parity, p.earlier_iff_parity]

/-- An opposite departure gives a distinct predecessor on every lift. -/
theorem Contact.novel_iff (p : Contact P v (j + 1) (r + 1)) (k u : ℕ) :
    T₁^[r] v % 2 ≠ T₁^[j] P % 2 ↔
      T₁^[r] (v + 2 ^ (r + 1) * (2 ^ k * u)) ≠ T₁^[j] (P + 2 ^ (j + 1) * (2 ^ k * u)) :=
  not_congr (p.earlier_iff_parity.symm.trans (p.earlier_iff_translated_state k u))

end Collatz.PeriodEleven.Reuse

namespace Collatz.PeriodEleven.Novel

open Collatz.Affine Collatz.PeriodEleven.Reuse Finset

/-- A positive input through U can reach x by age D, including age zero. -/
def Access (U D x : ℕ) : Prop :=
  ∃ y, 0 < y ∧ y ≤ U ∧ ∃ n ≤ D, T₁^[n] y = x

/-- The deadline at date i is B + i. Earlier access may use any input. -/
def FirstAccess (U B X j : ℕ) : Prop :=
  Access U (B + j) (T₁^[j] X) ∧ ∀ i < j, ¬ Access U (B + i) (T₁^[i] X)

variable {U B D X j x : ℕ}

theorem Access.follow (a : Access U D x) (d : ℕ) : Access U (D + d) (T₁^[d] x) := by
  obtain ⟨y, hy, hU, n, hn, h⟩ := a
  exact ⟨y, hy, hU, n + d, by omega, by rw [iterate_add', h]⟩

theorem first_succ_iff :
    FirstAccess U B X (j + 1) ↔
      Access U (B + (j + 1)) (T₁^[j + 1] X) ∧ ¬ Access U (B + j) (T₁^[j] X) := by
  refine ⟨fun h => ⟨h.1, h.2 j (by omega)⟩, ?_⟩
  rintro ⟨a, h⟩
  refine ⟨a, fun i hi b => h ?_⟩
  have c := b.follow (j - i)
  rwa [← iterate_add', add_assoc, show i + (j - i) = j by omega] at c

/-- A label (v,r) has input v and duration r + 1. The spare exponent k
is measured after the final step. -/
def shifted (v r k u : ℕ) := v + 2 ^ (r + 1) * (2 ^ k * u)

/-- For a distinct second parent z, every positive-age arrival avoiding the
preceding reference state must pass through z. Keep the age-zero case. -/
theorem first_iff_other_parent {z : ℕ} (hz : T₁ z = T₁^[j + 1] X) (ne : z ≠ T₁^[j] X) :
    FirstAccess U B X (j + 1) ↔
      ((0 < T₁^[j + 1] X ∧ T₁^[j + 1] X ≤ U) ∨ Access U (B + j) z) ∧
        ¬ Access U (B + j) (T₁^[j] X) := by
  rw [first_succ_iff]
  have hX := Function.iterate_succ_apply' T₁ j X
  have opp : z % 2 ≠ T₁^[j] X % 2 := fun h => ne (same_parent (hz.trans hX) h)
  constructor
  · rintro ⟨⟨y, hy, hU, n, hn, e⟩, old⟩
    refine ⟨?_, old⟩
    cases n with
    | zero =>
      change y = _ at e
      exact Or.inl (e ▸ And.intro hy hU)
    | succ n =>
      rw [Function.iterate_succ_apply'] at e
      have diff : T₁^[n] y % 2 ≠ T₁^[j] X % 2 :=
        fun h => old ⟨y, hy, hU, n, by omega, same_parent (e.trans hX) h⟩
      exact Or.inr ⟨y, hy, hU, n, by omega, same_parent (e.trans hz.symm) (by omega)⟩
  · rintro ⟨direct | a, old⟩
    · exact ⟨⟨_, direct.1, direct.2, 0, Nat.zero_le _, rfl⟩, old⟩
    · have b := a.follow 1
      rw [Function.iterate_one, hz, add_assoc] at b
      exact ⟨b, old⟩

/-- One novel contact identifies the other parent for all shifts. The input
reaching that parent need not use the particular cut in the hypothesis. -/
theorem first_iff_novel {P v r : ℕ} (p : Contact P v (j + 1) (r + 1))
    (opp : T₁^[r] v % 2 ≠ T₁^[j] P % 2) (k u : ℕ) :
    let Y := T₁^[j + 1] (shifted P j k u)
    FirstAccess U B (shifted P j k u) (j + 1) ↔
      ((0 < Y ∧ Y ≤ U) ∨ Access U (B + j) (T₁^[r] (shifted v r k u))) ∧
        ¬ Access U (B + j) (T₁^[j] (shifted P j k u)) := by
  apply first_iff_other_parent _ ((p.novel_iff k u).mp opp)
  rw [← Function.iterate_succ_apply' T₁ r]
  exact (p.translate k u).1

/-- Access via at least one specified cut. Here D is the deadline at the
preceding date, so the full deadline for the label is D + 1. -/
def Via (F : Finset (ℕ × ℕ)) (U D k u : ℕ) : Prop :=
  ∃ q ∈ F, q.2 ≤ D ∧ Access U (D - q.2) (shifted q.1 q.2 k u)

def novel (F : Finset (ℕ × ℕ)) (P j : ℕ) : Finset (ℕ × ℕ) :=
  F.filter fun q => T₁^[q.2] q.1 % 2 ≠ T₁^[j] P % 2

variable {F : Finset (ℕ × ℕ)} {P k u : ℕ}

/-- Access via a specified contact is first precisely when an opposite
departure is available and the preceding target has no access at all. -/
theorem via_first_iff (valid : ∀ q ∈ F, Contact P q.1 (j + 1) (q.2 + 1)) :
    Via F U (B + j) k u ∧ FirstAccess U B (shifted P j k u) (j + 1) ↔
      Via (novel F P j) U (B + j) k u ∧
        ¬ Access U (B + j) (T₁^[j] (shifted P j k u)) := by
  rw [first_succ_iff]
  constructor
  · rintro ⟨⟨q, hq, hD, a⟩, _, old⟩
    refine ⟨⟨q, mem_filter.mpr ⟨hq, ((valid q hq).novel_iff k u).mpr ?_⟩, hD, a⟩, old⟩
    intro e
    have b := a.follow q.2
    unfold shifted at b
    rw [Nat.sub_add_cancel hD, e] at b
    exact old b
  · rintro ⟨⟨q, hq, hD, a⟩, old⟩
    have hF := (mem_filter.mp hq).1
    refine ⟨⟨q, hF, hD, a⟩, ?_, old⟩
    have b := a.follow (q.2 + 1)
    unfold shifted at b
    rw [← add_assoc, Nat.sub_add_cancel hD, add_assoc, ((valid q hF).translate k u).1] at b
    exact b

open scoped Classical in
/-- Count shifts once, even if several cuts work. The second term removes
the overlap with earlier access, including access outside the family. -/
theorem via_card (valid : ∀ q ∈ F, Contact P q.1 (j + 1) (q.2 + 1))
    (S : Finset ℕ) (U B k : ℕ) :
    #{u ∈ S | Via F U (B + j) k u ∧ FirstAccess U B (shifted P j k u) (j + 1)} +
      #{u ∈ S | Via (novel F P j) U (B + j) k u ∧
        Access U (B + j) (T₁^[j] (shifted P j k u))} =
      #{u ∈ S | Via (novel F P j) U (B + j) k u} := by
  rw [filter_congr (fun _ _ => via_first_iff valid), ← filter_filter, ← filter_filter,
    add_comm]
  exact card_filter_add_card_filter_not _

end Collatz.PeriodEleven.Novel
