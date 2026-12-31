import Collatz.PeriodEleven

/-!
# Moving only the last full-width deadline

For the integer counts in [W14143 §8](https://research-crafter.com/p/collatz/docs/W14143),
fix the half-width test and all full-width tests except the last hit.
One new full win either fills a place between 838 and 839 times the
half count, or increases the signed excess by one. These statements
hold on arbitrary finite sets, including low-bit classes in an octave.
-/

namespace Collatz.PeriodEleven.Cutoff

open Finset

/-- The original inclusive deadline. -/
def horizon (r : ℕ) : ℕ := 5 * r ^ 2

/-- Last probe at full width. -/
def lastProbe (r u : ℕ) : ℕ := 3 ^ (249848 * r / 100000) * u

/-- The full test with the additional deadline D on the last probe alone. -/
def Full (r D u : ℕ) : Prop :=
  (Qualifies r 0 u (horizon r) ∧ HitsBy (center r u) (horizon r)) ∧ HitsBy (lastProbe r u) D

/-- For an admissible s the extra exponent is 14 times the number of width changes. -/
def Half (r s u : ℕ) : Prop :=
  Qualifies s (14 * ((r - s) / 11)) u (horizon r) ∧ HitsBy (center r u) (horizon r)

theorem full_mono {r D E u : ℕ} (h : D ≤ E) (hu : Full r D u) : Full r E u := by
  obtain ⟨hw, t, ht, hit⟩ := hu
  exact ⟨hw, t, ht.trans h, hit⟩

theorem full_at_horizon (r u : ℕ) :
    Full r (horizon r) u ↔ Qualifies r 0 u (horizon r) ∧ HitsBy (center r u) (horizon r) := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  simpa only [lastProbe, zero_add] using h.1.2.2.2

/-- In an octave of height r², the word w fixes the low m bits. -/
def cell (r m w : ℕ) : Finset ℕ :=
  (Ico (2 ^ (r ^ 2)) (2 ^ (r ^ 2 + 1))).filter fun u => u % 2 ^ m = w

noncomputable section

open scoped Classical

/-- Integer counts use no normalization by class size. -/
def count (S : Finset ℕ) (P : ℕ → Prop) : ℤ := (S.filter P).card

theorem count_mono (S : Finset ℕ) {P Q : ℕ → Prop} (h : ∀ u, P u → Q u) :
    count S P ≤ count S Q := by
  unfold count
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨hs, hp⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hs, h u hp⟩

/-- New wins are exactly the full wins at E whose last probe did not hit by D. -/
theorem new_wins (r : ℕ) (S : Finset ℕ) {D E : ℕ} (h : D ≤ E) :
    count S (Full r E) - count S (Full r D) =
      count S (fun u => Full r E u ∧ ¬ HitsBy (lastProbe r u) D) := by
  have eq : (S.filter (Full r E)).filter (fun u => HitsBy (lastProbe r u) D) =
      S.filter (Full r D) := by
    ext u
    simp only [mem_filter]
    exact ⟨fun ⟨⟨hs, he⟩, hd⟩ => ⟨hs, he.1, hd⟩,
      fun ⟨hs, hd⟩ => ⟨⟨hs, full_mono h hd⟩, hd.2⟩⟩
  have split := card_filter_add_card_filter_not
    (s := S.filter (Full r E)) (fun u => HitsBy (lastProbe r u) D)
  rw [eq, filter_filter] at split
  unfold count
  rw [sub_eq_iff_eq_add, add_comm]
  rw [← Nat.cast_add, ← split]
  congr 3
  ext u
  simp only [mem_filter]

/-- Full wins beyond the upper boundary. -/
def upper (f b : ℤ) : ℤ := max (f - 839 * b) 0

/-- Full wins missing from the lower boundary. -/
def lower (f b : ℤ) : ℤ := max (838 * b - f) 0

/-- Number of places filled strictly above 838b and at most 839b. -/
def clipped (f b : ℤ) : ℤ := min b (max (f - 838 * b) 0)

theorem signed_eq (f b : ℤ) (hb : 0 ≤ b) :
    upper f b - lower f b = f - 838 * b - clipped f b := by
  unfold upper lower clipped
  omega

/-- New full wins outside the middle interval. -/
def outside (f g b : ℤ) : ℤ := (g - f) - (clipped g b - clipped f b)

/-- A single arrival fills a middle place for counts 838b + 1 through 839b.
Every other arrival increases the signed difference by exactly one. -/
theorem outside_one (f b : ℤ) :
    outside f (f + 1) b = if 838 * b ≤ f ∧ f < 839 * b then 0 else 1 := by
  unfold outside clipped
  split <;> omega

theorem signed_change (f g b : ℤ) (hb : 0 ≤ b) :
    (upper g b - lower g b) - (upper f b - lower f b) = outside f g b := by
  rw [signed_eq _ _ hb, signed_eq _ _ hb]
  unfold outside
  omega

theorem outside_bounds {f g b : ℤ} (h : f ≤ g) :
    0 ≤ outside f g b ∧ outside f g b ≤ g - f := by
  unfold outside clipped
  omega

variable (r s : ℕ) (W : Finset ℕ) (S : ℕ → Finset ℕ)

/-- Take W = range (2^m) and S = cell r m for all words of length m. -/
def U (D : ℕ) : ℤ := ∑ w ∈ W, upper (count (S w) (Full r D)) (count (S w) (Half r s))

def L (D : ℕ) : ℤ := ∑ w ∈ W, lower (count (S w) (Full r D)) (count (S w) (Half r s))

def gain (D E : ℕ) : ℤ :=
  ∑ w ∈ W, outside (count (S w) (Full r D)) (count (S w) (Full r E)) (count (S w) (Half r s))

/-- Prefix count after deleting the middle ranks in each word. -/
def retained (D : ℕ) : ℤ :=
  ∑ w ∈ W, outside 0 (count (S w) (Full r D)) (count (S w) (Half r s))

def halfTotal : ℤ := ∑ w ∈ W, count (S w) (Half r s)

theorem signed_total (D : ℕ) :
    U r s W S D - L r s W S D = retained r s W S D - 838 * halfTotal r s W S := by
  unfold U L retained halfTotal
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  have hn : 0 ≤ count (S w) (Half r s) := Int.natCast_nonneg _
  rw [signed_eq _ _ hn]
  unfold outside clipped
  omega

/-- A strict lead needs one retained arrival beyond 838 times the total
number of half wins. This also covers a class with zero half wins. -/
theorem lead_iff (D : ℕ) :
    L r s W S D < U r s W S D ↔
    838 * halfTotal r s W S + 1 ≤ retained r s W S D := by
  have hs := signed_total r s W S D
  omega

theorem total_change (D E : ℕ) :
    (U r s W S E - L r s W S E) - (U r s W S D - L r s W S D) = gain r s W S D E := by
  unfold U L gain
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  exact signed_change _ _ _ (Int.natCast_nonneg _)

theorem gain_bounds {D E : ℕ} (h : D ≤ E) :
    0 ≤ gain r s W S D E ∧
      gain r s W S D E ≤ ∑ w ∈ W,
        count (S w) (fun u => Full r E u ∧ ¬ HitsBy (lastProbe r u) D) := by
  have hb (w : ℕ) := outside_bounds (b := count (S w) (Half r s))
    (count_mono (S w) (P := Full r D) (Q := Full r E) (fun _ => full_mono h))
  constructor
  · exact sum_nonneg (fun w _ => (hb w).1)
  · apply sum_le_sum
    intro w _
    rw [← new_wins _ _ h]
    exact (hb w).2

/-- The opposing bound at E is equivalent to covering the entire gain by the
deficit at D. In particular E can be the original horizon. -/
theorem comparison_iff (D E : ℕ) :
    U r s W S E ≤ L r s W S E ↔ gain r s W S D E ≤ L r s W S D - U r s W S D := by
  rw [← total_change]
  omega

theorem persists {D E : ℕ} (h : D ≤ E) (hd : L r s W S D < U r s W S D) :
    L r s W S E < U r s W S E := by
  have h₁ := total_change r s W S D E
  have h₂ := (gain_bounds r s W S h).1
  omega

/-- If the upper total ever leads by the horizon, it has a unique first
strict lead. The signed difference may be zero for several dates. -/
theorem first_lead (h : L r s W S (horizon r) < U r s W S (horizon r)) :
    ∃! t : ℕ, t ≤ horizon r ∧ ∀ d : ℕ, L r s W S d < U r s W S d ↔ t ≤ d := by
  have he : ∃ t, L r s W S t < U r s W S t := ⟨_, h⟩
  refine ⟨Nat.find he, ⟨Nat.find_min' he h, fun d => ?_⟩, ?_⟩
  · exact ⟨Nat.find_min' he, fun htd => persists r s W S htd (Nat.find_spec he)⟩
  · intro t ht
    exact le_antisymm ((ht.2 _).mp (Nat.find_spec he)) (Nat.find_min' he ((ht.2 _).mpr le_rfl))

end

end Collatz.PeriodEleven.Cutoff
