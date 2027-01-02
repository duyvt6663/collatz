import Collatz.PeriodEleven

/-!
# Counting odd contacts at several common times

Each odd contact v reaches z after r v steps and a odd departures.
It is available at every time R ≥ r v. Prepending even steps
preserves the rank. Each common time contributes a square of ordered
pairs, and a start used at one time cannot occur at a different time.
The counting bound is conditional on the endpoint never reaching 1.
When an orbit reaches 1, the same matching condition instead gives an
exact difference between the two scores at arbitrary visits to 1.
-/

namespace Collatz.PeriodEleven.Threshold

open Collatz.Affine Collatz.Cycles Finset

/-- The shortcut orbit avoids 1, including at time zero. -/
def AvoidsOne (x : ℕ) : Prop := ∀ t : ℕ, T₁^[t] x ≠ 1

/-- Agreement in state and odd count at the same time. -/
def Agrees (x y : ℕ) : Prop :=
  ∃ R : ℕ, T₁^[R] x = T₁^[R] y ∧ oddCount x R = oddCount y R

/-- The full set of ordered pairs counted by C22, including the diagonal.
No restriction on periodicity or divergence is imposed. -/
noncomputable def pairsThrough (U : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 1 U) ×ˢ (Icc 1 U)).filter fun p =>
    AvoidsOne p.1 ∧ AvoidsOne p.2 ∧ Agrees p.1 p.2

theorem avoids_of_reach {x z R : ℕ} (hz : AvoidsOne z) (h : T₁^[R] x = z) :
    AvoidsOne x := by
  intro t ht
  have he : T₁^[t] z = T₁^[R] 1 := by
    rw [← h, ← iterate_add', Nat.add_comm, iterate_add', ht]
  rcases (iterate_T₁_one_two R).1 with h1 | h2
  · exact hz t (he.trans h1)
  · apply hz (t + 1)
    rw [Function.iterate_succ_apply', he, h2]
    rfl

/-- The affine numerator is nonnegative, giving an integer upper cutoff. -/
theorem cutoff {x z a R : ℕ} (hx : T₁^[R] x = z) (ha : oddCount x R = a) :
    x ≤ 2 ^ R * z / 3 ^ a := by
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  rw [mul_comm x, ← hx, ← ha, two_pow_mul_iterate]
  exact Nat.le_add_right _ _

/-- An even prefix adds time without adding any odd departure. -/
theorem even_prefix (d v : ℕ) :
    T₁^[d] (2 ^ d * v) = v ∧ oddCount (2 ^ d * v) d = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : (2 * (2 ^ d * v)) % 2 = 0 := by omega
    have ht : T₁ (2 * (2 ^ d * v)) = 2 ^ d * v := by rw [T₁_even he]; omega
    rw [pow_succ', mul_assoc, Nat.add_comm d 1, iterate_add', oddCount_add,
      oddCount_one, he, Function.iterate_one, ht, zero_add]
    exact ih

/-- Pad a contact with r steps so it arrives at time R. -/
def pad (R r v : ℕ) := 2 ^ (R - r) * v

theorem pad_reaches {v z r a R : ℕ} (hr : r ≤ R)
    (h : T₁^[r] v = z) (ha : oddCount v r = a) :
    T₁^[R] (pad R r v) = z ∧ oddCount (pad R r v) R = a := by
  have he := even_prefix (R - r) v
  let x := pad R r v
  have hx : T₁^[R - r] x = v ∧ oddCount x (R - r) = 0 := he
  change T₁^[R] x = z ∧ oddCount x R = a
  rw [← Nat.sub_add_cancel hr, iterate_add', oddCount_add, hx.1, hx.2, zero_add]
  exact ⟨h, ha⟩

private theorem odd_part_not_lt {v w i j : ℕ} (hv : v % 2 = 1) (hij : i < j)
    (h : 2 ^ i * v = 2 ^ j * w) : False := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [Nat.add_assoc, pow_add, mul_assoc] at h
  have he := Nat.mul_left_cancel (by positivity) h
  rw [pow_succ', mul_assoc] at he
  omega

/-- Equality of two positive starts with odd bases identifies both the
base and the number of added even steps. -/
theorem odd_part_unique {v w i j : ℕ} (hv : v % 2 = 1) (hw : w % 2 = 1)
    (h : 2 ^ i * v = 2 ^ j * w) : v = w ∧ i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (odd_part_not_lt hv hlt h).elim
  · exact ⟨Nat.mul_left_cancel (by positivity) h, rfl⟩
  · exact (odd_part_not_lt hw hgt h.symm).elim

/-- No start is repeated within or between common times. The contact time
r v is fixed once for each odd base v, even when the orbit is periodic. -/
theorem pad_unique {r : ℕ → ℕ} {R Q v w : ℕ}
    (hv : v % 2 = 1) (hw : w % 2 = 1) (hR : r v ≤ R) (hQ : r w ≤ Q)
    (he : pad R (r v) v = pad Q (r w) w) : v = w ∧ R = Q := by
  obtain ⟨rfl, hi⟩ := odd_part_unique hv hw he
  exact ⟨rfl, by omega⟩

/-- Odd contacts with one prescribed arrival time per base. -/
structure Contacts (S : Finset ℕ) (r : ℕ → ℕ) (z a : ℕ) : Prop where
  odd : ∀ v ∈ S, v % 2 = 1
  reaches : ∀ v ∈ S, T₁^[r v] v = z
  rank : ∀ v ∈ S, oddCount v (r v) = a

/-- Contacts available by R. -/
def available (S : Finset ℕ) (r : ℕ → ℕ) (R : ℕ) : Finset ℕ :=
  S.filter fun v => r v ≤ R

/-- The corresponding starts arriving at R. -/
def starts (S : Finset ℕ) (r : ℕ → ℕ) (R : ℕ) : Finset ℕ :=
  (available S r R).image fun v => pad R (r v) v

variable {S : Finset ℕ} {r : ℕ → ℕ} {z a : ℕ}

theorem Contacts.card_starts (h : Contacts S r z a) (R : ℕ) :
    (starts S r R).card = (available S r R).card := by
  apply card_image_iff.mpr
  intro v hv w hw he
  obtain ⟨hv, hR⟩ := mem_filter.mp hv
  obtain ⟨hw, hQ⟩ := mem_filter.mp hw
  exact (pad_unique (h.odd _ hv) (h.odd _ hw) hR hQ he).1

theorem Contacts.disjoint (h : Contacts S r z a) {R Q : ℕ} (hne : R ≠ Q) :
    Disjoint (starts S r R) (starts S r Q) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  obtain ⟨w, hw, he⟩ := mem_image.mp hy
  obtain ⟨hv, hR⟩ := mem_filter.mp hv
  obtain ⟨hw, hQ⟩ := mem_filter.mp hw
  exact hne (pad_unique (h.odd _ hv) (h.odd _ hw) hR hQ he.symm).2

theorem Contacts.mem_starts (h : Contacts S r z a) {R x : ℕ}
    (hx : x ∈ starts S r R) :
    0 < x ∧ T₁^[R] x = z ∧ oddCount x R = a := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  obtain ⟨hv, hR⟩ := mem_filter.mp hv
  have hv' := h.odd v hv
  exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (by omega),
    pad_reaches hR (h.reaches _ hv) (h.rank _ hv)⟩

/-- Every pair of padded starts lies in the full population through U. -/
theorem Contacts.pairs_subset (h : Contacts S r z a) (hz : AvoidsOne z)
    {R U : ℕ} (hU : 2 ^ R * z / 3 ^ a ≤ U) :
    (starts S r R) ×ˢ (starts S r R) ⊆ pairsThrough U := by
  classical
  intro p hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  obtain ⟨hx0, hxz, hxa⟩ := h.mem_starts hx
  obtain ⟨hy0, hyz, hya⟩ := h.mem_starts hy
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, avoids_of_reach hz hxz,
    avoids_of_reach hz hyz, R, hxz.trans hyz.symm, hxa.trans hya.symm⟩
  · exact mem_Icc.mpr ⟨hx0, (cutoff hxz hxa).trans hU⟩
  · exact mem_Icc.mpr ⟨hy0, (cutoff hyz hya).trans hU⟩

/-- At one common time the number of available contacts contributes its
square, counting both orders and the diagonal. -/
theorem Contacts.square_le (h : Contacts S r z a) (hz : AvoidsOne z)
    {R U : ℕ} (hU : 2 ^ R * z / 3 ^ a ≤ U) :
    (available S r R).card ^ 2 ≤ (pairsThrough U).card := by
  rw [sq, ← h.card_starts R, ← card_product]
  exact card_le_card (h.pairs_subset hz hU)

/-- The squares add at any finite set of common times for which the
affine cutoff is at most U. This permits the same odd contacts to be
used repeatedly, since their padded starts are all distinct. -/
theorem Contacts.sum_squares_le (h : Contacts S r z a) (hz : AvoidsOne z)
    (H : Finset ℕ) {U : ℕ} (hU : ∀ R ∈ H, 2 ^ R * z / 3 ^ a ≤ U) :
    (∑ R ∈ H, (available S r R).card ^ 2) ≤ (pairsThrough U).card := by
  let f := fun R => (starts S r R) ×ˢ (starts S r R)
  have hd : (H : Set ℕ).PairwiseDisjoint f := by
    intro R _ Q _ hne
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp (h.disjoint hne) (mem_product.mp hp).1 (mem_product.mp hq).1
  have hsub : H.biUnion f ⊆ pairsThrough U := by
    intro p hp
    obtain ⟨R, hR, hp⟩ := mem_biUnion.mp hp
    exact h.pairs_subset hz (hU R hR) hp
  calc
    _ = ∑ R ∈ H, (f R).card := by simp only [f, card_product, h.card_starts, sq]
    _ = (H.biUnion f).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hsub

/-- One cutoff at the last time suffices for all earlier squares. -/
theorem Contacts.through_time (h : Contacts S r z a) (hz : AvoidsOne z) (R : ℕ) :
    (∑ Q ∈ range (R + 1), (available S r Q).card ^ 2) ≤
      (pairsThrough (2 ^ R * z / 3 ^ a)).card := by
  apply h.sum_squares_le hz
  intro Q hQ
  have hle := Nat.lt_succ_iff.mp (mem_range.mp hQ)
  exact Nat.div_le_div_right (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) hle))

/-- Express the cutoff from the original base P. After d additional
steps, the affine correction must be scaled before taking the floor. -/
theorem cutoff_from_base {P b : ℕ} (hb : T₁^[b] P = z) (ha : oddCount P b = a)
    (d : ℕ) :
    2 ^ (b + d) * z / 3 ^ a = 2 ^ d * P + 2 ^ d * numer P b / 3 ^ a := by
  rw [← hb, ← ha, Nat.add_comm b d, pow_add, mul_assoc, two_pow_mul_iterate,
    mul_add, mul_left_comm (2 ^ d) (3 ^ oddCount P b), Nat.mul_add_div (by positivity)]

/-- A permanent base supplies a permanent endpoint. The base need not be
among the listed contacts. -/
theorem Contacts.from_base (h : Contacts S r z a) {P b : ℕ} (hp : AvoidsOne P)
    (hb : T₁^[b] P = z) (ha : oddCount P b = a) (d : ℕ) :
    (∑ Q ∈ range (b + d + 1), (available S r Q).card ^ 2) ≤
      (pairsThrough (2 ^ d * P + 2 ^ d * numer P b / 3 ^ a)).card := by
  have hz : AvoidsOne z := by
    intro t
    rw [← hb, ← iterate_add']
    exact hp (b + t)
  rw [← cutoff_from_base hb ha d]
  exact h.through_time hz _

/-- A finite sufficient condition for C22 at a proposed cutoff U.
Producing enough contacts at such a cutoff remains a separate problem. -/
theorem Contacts.beats_singleton (h : Contacts S r z a) (hz : AvoidsOne z)
    (H : Finset ℕ) {p U : ℕ} (hlo : p < U) (hhi : U < p ^ 3)
    (hU : ∀ R ∈ H, 2 ^ R * z / 3 ^ a ≤ U)
    (hmass : U ^ 3 < p ^ 3 * ∑ R ∈ H, (available S r R).card ^ 2) :
    ∃ u : ℕ, p < u ∧ u < p ^ 3 ∧ u ^ 3 < p ^ 3 * (pairsThrough u).card := by
  exact ⟨U, hlo, hhi, hmass.trans_le
    (Nat.mul_le_mul_left _ (h.sum_squares_le hz H hU))⟩

/-! ## Scores of matched contacts and visits to 1 -/

section Score

variable {v P x n m i j : ℕ}

/-- The number of odd departures minus the number of even departures. -/
def score (x n : ℕ) : ℤ := 2 * (oddCount x n : ℤ) - n

/-- Equal states and equal ranks preserve the signed difference in arrival
times under every common continuation. -/
theorem score_transfer (he : T₁^[i] v = T₁^[j] P)
    (ha : oddCount v i = oddCount P j) (t : ℕ) :
    score v (i + t) - score P (j + t) = (j : ℤ) - i := by
  unfold score
  rw [oddCount_add, oddCount_add, he, ha]
  omega

/-- On the trivial cycle the score is 0 at 1 and 1 at 2. -/
theorem score_one (t : ℕ) : score 1 t = (T₁^[t] 1 : ℤ) - 1 := by
  unfold score
  induction t with
  | zero => simp
  | succ t ih =>
    rw [oddCount_succ, Function.iterate_succ_apply']
    rcases (iterate_T₁_one_two t).1 with h | h <;> rw [h] at ih ⊢
    · rw [show T₁ 1 = 2 by rfl]
      omega
    · rw [show T₁ 2 = 1 by rfl]
      omega

/-- After a visit to 1 the score alternates, returning to the visit's
score exactly when the state returns to 1. -/
theorem score_after_hit (hn : T₁^[n] x = 1) (t : ℕ) :
    score x (n + t) = score x n + (T₁^[n + t] x : ℤ) - 1 := by
  have hs := score_one t
  unfold score at hs ⊢
  rw [oddCount_add, iterate_add', hn]
  omega

private theorem score_at_later_hit (hn : T₁^[n] x = 1) (hm : T₁^[m] x = 1)
    (hle : n ≤ m) : score x n = score x m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h := score_after_hit hn t
  rw [hm] at h
  omega

/-- The terminal score may be evaluated at any visit to 1. -/
theorem score_at_hit (hn : T₁^[n] x = 1) (hm : T₁^[m] x = 1) :
    score x n = score x m := by
  rcases le_total n m with h | h
  · exact score_at_later_hit hn hm h
  · exact (score_at_later_hit hm hn h).symm

/-- A hit on either orbit supplies a common visit to 1 after the contact,
even if that hit preceded the contact. -/
theorem common_hit (he : T₁^[i] v = T₁^[j] P) (hn : T₁^[n] v = 1) :
    ∃ t : ℕ, T₁^[i + t] v = 1 ∧ T₁^[j + t] P = 1 := by
  have h : T₁^[i + n] v = T₁^[i] 1 := by
    rw [Nat.add_comm, iterate_add', hn]
  have h' : ∃ t : ℕ, T₁^[i + t] v = 1 := by
    rcases (iterate_T₁_one_two i).1 with h1 | h2
    · exact ⟨n, h.trans h1⟩
    · refine ⟨n + 1, ?_⟩
      rw [← Nat.add_assoc, Function.iterate_succ_apply', h, h2]
      rfl
  obtain ⟨t, ht⟩ := h'
  refine ⟨t, ht, ?_⟩
  rw [iterate_add', ← he, ← iterate_add', ht]

/-- Neither chosen visit to 1 needs to be the first visit, or to follow
the matched contact. -/
theorem terminal_transfer (he : T₁^[i] v = T₁^[j] P)
    (ha : oddCount v i = oddCount P j) (hn : T₁^[n] v = 1) (hm : T₁^[m] P = 1) :
    score v n - score P m = (j : ℤ) - i := by
  obtain ⟨t, hv, hp⟩ := common_hit he hn
  rw [score_at_hit hn hv, score_at_hit hm hp]
  exact score_transfer he ha t

/-- A strict affine cutoff below P forces a smaller input and an earlier
arrival than P at this rank. -/
theorem strict_cutoff_of_div (hv : T₁^[i] v = z) (hp : T₁^[j] P = z)
    (hva : oddCount v i = a) (hpa : oddCount P j = a)
    (h : 2 ^ i * z / 3 ^ a < P) : v < P ∧ i < j := by
  refine ⟨(cutoff hv hva).trans_lt h, ?_⟩
  by_contra! hle
  have hmono : 2 ^ j * z / 3 ^ a ≤ 2 ^ i * z / 3 ^ a :=
    Nat.div_le_div_right (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) hle))
  exact (not_le_of_gt h) ((cutoff hp hpa).trans hmono)

/-- The same test by cross multiplication. -/
theorem strict_cutoff (hv : T₁^[i] v = z) (hp : T₁^[j] P = z)
    (hva : oddCount v i = a) (hpa : oddCount P j = a)
    (hlt : 2 ^ i * z < 3 ^ a * P) : v < P ∧ i < j := by
  apply strict_cutoff_of_div hv hp hva hpa
  rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm P]
  exact hlt

/-- Under the strict test, any visit of the smaller input to 1 gives a
visit of P to 1 with a strictly smaller terminal score. -/
theorem strict_terminal_transfer (hv : T₁^[i] v = z) (hp : T₁^[j] P = z)
    (hva : oddCount v i = a) (hpa : oddCount P j = a)
    (hlt : 2 ^ i * z < 3 ^ a * P) (hn : T₁^[n] v = 1) :
    v < P ∧ i < j ∧ ∃ m : ℕ, T₁^[m] P = 1 ∧ score P m < score v n := by
  obtain ⟨hvp, hij⟩ := strict_cutoff hv hp hva hpa hlt
  have he := hv.trans hp.symm
  obtain ⟨t, _, hm⟩ := common_hit he hn
  have hs := terminal_transfer he (hva.trans hpa.symm) hn hm
  exact ⟨hvp, hij, j + t, hm, by omega⟩

end Score

end Collatz.PeriodEleven.Threshold
