import Collatz.PeriodEleven

/-!
# Two short inverse paths using the same ternary digits

Two paths with the same odd count transport a common target translation.
For two consecutive targets, one congruence supplies both paths with
arbitrarily many initial odd steps. A further pair of equal-length paths
can then carry the construction to a different gap.
-/

namespace Collatz.PeriodEleven.Reuse

open Collatz.Affine Collatz.Cycles

/-- A shortcut path with a specified duration and number of odd departures. -/
def Path (x n a y : ℕ) : Prop :=
  T₁^[n] x = y ∧ oddCount x n = a

/-- The lengths may differ, but both paths have the same odd count. -/
def Pair (x x' n n' a y y' : ℕ) : Prop :=
  Path x n a y ∧ Path x' n' a y'

theorem Path.follow {x n a y m b z : ℕ} (p : Path x n a y) (q : Path y m b z) :
    Path x (n + m) (a + b) z := by
  unfold Path
  rw [iterate_add', oddCount_add, p.1, p.2, q.1, q.2]
  exact ⟨rfl, rfl⟩

theorem Path.lift {x n a y : ℕ} (p : Path x n a y) (r : ℕ) :
    Path (x + 2 ^ n * r) n a (y + 3 ^ a * r) := by
  constructor
  · rw [iterate_add_two_pow_mul, p.1, p.2]
  · exact (oddCount_eq_of_modEq (by simp [Nat.ModEq])).trans p.2

theorem Path.bounds {x n a y : ℕ} (p : Path x n a y) (hy : 0 < y) :
    0 < x ∧ x * 3 ^ a ≤ 2 ^ n * y := by
  constructor
  · by_contra! hx
    have e := p.1
    rw [Nat.eq_zero_of_le_zero hx, Function.iterate_fixed (show T₁ 0 = 0 by rfl)] at e
    omega
  · rw [← p.1, two_pow_mul_iterate, p.2, mul_comm x]
    exact Nat.le_add_right _ _

theorem Pair.follow {x x' n n' a y y' m m' b z z' : ℕ}
    (p : Pair x x' n n' a y y') (q : Pair y y' m m' b z z') :
    Pair x x' (n + m) (n' + m') (a + b) z z' :=
  ⟨p.1.follow q.1, p.2.follow q.2⟩

/-- Equal clocks transport the input gap unchanged through every lift,
and equal ranks do the same for the output gap. -/
theorem transport {x d' n a y d : ℕ} (p : Pair x (x + d') n n a y (y + d)) (r : ℕ) :
    Pair (x + 2 ^ n * r) (x + 2 ^ n * r + d') n n a
      (y + 3 ^ a * r) (y + 3 ^ a * r + d) := by
  rw [add_right_comm x _ d', add_right_comm y _ d]
  exact ⟨p.1.lift r, p.2.lift r⟩

/-- A path whose endpoint plus one is divisible by 3^k admits k
additional odd departures at its beginning. -/
private theorem odd_run {x y k w : ℕ} (hx : x + 1 = 2 ^ k * w)
    (hy : y + 1 = 3 ^ k * w) : Path x k k y := by
  induction k generalizing x w with
  | zero =>
    simp only [pow_zero, one_mul] at hx hy
    exact ⟨show x = y by omega, oddCount_zero _⟩
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hx
    have hodd : x % 2 = 1 := by omega
    have step : T₁ x + 1 = 2 ^ k * (3 * w) := by
      rw [T₁_odd hodd, mul_left_comm]
      omega
    rw [pow_succ, mul_assoc] at hy
    have p := ih step hy
    unfold Path
    rw [Function.iterate_succ_apply, p.1, oddCount_succ_left, hodd, p.2, add_comm 1]
    exact ⟨rfl, rfl⟩

/-- The last six and five departures have respective parity words
101000 and 00011. Both are preceded by k odd departures. -/
theorem gap_one {v k w : ℕ} (align : 32 * v + 1 = 3 ^ (k + 2) * w) :
    Pair (2 ^ (k + 1) * w - 1) (2 ^ k * w - 1) (k + 6) (k + 5) (k + 2) v (v + 1) := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at align
  rw [pow_add, mul_right_comm, mul_comm _ (3 ^ 2)] at align
  norm_num at align
  let r := v / 9
  have hv : v = 7 + 9 * r := by dsimp [r]; omega
  have a : 3 ^ k * w = 25 + 32 * r := by omega
  have p : Path (2 ^ (k + 1) * w - 1) k k (49 + 2 ^ 6 * r) := by
    refine odd_run (w := 2 * w) ?_ ?_
    · rw [pow_succ, mul_assoc]
      exact Nat.sub_add_cancel (show 0 < 2 ^ k * (2 * w) by positivity)
    · rw [mul_left_comm, a]
      norm_num
      omega
  have q : Path (2 ^ k * w - 1) k k (24 + 2 ^ 5 * r) := by
    refine odd_run (w := w) (Nat.sub_add_cancel (show 0 < 2 ^ k * w by positivity)) ?_
    rw [a]
    norm_num
    omega
  have left : Path 49 6 2 7 := by unfold Path; decide +kernel
  have right : Path 24 5 2 8 := by unfold Path; decide +kernel
  have hl := left.lift r
  have hr := right.lift r
  rw [show 7 + 3 ^ 2 * r = v by norm_num; omega] at hl
  rw [show 8 + 3 ^ 2 * r = v + 1 by norm_num; omega] at hr
  exact ⟨p.follow hl, q.follow hr⟩

/-- Any prescribed residue of a target can be reached by fixing the same
number of ternary digits of a translation with slope a power of two. -/
theorem prescribe (P h K y : ℕ) :
    ∃ r < 3 ^ K, ∀ t : ℕ, P + 2 ^ h * (r + 3 ^ K * t) ≡ y [MOD 3 ^ K] := by
  have pos : 0 < 3 ^ K := by positivity
  let f : Fin (3 ^ K) → Fin (3 ^ K) := fun i =>
    ⟨(P + 2 ^ h * i.val) % (3 ^ K), Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i j e
    have h₁ : P + 2 ^ h * i.val ≡ P + 2 ^ h * j.val [MOD 3 ^ K] := congrArg Fin.val e
    have h₂ := Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime (3 ^ K) (2 ^ h) from Nat.Coprime.pow _ _ (by decide))
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl P) h₁)
    exact Fin.ext (h₂.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective inj ⟨y % (3 ^ K), Nat.mod_lt _ pos⟩
  have base : P + 2 ^ h * r.val ≡ y [MOD 3 ^ K] := congrArg Fin.val hr
  refine ⟨r.val, r.isLt, fun t => ?_⟩
  rw [mul_add, ← add_assoc, mul_left_comm (2 ^ h) (3 ^ K)]
  simpa using base

/-- One target residue supplies the two terminal paths. -/
theorem align_trits (v h K : ℕ) :
    ∃ r < 3 ^ K, ∀ t : ℕ, 3 ^ K ∣ 32 * (v + 2 ^ h * (r + 3 ^ K * t)) + 1 := by
  obtain ⟨r, hr, ha⟩ := prescribe (32 * v + 1) (5 + h) K 0
  refine ⟨r, hr, fun t => ?_⟩
  rw [mul_add, add_right_comm, ← mul_assoc, show (32 : ℕ) * 2 ^ h = 2 ^ (5 + h) by
    rw [pow_add]; rfl]
  exact Nat.modEq_zero_iff_dvd.mp (ha t)

/-- The same residue of the translation works for both targets. The
specified suffix transports gap one to d while preserving the rank. -/
theorem gap_one_transport {v n a y d : ℕ} (hy : 0 < y)
    (p : Pair v (v + 1) n n a y (y + d)) (h k : ℕ) :
    ∃ r < 3 ^ (k + 2), ∀ t : ℕ,
      let Y := y + 3 ^ a * (2 ^ h * (r + 3 ^ (k + 2) * t))
      ∃ x x' : ℕ, 0 < x ∧ 0 < x' ∧ x = 2 * x' + 1 ∧
        Pair x x' (k + 6 + n) (k + 5 + n) (k + 2 + a) Y (Y + d) ∧
        x * 3 ^ (k + 2 + a) ≤ 2 ^ (k + 6 + n) * Y ∧
        x' * 3 ^ (k + 2 + a) ≤ 2 ^ (k + 5 + n) * (Y + d) := by
  obtain ⟨r, hr, ha⟩ := align_trits v (n + h) (k + 2)
  refine ⟨r, hr, fun t => ?_⟩
  obtain ⟨w, hw⟩ := ha t
  rw [pow_add 2, mul_assoc] at hw
  have hw' : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at hw
  have paths := (gap_one hw).follow (transport p _)
  obtain ⟨hx, bx⟩ := paths.1.bounds (by omega)
  obtain ⟨hx', bx'⟩ := paths.2.bounds (by omega)
  refine ⟨_, _, hx, hx', ?_, paths, bx, bx'⟩
  rw [pow_succ, mul_right_comm]
  have : 0 < 2 ^ k * w := by positivity
  omega

/-- A block sends gap e to gap d with the same clock and rank on both
paths. The input order is allowed to reverse. -/
def Bridge (e d n a : ℕ) : Prop :=
  ∃ x y : ℕ, Pair x (x + e) n n a y (y + d) ∨ Pair (x + e) x n n a y (y + d)

theorem Pair.swap {x x' n n' a y y' : ℕ} (p : Pair x x' n n' a y y') :
    Pair x' x n' n a y' y := ⟨p.2, p.1⟩

private theorem lift_block {x e n a y d : ℕ}
    (p : Pair x (x + e) n n a y (y + d) ∨ Pair (x + e) x n n a y (y + d)) (r : ℕ) :
    let X := x + 2 ^ n * r
    let Y := y + 3 ^ a * r
    Pair X (X + e) n n a Y (Y + d) ∨ Pair (X + e) X n n a Y (Y + d) := by
  rcases p with p | p
  · exact Or.inl (transport p r)
  · right
    rw [add_right_comm x _ e, add_right_comm y _ d]
    exact ⟨p.1.lift r, p.2.lift r⟩

/-- The two occurrences of the intermediate gap can always be aligned.
Both the lengths and the odd counts add, including for reversed paths. -/
theorem Bridge.follow {e d f n a m b : ℕ} (p : Bridge e d n a) (q : Bridge d f m b) :
    Bridge e f (n + m) (a + b) := by
  obtain ⟨x, y, hp⟩ := p
  obtain ⟨u, v, hq⟩ := q
  obtain ⟨r, _, ha⟩ := prescribe u m a y
  have le : y ≤ u + 2 ^ m * (r + 3 ^ a * y) := by
    have h₁ := Nat.le_mul_of_pos_left y (show 0 < 3 ^ a by positivity)
    have h₂ := Nat.le_mul_of_pos_left (r + 3 ^ a * y) (show 0 < 2 ^ m by positivity)
    omega
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_exists_eq_add le).mp (ha y).symm
  have left := lift_block hp s
  have right := lift_block hq (r + 3 ^ a * y)
  dsimp only at left right
  rw [hs] at right
  refine ⟨x + 2 ^ n * s, v + 3 ^ b * (r + 3 ^ a * y), ?_⟩
  rcases left with l | l <;> rcases right with r | r
  · exact Or.inl (l.follow r)
  · exact Or.inr (l.swap.follow r)
  · exact Or.inr (l.follow r)
  · exact Or.inl (l.swap.follow r)

private theorem numer_bound (x n : ℕ) :
    numer x n < 2 ^ n * 3 ^ oddCount x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [numer_succ, oddCount_succ, pow_add 3, pow_succ 2]
    have le := Nat.le_mul_of_pos_right (2 ^ n) (show 0 < 3 ^ oddCount x n by positivity)
    rcases Nat.mod_two_eq_zero_or_one (T₁^[n] x) with h | h <;> rw [h] <;>
      norm_num <;> nlinarith

/-- Every sufficiently large target in the same ternary residue class
admits the same length and rank, even below the original target. -/
theorem Path.retarget {x n a y Y : ℕ} (p : Path x n a y)
    (cong : Y ≡ y [MOD 3 ^ a]) (large : 3 ^ a ≤ Y) :
    ∃ z, Path z n a Y := by
  let u := x % (2 ^ n)
  have hu : u < 2 ^ n := Nat.mod_lt _ (by positivity)
  have ho : oddCount u n = a := (oddCount_eq_of_modEq (by simp [u, Nat.ModEq])).trans p.2
  have hv : T₁^[n] u ≡ y [MOD 3 ^ a] := by
    have h := iterate_add_two_pow_mul u (x / 2 ^ n) n
    rw [show u + 2 ^ n * (x / 2 ^ n) = x from Nat.mod_add_div _ _, p.1, ho] at h
    rw [h]
    simp
  have hb : T₁^[n] u < 3 ^ a + 3 ^ a := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ n)
    rw [two_pow_mul_iterate, ho, mul_add, mul_comm (2 ^ n) (3 ^ a)]
    exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hu (by positivity))
      (by simpa only [ho, mul_comm (2 ^ n)] using numer_bound u n)
  have eq := hv.trans cong.symm
  obtain ⟨r, rfl⟩ := (Nat.modEq_iff_exists_eq_add (eq.le_of_lt_add (by omega))).mp eq
  exact ⟨_, Path.lift (x := u) ⟨rfl, ho⟩ r⟩

/-- For any two initial targets P and P+d, a block from gap one to d
gives one common class of shifts of slope 2^h. The two durations are
fixed across this entire class. Only the displayed size condition on
the lower target is needed to obtain positive predecessors. -/
theorem Bridge.shift {d n a : ℕ} (b : Bridge 1 d n a) (P h k : ℕ) :
    ∃ r < 3 ^ (k + 2 + a), ∃ l l' : ℕ,
      ((l = k + 6 + n ∧ l' = k + 5 + n) ∨ (l = k + 5 + n ∧ l' = k + 6 + n)) ∧
      ∀ t : ℕ, let Y := P + 2 ^ h * (r + 3 ^ (k + 2 + a) * t)
      3 ^ (k + 2 + a) ≤ Y →
      ∃ x x' : ℕ, 0 < x ∧ 0 < x' ∧ Pair x x' l l' (k + 2 + a) Y (Y + d) ∧
        x * 3 ^ (k + 2 + a) ≤ 2 ^ l * Y ∧
        x' * 3 ^ (k + 2 + a) ≤ 2 ^ l' * (Y + d) := by
  obtain ⟨u, v, p⟩ := b
  obtain ⟨s, _, hs⟩ := align_trits u n (k + 2)
  obtain ⟨w, hw⟩ := hs 0
  let z := v + 3 ^ a * s
  have sample : ∃ x x' l l' : ℕ,
      ((l = k + 6 + n ∧ l' = k + 5 + n) ∨ (l = k + 5 + n ∧ l' = k + 6 + n)) ∧
      Pair x x' l l' (k + 2 + a) z (z + d) := by
    simp only [mul_zero, add_zero] at hw
    have q := gap_one hw
    rcases lift_block p s with f | f
    · exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, q.follow f⟩
    · exact ⟨_, _, _, _, Or.inr ⟨rfl, rfl⟩, q.swap.follow f⟩
  obtain ⟨x, x', l, l', hl, q⟩ := sample
  obtain ⟨r, hr, ha⟩ := prescribe P h (k + 2 + a) z
  refine ⟨r, hr, l, l', hl, fun t hY => ?_⟩
  have h := ha t
  obtain ⟨y, left⟩ := q.1.retarget h hY
  obtain ⟨y', right⟩ := q.2.retarget (h.add_right d) (by omega)
  have pos : 0 < 3 ^ (k + 2 + a) := by positivity
  obtain ⟨hy, by₁⟩ := left.bounds (by omega)
  obtain ⟨hy', by₂⟩ := right.bounds (by omega)
  exact ⟨y, y', hy, hy', ⟨left, right⟩, by₁, by₂⟩

/-- With no odd departures, a positive state cannot return after
a nonempty interval of halvings. -/
private theorem zero_return {y n : ℕ} (hy : 0 < y)
    (he : T₁^[n] y = y) (ho : oddCount y n = 0) : n = 0 := by
  have empty (m : ℕ) (hm : oddCount y m = 0) : numer y m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [oddCount_succ] at hm
      rw [numer_succ, ih (by omega), show T₁^[m] y % 2 = 0 by omega]
      simp
  have h := two_pow_mul_iterate y n
  rw [he, ho, empty n ho, pow_zero, one_mul, add_zero] at h
  by_contra hn
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n by omega)
  have := Nat.mul_le_mul_right y ht
  omega

/-- The state and odd count together determine the date on a positive orbit. -/
theorem Path.unique {x n m a y : ℕ} (hy : 0 < y)
    (p : Path x n a y) (q : Path x m a y) : n = m := by
  wlog h : n ≤ m generalizing n m
  · exact (this q p (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨he, ho⟩ := q
  rw [iterate_add', p.1] at he
  rw [oddCount_add, p.1, p.2] at ho
  have hd := zero_return hy he (by omega)
  omega

/-- The restored path matches the state and rank of P at date j. -/
def Contact (P v j r : ℕ) : Prop := Path v r (oddCount P j) (T₁^[j] P)

/-- The offset r - j is fixed across all restored contacts of v with P. -/
theorem Contact.offset {P v j r j' r' : ℕ} (hp : 0 < P)
    (p : Contact P v j r) (q : Contact P v j' r') (le : j' ≤ j) :
    r = r' + (j - j') := by
  have tail : Path (T₁^[j'] P) (j - j') (oddCount (T₁^[j'] P) (j - j'))
      (T₁^[j' + (j - j')] P) := ⟨(iterate_add' _ _ _).symm, rfl⟩
  have h := Path.follow q tail
  rw [← oddCount_add, Nat.add_sub_of_le le] at h
  exact Path.unique (iterate_T₁_pos hp j) p h

/-- At the current displacement the very same cut input reaches the
earlier target, including when the restored contacts came from different scales. -/
theorem Contact.earlier {P v j r j' r' h : ℕ} (hp : 0 < P)
    (p : Contact P v j r) (q : Contact P v j' r') (le : j' ≤ j) (hj : j ≤ h) (u : ℕ) :
    Path (v + 2 ^ (h + r - j) * u) r' (oddCount P j') (T₁^[j'] (P + 2 ^ h * u)) := by
  have off := p.offset hp q le
  have e : P + 2 ^ h * u = P + 2 ^ j' * (2 ^ (h - j') * u) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le.trans hj)]
  rw [e, iterate_add_two_pow_mul, show h + r - j = r' + (h - j') by omega,
    pow_add, mul_assoc]
  exact Path.lift q _

/-- If a witness first reaches the translated orbit at j, no earlier
date can have a restored contact for this v. The earlier arrival would
use the same witness and save exactly as many steps as the date difference. -/
theorem Contact.first {P v j r h u y m : ℕ} (hp : 0 < P)
    (p : Contact P v j r) (hj : j ≤ h)
    (cut : T₁^[m] y = v + 2 ^ (h + r - j) * u)
    (first : ∀ i < j, ∀ n, n + (j - i) ≤ m + r → T₁^[n] y ≠ T₁^[i] (P + 2 ^ h * u))
    {j' r' : ℕ} (q : Contact P v j' r') : j ≤ j' := by
  by_contra! lt
  have off := p.offset hp q lt.le
  apply first j' lt (m + r') (by omega)
  rw [iterate_add', cut]
  exact (p.earlier hp q lt.le hj u).1

/-- The scale, translation, witness, and time spent before the cut may
all depend on the occurrence. -/
def FirstContact (P v j r : ℕ) : Prop :=
  Contact P v j r ∧ ∃ h u y m : ℕ, j ≤ h ∧
    T₁^[m] y = v + 2 ^ (h + r - j) * u ∧
    ∀ i < j, ∀ n, n + (j - i) ≤ m + r → T₁^[n] y ≠ T₁^[i] (P + 2 ^ h * u)

/-- Across all scales a restored input has at most one first date
and one corresponding suffix length. -/
theorem FirstContact.unique {P v j r j' r' : ℕ} (hp : 0 < P)
    (p : FirstContact P v j r) (q : FirstContact P v j' r') :
    j = j' ∧ r = r' := by
  obtain ⟨p, _, _, _, _, hj, cut, first⟩ := p
  obtain ⟨q, _, _, _, _, hj', cut', first'⟩ := q
  have le := p.first hp hj cut first q
  have ge := q.first hp hj' cut' first' p
  have off := p.offset hp q ge
  omega

end Collatz.PeriodEleven.Reuse
