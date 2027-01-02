import Collatz.PeriodElevenThreshold

/-!
# Synchronization by choosing a common binary extension

A free low bit can set either one of the two departure parities. At
unequal ranks we first decrease the rank difference. At equal ranks a
short excursion to a difference of one decreases the state distance.
Once the two orbits agree in both coordinates, every higher binary
extension preserves that agreement.
-/

namespace Collatz.PeriodEleven.Steer

open Collatz.Affine Collatz.Cycles

private def Can (x y a b : ℕ) : Prop :=
  ∃ n t : ℕ, t < 2 ^ n ∧
    T₁^[n] (x + 3 ^ a * t) = T₁^[n] (y + 3 ^ b * t) ∧
    a + oddCount (x + 3 ^ a * t) n = b + oddCount (y + 3 ^ b * t) n

private theorem flip {x y a b : ℕ} (h : Can x y a b) : Can y x b a := by
  obtain ⟨n, t, ht, e, r⟩ := h
  exact ⟨n, t, ht, e.symm, r.symm⟩

private theorem three_odd (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

private theorem bit (x a i : ℕ) (hi : i < 2) :
    ∃ u : ℕ, u < 2 ∧ (x + 3 ^ a * u) % 2 = i := by
  have h := three_odd a
  by_cases hx : x % 2 = i
  · exact ⟨0, by decide, by simpa using hx⟩
  · exact ⟨1, by decide, by rw [mul_one]; omega⟩

private theorem push (x a u v : ℕ) :
    (x + 3 ^ a * (u + 2 * v)) % 2 = (x + 3 ^ a * u) % 2 ∧
    T₁ (x + 3 ^ a * (u + 2 * v)) =
      T₁ (x + 3 ^ a * u) + 3 ^ (a + (x + 3 ^ a * u) % 2) * v := by
  rw [show x + 3 ^ a * (u + 2 * v) = x + 3 ^ a * u + 2 * (3 ^ a * v) by ring]
  refine ⟨by omega, ?_⟩
  have h := iterate_add_two_pow_mul (x + 3 ^ a * u) (3 ^ a * v) 1
  rw [pow_one, Function.iterate_one, oddCount_one] at h
  rw [h, pow_add]
  ring

private theorem step {x y a b u i j : ℕ} (hu : u < 2)
    (hx : (x + 3 ^ a * u) % 2 = i) (hy : (y + 3 ^ b * u) % 2 = j)
    (h : Can (T₁ (x + 3 ^ a * u)) (T₁ (y + 3 ^ b * u)) (a + i) (b + j)) :
    Can x y a b := by
  obtain ⟨n, v, hv, e, r⟩ := h
  obtain ⟨px, tx⟩ := push x a u v
  obtain ⟨py, ty⟩ := push y b u v
  rw [hx] at px tx
  rw [hy] at py ty
  refine ⟨n + 1, u + 2 * v, by rw [pow_succ]; omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tx, ty, e]
  · rw [oddCount_succ_left, oddCount_succ_left, tx, ty, px, py,
      ← Nat.add_assoc, ← Nat.add_assoc, r]

/-- At a gap of one and positive offset w, halving both inputs until
their parities differ gives equal ranks at a distance below w / 2. -/
private theorem gap_one (w x y b : ℕ) (hw : 0 < w) (he : x = 3 * y + w)
    (h : ∀ r : ℕ, 2 * r < w → ∀ v : ℕ, Can (v + r) v (b + 1) (b + 1)) :
    Can x y (b + 1) b := by
  induction w using Nat.strong_induction_on generalizing x y with
  | h w ih =>
    obtain ⟨u, hu, hx⟩ := bit x (b + 1) 0 (by decide)
    let X := x + 3 ^ (b + 1) * u
    let Y := y + 3 ^ b * u
    have hX : X % 2 = 0 := hx
    have hxy : X = 3 * Y + w := by
      dsimp [X, Y]
      rw [he, pow_succ]
      ring
    rcases Nat.mod_two_eq_zero_or_one Y with hy | hy
    · refine step hu hx (show (y + 3 ^ b * u) % 2 = 0 from hy) ?_
      change Can (T₁ X) (T₁ Y) (b + 1) b
      rw [T₁_even hX, T₁_even hy]
      apply ih (w / 2) (by omega) _ _ (by omega) (by omega)
      intro r hr
      exact h r (by omega)
    · refine step hu hx (show (y + 3 ^ b * u) % 2 = 1 from hy) ?_
      change Can (T₁ X) (T₁ Y) (b + 1) (b + 1)
      rw [T₁_even hX, T₁_odd hy]
      rw [show X / 2 = (3 * Y + 1) / 2 + w / 2 by omega]
      exact h (w / 2) (by omega) _

private theorem equal_ranks (w y b : ℕ) : Can (y + w) y b b := by
  induction w using Nat.strong_induction_on generalizing y b with
  | h w ih =>
    by_cases hw : w = 0
    · subst w
      exact ⟨0, 0, by decide, rfl, rfl⟩
    obtain ⟨u, hu, hy⟩ := bit y b 0 (by decide)
    let X := y + w + 3 ^ b * u
    let Y := y + 3 ^ b * u
    have hY : Y % 2 = 0 := hy
    have hxy : X = Y + w := by dsimp [X, Y]; omega
    rcases Nat.mod_two_eq_zero_or_one X with hx | hx
    · refine step hu (show (y + w + 3 ^ b * u) % 2 = 0 from hx) hy ?_
      change Can (T₁ X) (T₁ Y) b b
      rw [T₁_even hx, T₁_even hY, show X / 2 = Y / 2 + w / 2 by omega]
      exact ih (w / 2) (by omega) _ _
    · refine step hu (show (y + w + 3 ^ b * u) % 2 = 1 from hx) hy ?_
      change Can (T₁ X) (T₁ Y) (b + 1) b
      rw [T₁_odd hx, T₁_even hY]
      apply gap_one ((3 * w + 1) / 2) _ _ _ (by omega) (by omega)
      intro r hr v
      exact ih r (by omega) v (b + 1)

private def distance (x y : ℕ) : ℕ := x - y + (y - x)

/-- Nonzero scaled distance. Choose the first input even. Either the
rank gap drops, or the scaled distance is cut in half. -/
private theorem reduce (d : ℕ) (h : ∀ x y b : ℕ, Can x y (b + d) b)
    (m x y b : ℕ) (hm : 0 < m) (he : distance x (3 ^ (d + 1) * y) = m) :
    Can x y (b + (d + 1)) b := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    obtain ⟨u, hu, hx⟩ := bit x (b + (d + 1)) 0 (by decide)
    let X := x + 3 ^ (b + (d + 1)) * u
    let Y := y + 3 ^ b * u
    have hX : X % 2 = 0 := hx
    rcases Nat.mod_two_eq_zero_or_one Y with hy | hy
    · refine step hu hx (show (y + 3 ^ b * u) % 2 = 0 from hy) ?_
      change Can (T₁ X) (T₁ Y) (b + (d + 1)) b
      rw [T₁_even hX, T₁_even hy]
      have scale : 3 ^ (d + 1) * Y =
          3 ^ (d + 1) * y + 3 ^ (b + (d + 1)) * u := by
        dsimp [Y]
        rw [pow_add]
        ring
      have dist : distance X (3 ^ (d + 1) * Y) = m := by
        rw [scale]
        dsimp [X]
        unfold distance at he ⊢
        omega
      have half : 3 ^ (d + 1) * Y = 2 * (3 ^ (d + 1) * (Y / 2)) := by
        calc
          _ = 3 ^ (d + 1) * (2 * (Y / 2)) := congrArg _ (by omega : Y = 2 * (Y / 2))
          _ = _ := by ring
      rw [half] at dist
      have eq : 2 * distance (X / 2) (3 ^ (d + 1) * (Y / 2)) = m := by
        unfold distance at dist ⊢
        omega
      exact ih _ (by omega) _ _ (by omega) rfl
    · refine step hu hx (show (y + 3 ^ b * u) % 2 = 1 from hy) ?_
      rw [show b + (d + 1) + 0 = b + 1 + d by omega]
      exact h _ _ _

private theorem positive_gap (d x y b : ℕ) : Can x y (b + d) b := by
  induction d generalizing x y b with
  | zero =>
    rcases le_total y x with h | h
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact equal_ranks w y b
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact flip (equal_ranks w x b)
  | succ d ih =>
    by_cases he : x = 3 ^ (d + 1) * y
    · obtain ⟨u, hu, hy⟩ := bit y b 1 (by decide)
      let X := x + 3 ^ (b + (d + 1)) * u
      let Y := y + 3 ^ b * u
      have hY : Y % 2 = 1 := hy
      have scale : X = 3 ^ (d + 1) * Y := by
        dsimp [X, Y]
        rw [he, pow_add]
        ring
      have hx : X % 2 = 1 := by rw [scale, Nat.mul_mod, three_odd, hY]
      refine step hu (show (x + 3 ^ (b + (d + 1)) * u) % 2 = 1 from hx) hy ?_
      change Can (T₁ X) (T₁ Y) (b + (d + 1) + 1) (b + 1)
      rw [show b + (d + 1) + 1 = b + 1 + (d + 1) by omega]
      have tx : 2 * T₁ X = 3 * X + 1 := by rw [T₁_odd hx]; omega
      have ty : 2 * T₁ Y = 3 * Y + 1 := by rw [T₁_odd hY]; omega
      have hs : 2 * (3 ^ (d + 1) * T₁ Y) = 3 * X + 3 ^ (d + 1) := by
        calc
          _ = 3 ^ (d + 1) * (2 * T₁ Y) := by ring
          _ = _ := by rw [ty, scale]; ring
      have gt : 1 < 3 ^ (d + 1) := by
        have : 0 < 3 ^ d := by positivity
        rw [pow_succ]
        omega
      exact reduce d ih _ _ _ _ (by unfold distance; omega) rfl
    · exact reduce d ih _ _ _ _ (by unfold distance; omega) rfl

/-- A common choice of the next n bits makes the states and the accumulated
ranks agree. The two initial ranks are arbitrary. -/
theorem synchronize_bounded (x y a b : ℕ) :
    ∃ n t : ℕ, t < 2 ^ n ∧
      T₁^[n] (x + 3 ^ a * t) = T₁^[n] (y + 3 ^ b * t) ∧
      a + oddCount (x + 3 ^ a * t) n = b + oddCount (y + 3 ^ b * t) n := by
  rcases le_total b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact positive_gap d x y b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact flip (positive_gap d y x a)

theorem synchronize (x y a b : ℕ) :
    ∃ n t : ℕ, T₁^[n] (x + 3 ^ a * t) = T₁^[n] (y + 3 ^ b * t) ∧
      a + oddCount (x + 3 ^ a * t) n = b + oddCount (y + 3 ^ b * t) n := by
  obtain ⟨n, t, _, h⟩ := synchronize_bounded x y a b
  exact ⟨n, t, h⟩

private theorem count_lift (p J t : ℕ) :
    oddCount (p + 2 ^ J * t) J = oddCount p J := by
  have h : p + 2 ^ J * t ≡ p [MOD 2 ^ J] := by
    unfold Nat.ModEq
    simp
  exact oddCount_eq_of_modEq h

/-- Starting with two arbitrary finite paths, append the same binary
digits at their respective starting precisions. The prescribed difference
in ages is retained throughout the resulting binary progression. -/
theorem synchronize_lifts_bounded (p v J R : ℕ) :
    ∃ n t : ℕ, t < 2 ^ n ∧ ∀ u : ℕ,
      T₁^[J + n] (p + 2 ^ J * (t + 2 ^ n * u)) =
        T₁^[R + n] (v + 2 ^ R * (t + 2 ^ n * u)) ∧
      oddCount (p + 2 ^ J * (t + 2 ^ n * u)) (J + n) =
        oddCount (v + 2 ^ R * (t + 2 ^ n * u)) (R + n) := by
  obtain ⟨n, t, ht, he, ha⟩ := synchronize_bounded (T₁^[J] p) (T₁^[R] v)
    (oddCount p J) (oddCount v R)
  have state : T₁^[J + n] (p + 2 ^ J * t) = T₁^[R + n] (v + 2 ^ R * t) := by
    rw [iterate_add', iterate_add', iterate_add_two_pow_mul, iterate_add_two_pow_mul]
    exact he
  have rank : oddCount (p + 2 ^ J * t) (J + n) = oddCount (v + 2 ^ R * t) (R + n) := by
    rw [oddCount_add, oddCount_add, count_lift, count_lift,
      iterate_add_two_pow_mul, iterate_add_two_pow_mul]
    exact ha
  refine ⟨n, t, ht, ?_⟩
  intro u
  have lift (x k : ℕ) :
      x + 2 ^ k * (t + 2 ^ n * u) = x + 2 ^ k * t + 2 ^ (k + n) * u := by
    rw [pow_add]
    ring
  rw [lift p J, lift v R, iterate_add_two_pow_mul, iterate_add_two_pow_mul,
    count_lift, count_lift, state, rank]
  exact ⟨rfl, rfl⟩

theorem synchronize_lifts (p v J R : ℕ) :
    ∃ n t : ℕ, ∀ u : ℕ,
      T₁^[J + n] (p + 2 ^ J * (t + 2 ^ n * u)) =
        T₁^[R + n] (v + 2 ^ R * (t + 2 ^ n * u)) ∧
      oddCount (p + 2 ^ J * (t + 2 ^ n * u)) (J + n) =
        oddCount (v + 2 ^ R * (t + 2 ^ n * u)) (R + n) := by
  obtain ⟨n, t, _, h⟩ := synchronize_lifts_bounded p v J R
  exact ⟨n, t, h⟩

end Collatz.PeriodEleven.Steer
