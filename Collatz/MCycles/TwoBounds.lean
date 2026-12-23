import Collatz.MCycles.Leg
import Collatz.MCycles.SmallTwo
import Collatz.MCycles.ShortTwo
import Collatz.MCycles.LongTwo

/-! The two minima can be arbitrarily far apart. Starting with the smaller m,
    the shifted value of the other minimum is at most (m+1)^2. This is enough
    to control the *sum* of the two lengths of ascent. -/

namespace TwoRise
open Collatz
variable {m n a b c e : ℕ}

/-- The forward direction suffices for this growth estimate. -/
theorem bound_odd_count (A : Leg m n a b) (B : Leg n m c e) :
    2^((a+c)/3) ≤ m+1 := by
  apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
  calc
    ((2:ℕ)^((a+c)/3))^3 ≤ 2^(a+c) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (m+1)*(n+1) := by rw [pow_add]; exact Nat.mul_le_mul A.shift B.shift
    _ ≤ (m+1)*(m+1)^2 := Nat.mul_le_mul_left _ A.growth
    _ = (m+1)^3 := by ring

private theorem prod_lt {x y z w : ℕ} (hx : 0 < x) (h : x < y) (g : z < w) :
    x*z < y*w :=
  (Nat.mul_lt_mul_of_pos_left g hx).trans_le (Nat.mul_le_mul_right _ h.le)

theorem bracket (A : Leg m n a b) (B : Leg n m c e) :
    3^(a+c) < 2^(a+b+(c+e)) ∧
    2^(a+b+(c+e))*(m*n) < 3^(a+c)*((m+1)*(n+1)) := by
  have hm := A.pos
  have hn := B.pos
  obtain ⟨ha,hb⟩ := A.interval
  obtain ⟨hc,he⟩ := B.interval
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := m*n)
    calc
      _ = (3^a*m)*(3^c*n) := by rw [pow_add]; ring
      _ < (2^(a+b)*n)*(2^(c+e)*m) := prod_lt (by positivity) ha hc
      _ = _ := by rw [pow_add 2 (a+b)]; ring
  · calc
      _ = (2^(a+b)*n)*(2^(c+e)*m) := by rw [pow_add 2 (a+b)]; ring
      _ < (3^a*(m+1))*(3^c*(n+1)) := prod_lt (by positivity) hb he
      _ = _ := by rw [pow_add]; ring

/-- Multiplying the two exact segment inequalities and cancelling the larger
    minimum n costs only the factor three. -/
theorem close_gap (A : Leg m n a b) (B : Leg n m c e) (hmn : m ≤ n) :
    (2^(a+b+(c+e)) - 3^(a+c))*m < 3*3^(a+c) := by
  obtain ⟨hgap,h⟩ := bracket A B
  have hn := B.pos
  have hmn' : m+n+1 ≤ 3*n := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  rw [Nat.mul_assoc, Nat.sub_mul]
  apply (Nat.sub_lt_iff_lt_add (Nat.mul_le_mul_right (m*n) hgap.le)).mpr
  refine h.trans_le ?_
  calc
    _ = 3^(a+c)*(m+n+1) + 3^(a+c)*(m*n) := by ring
    _ ≤ 3^(a+c)*(3*n) + 3^(a+c)*(m*n) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hmn') _
    _ = _ := by ring

private theorem length_bound (k d m : ℕ) (hm : 3 ≤ m) (h : (2^d-3^k)*m < 3*3^k) :
    d ≤ 2*k := by
  have hm' := (Nat.mul_le_mul_left (2^d-3^k) hm).trans_lt h
  rw [Nat.mul_comm _ 3] at hm'
  have h₁ : 2^d-3^k < 3^k := Nat.lt_of_mul_lt_mul_left hm'
  have h₂ : 2^d < 2 * 3^k := by omega
  have h₃ : 2^d < 2^(2*k+1) := by
    rw [pow_succ', pow_mul]
    exact h₂.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) k))
  by_contra! hbad
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hbad)) h₃

private theorem ordered (A : Leg m n a b) (B : Leg n m c e) (hmn : m ≤ n) :
    m = 1 := by
  have ha := A.up
  have hc := B.up
  by_cases hs : m < 80
  · have hr : T₁^[c+e+(a+b)] m = m := by
      rw [Function.iterate_add_apply, A.arrival, B.arrival]
    exact small_return m _ A.pos hs (by omega) A.first hr
  have hmin := bound_odd_count A B
  have hgap := (bracket A B).1
  have hclose := close_gap A B hmn
  exfalso
  by_cases hk : a+c < 4500
  · exact (not_lt_of_ge hclose.le) (short (a+c) _ m (by omega) hk hgap (by omega) hmin)
  · have hd := length_bound _ _ _ (by omega : 3 ≤ m) hclose
    exact long_impossible m (a+c) _ A.pos (by omega) (by omega) hd hmin hgap hclose

/-- Two successive rises and falls can close only by tracing 1 → 2 → 1 twice.
    Neither the starting minimum nor the period is assumed primitive. -/
theorem two_legs (A : Leg m n a b) (B : Leg n m c e) :
    m = 1 ∧ n = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1 := by
  have hm : m = 1 := by
    rcases le_total m n with h | h
    · exact ordered A B h
    · exact (B.from_one (ordered B A h)).1
  obtain ⟨hn,ha,hb⟩ := A.from_one hm
  exact ⟨hm,hn,ha,hb,(B.from_one hn).2⟩

end TwoRise
