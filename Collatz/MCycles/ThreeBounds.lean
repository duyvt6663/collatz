import Collatz.MCycles.Leg
import Collatz.MCycles.SmallThree
import Collatz.MCycles.ShortThree
import Collatz.MCycles.LongThree

/-! Controlling all three rises by the first minimum, then using the
    least minimum to compare the two full-period multipliers. -/
namespace ThreeRise
open Collatz TwoRise
variable {m n r a b c d e f : ℕ}

/-- No comparison between the three lengths of ascent is needed. -/
theorem height (A : Leg m n a b) (B : Leg n r c d) (C : Leg r m e f) :
    2^(a+c+e) ≤ (m+1)^7 := by
  have hr : r+1 ≤ ((m+1)^2)^2 :=
    B.growth.trans (Nat.pow_le_pow_left A.growth _)
  calc
    (2:ℕ)^(a+c+e) ≤ (m+1)*(n+1)*(r+1) := by
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul A.shift B.shift) C.shift
    _ ≤ (m+1)*(m+1)^2*((m+1)^2)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ A.growth) hr
    _ = (m+1)^7 := by ring

theorem odd_bound (A : Leg m n a b) (B : Leg n r c d) (C : Leg r m e f) :
    2^((a+c+e)/7) ≤ m+1 := by
  apply (Nat.pow_le_pow_iff_left (n := 7) (by decide)).mp
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (height A B C)

private theorem prod_lt {x y z w : ℕ} (hx : 0 < x) (h : x < y) (g : z < w) :
    x*z < y*w :=
  (Nat.mul_lt_mul_of_pos_left g hx).trans_le (Nat.mul_le_mul_right _ h.le)

theorem bracket (A : Leg m n a b) (B : Leg n r c d) (C : Leg r m e f) :
    3^(a+c+e) < 2^(a+b+(c+d)+(e+f)) ∧
    2^(a+b+(c+d)+(e+f)) * (m*(n*r)) < 3^(a+c+e)*((m+1)*(n+1)*(r+1)) := by
  have hm := A.pos
  have hn := B.pos
  have hr := C.pos
  obtain ⟨ha,hb⟩ := A.interval
  obtain ⟨hc,hd⟩ := B.interval
  obtain ⟨he,hf⟩ := C.interval
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := m*(n*r))
    calc
      _ = (3^a*m)*(3^c*n)*(3^e*r) := by rw [pow_add, pow_add]; ring
      _ < (2^(a+b)*n)*(2^(c+d)*r)*(2^(e+f)*m) :=
        prod_lt (by positivity) (prod_lt (by positivity) ha hc) he
      _ = _ := by rw [pow_add 2 (a+b+(c+d)), pow_add 2 (a+b)]; ring
  · calc
      _ = (2^(a+b)*n)*(2^(c+d)*r)*(2^(e+f)*m) := by
        rw [pow_add 2 (a+b+(c+d)), pow_add 2 (a+b)]
        ring
      _ < (3^a*(m+1))*(3^c*(n+1))*(3^e*(r+1)) :=
        prod_lt (by positivity) (prod_lt (by positivity) hb hd) hf
      _ = _ := by rw [pow_add, pow_add]; ring

/-- Once the least minimum is at least four, the three linear terms
    and the constant in the product fit inside n*r. -/
theorem product_error (hm : 4 ≤ m) (hn : m ≤ n) (hr : m ≤ r) :
    (m+1)*(n+1)*(r+1) ≤ 4*(n*r) + m*(n*r) := by
  have h₁ : m*n ≤ n*r := (Nat.mul_comm m n).le.trans (Nat.mul_le_mul_left n hr)
  have h₂ := Nat.mul_le_mul_right r hn
  have h₃ : 4*n ≤ n*r := (Nat.mul_comm 4 n).le.trans (Nat.mul_le_mul_left n (hm.trans hr))
  have h₄ : 4*r ≤ n*r := Nat.mul_le_mul_right r (hm.trans hn)
  have tail : m+n+r+1 ≤ n*r := by omega
  calc
    _ = m*n + m*r + n*r + (m+n+r+1) + m*(n*r) := by ring
    _ ≤ _ := by omega

theorem close_gap (A : Leg m n a b) (B : Leg n r c d) (C : Leg r m e f)
    (hm : 4 ≤ m) (hn : m ≤ n) (hr : m ≤ r) :
    (2^(a+b+(c+d)+(e+f)) - 3^(a+c+e))*m < 4*3^(a+c+e) := by
  obtain ⟨hgap,h⟩ := bracket A B C
  apply Nat.lt_of_mul_lt_mul_right (a := n*r)
  rw [Nat.mul_assoc, Nat.sub_mul]
  apply (Nat.sub_lt_iff_lt_add (Nat.mul_le_mul_right (m*(n*r)) hgap.le)).mpr
  refine h.trans_le ?_
  calc
    _ ≤ 3^(a+c+e) * (4*(n*r) + m*(n*r)) :=
      Nat.mul_le_mul_left _ (product_error hm hn hr)
    _ = _ := by ring

private theorem length_bound (k D m : ℕ) (hm : 4 ≤ m) (h : (2^D-3^k)*m < 4*3^k) :
    D ≤ 2*k := by
  have hv := (Nat.mul_le_mul_left (2^D-3^k) hm).trans_lt h
  rw [Nat.mul_comm _ 4] at hv
  have h₁ : 2^D-3^k < 3^k := Nat.lt_of_mul_lt_mul_left hv
  have h₂ : 2^D < 2 * 3^k := by omega
  have h₃ : 2^D < 2^(2*k+1) := by
    rw [pow_succ', pow_mul]
    exact h₂.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) k))
  by_contra! hbad
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hbad)) h₃

private theorem ordered (A : Leg m n a b) (B : Leg n r c d) (C : Leg r m e f)
    (hn : m ≤ n) (hr : m ≤ r) : m = 1 := by
  have ha := A.up
  have hc := B.up
  have he := C.up
  by_cases hs : m < 350
  · have hret : T₁^[e+f+(c+d+(a+b))] m = m := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply T₁ (c+d),
          A.arrival, B.arrival, C.arrival]
    exact small_return m _ A.pos hs (by omega) A.first hret
  have hmin := odd_bound A B C
  have hgap := (bracket A B C).1
  have hclose := close_gap A B C (by omega) hn hr
  exfalso
  by_cases hk : a+c+e < 10500
  · exact (not_lt_of_ge hclose.le) (short (a+c+e) _ m (by omega) hk hgap (by omega) hmin)
  · have hd := length_bound _ _ _ (by omega : 4 ≤ m) hclose
    exact long_impossible m (a+c+e) _ A.pos (by omega) (by omega) hd hmin hgap hclose

/-- Primitive or not, the only closed three-leg walk consists of three
    traversals of the trivial loop. -/
theorem three_legs (A : Leg m n a b) (B : Leg n r c d) (C : Leg r m e f) :
    m = 1 ∧ n = 1 ∧ r = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by
  have hm : m = 1 := by
    rcases (show (m ≤ n ∧ m ≤ r) ∨ (n ≤ r ∧ n ≤ m) ∨ (r ≤ m ∧ r ≤ n) by omega) with
      ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ordered A B C h₁ h₂
    · exact (C.from_one (B.from_one (ordered B C A h₁ h₂)).1).1
    · exact (C.from_one (ordered C A B h₁ h₂)).1
  obtain ⟨hn,ha,hb⟩ := A.from_one hm
  obtain ⟨hr,hc,hd⟩ := B.from_one hn
  exact ⟨hm,hn,hr,ha,hb,hc,hd,(C.from_one hr).2⟩

end ThreeRise
