import Collatz.FourRise.Six

/-!
# Bounding the third valley for the seven-rise calculation

Retain at most four even steps from the first two falls and one from
the third. Each extra retained step allows two further odd steps
over the range of the finite comparison below.
-/
namespace Collatz.FourRise.Seven

private theorem carry {x y a l i : ℕ} (b : Block x y a l) (hi : i ≤ l) (r : ℕ) :
    2^a * (2^i * (y+r)) ≤ 3^a * (x+1+2^i*r) := by
  rw [Nat.mul_add (2^i), Nat.mul_add (2^a), Nat.mul_add (3^a), b.link]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.mul_le_mul_right y
      (Nat.pow_le_pow_right (n := 2) (by decide) hi)) (Nat.le_add_left _ _)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) a)

set_option maxHeartbeats 0 in
theorem afterThree {x y z w a l c d e h : ℕ} (hx : x < 2^30)
    (b : Block x y a l) (b' : Block y z c d) (b'' : Block z w e h)
    (hs : a+c+e ≤ 14 + 2 * min (l+d) 4) : w < 2^38 := by
  let i := min l 3
  let j := min d (4-i)
  have hij : i+j = min (l+d) 4 := by
    have hd := b'.down
    unfold j i
    omega
  have hi : 2^i ≤ 8 := Nat.pow_le_pow_right (n := 2) (by decide)
    (show i ≤ 3 from Nat.min_le_right _ _)
  have ht : 2^(i+j) ≤ 16 :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show i+j ≤ 4 by omega)
  have hx' : x+1+2^i*(1+2^j) ≤ 2^30+24 := by
    rw [Nat.mul_add, Nat.mul_one, ← pow_add]
    omega
  have h₁ := carry b (show i ≤ l from Nat.min_le_left _ _) (1+2^j)
  have h₂ : 2^c * (2^j * (z+1)) ≤ 3^c * (y+(1+2^j)) := by
    simpa only [Nat.mul_one, Nat.add_assoc] using
      carry b' (show j ≤ d from Nat.min_le_left _ _) 1
  have h₃ : 2^e * (2*w) ≤ 3^e * (z+1) := by
    simpa only [Nat.mul_zero, Nat.add_zero, pow_one] using
      carry b'' (show 1 ≤ h from b''.down) 0
  have numeric : ∀ D : Fin 5, ∀ s : Fin 23, s.val ≤ 14 + 2 * D.val →
      3^s.val * (2^30+24) < 2^s.val * 2^(D.val+1) * 2^38 := by decide +kernel
  suffices hu : 2^(a+c+e)*2^(i+j+1)*w < 2^(a+c+e)*2^(i+j+1)*2^38 from
    Nat.lt_of_mul_lt_mul_left hu
  calc
    2^(a+c+e)*2^(i+j+1)*w = 2^a * (2^i * (2^c * (2^j * (2^e * (2*w))))) := by
      simp only [pow_add, pow_one]
      ring
    _ ≤ 2^a * (2^i * (2^c * (2^j * (3^e * (z+1))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ h₃)))
    _ = 3^e * (2^a * (2^i * (2^c * (2^j * (z+1))))) := by ring
    _ ≤ 3^e * (2^a * (2^i * (3^c * (y+(1+2^j))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂))
    _ = 3^e * (3^c * (2^a * (2^i * (y+(1+2^j))))) := by ring
    _ ≤ 3^e * (3^c * (3^a * (x+1+2^i*(1+2^j)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)
    _ = 3^(a+c+e) * (x+1+2^i*(1+2^j)) := by rw [pow_add, pow_add]; ring
    _ ≤ 3^(a+c+e) * (2^30+24) := Nat.mul_le_mul_left _ hx'
    _ < 2^(a+c+e)*2^(i+j+1)*2^38 :=
      numeric ⟨i+j, by omega⟩ ⟨a+c+e, by omega⟩ (by change a+c+e ≤ 14 + 2*(i+j); omega)

end Collatz.FourRise.Seven
