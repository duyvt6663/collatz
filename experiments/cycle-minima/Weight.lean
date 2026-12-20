import Mathlib.Data.Nat.Choose.Sum

/-! Bound a multinomial coefficient by retaining one term of each binomial sum. -/
namespace Hanson

private theorem oneTerm (n a s x y : ℕ) (h : n = a + s) :
    x ^ a * y ^ s * n.choose a ≤ (x + y) ^ n := by
  rw [add_pow]
  have ha : a ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm := Finset.single_le_sum
    (f := fun i => x ^ i * y ^ (n - i) * (n.choose i : ℕ))
    (fun _ _ => Nat.zero_le _) ha
  have hs : n - a = s := by omega
  simpa only [hs, Nat.cast_id] using hterm

/-- Keep track of the unused mass y and the remaining total denominator 1806. -/
private theorem prepend (n a s k x y : ℕ) (hn : n = a + s) (hx : k * x = 1806)
    {C R : ℕ} (tail : C * 1806 ^ s ≤ R * y ^ s) :
    (n.choose a * C) * 1806 ^ n ≤ (k ^ a * R) * (x + y) ^ n := by
  have hpow : 1806 ^ n = k ^ a * x ^ a * 1806 ^ s := by
    rw [← Nat.mul_pow, hx, ← Nat.pow_add, hn]
  calc
    _ = (n.choose a * k ^ a * x ^ a) * (C * 1806 ^ s) := by rw [hpow]; ac_rfl
    _ ≤ (n.choose a * k ^ a * x ^ a) * (R * y ^ s) := Nat.mul_le_mul_left _ tail
    _ = (k ^ a * R) * (x ^ a * y ^ s * n.choose a) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (oneTerm n a s x y hn)

theorem weight (n a b c d m : ℕ) (he : n = a + b + c + d + m) :
    n.choose a * (n-a).choose b * (n-a-b).choose c * (n-a-b-c).choose d ≤
    2^a * 3^b * 7^c * 43^d * 1806^m := by
  have last : 1 * 1806 ^ m ≤ 1806 ^ m * 1 ^ m := by simp
  have hd := prepend (n-a-b-c) d m 43 42 1 (by omega) (by decide) last
  have hc := prepend (n-a-b) c (n-a-b-c) 7 258 43 (by omega) (by decide) hd
  have hb := prepend (n-a) b (n-a-b) 3 602 301 (by omega) (by decide) hc
  have ha := prepend n a (n-a) 2 903 903 (by omega) (by decide) hb
  have hfinal := Nat.le_of_mul_le_mul_right ha (Nat.pow_pos (by decide))
  simpa only [Nat.mul_one, Nat.mul_assoc] using hfinal

end Hanson
