import Collatz.FourRise.Slice

namespace Collatz.FourRise.Slice

variable {p z j i r C s m : Nat}

theorem bindNat_eq (x : Nat) (k : Nat → Nat) : bindNat x k = k x := by
  unfold bindNat
  rw [show Nat.add 1 x = x+1 from Nat.add_comm 1 x]

theorem sh1 (n : Nat) : Nat.shiftLeft 1 n = 2^n := by
  change 1 <<< n = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

def PageAt (p z : Nat) (get : Nat → Nat) : Prop :=
  ∀ i j, j < 2^p → (get i).testBit j = z.testBit (i*2^p+j)

theorem page_at (p z : Nat) : PageAt p z (page p z) := by
  intro i j hj
  rw [page, sh1, sh1]
  change ((z >>> (i <<< p)) &&& (2^(2^p)-1)).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true, Nat.shiftLeft_eq]

theorem smaller_at {get : Nat → Nat} (h : PageAt (p+5) z get) :
    PageAt p z (smaller p get) := by
  intro i j hj
  rw [smaller, bindNat_eq, page_at _ _ _ _ hj]
  change (get (i >>> 5)).testBit ((i &&& (2^5-1))*2^p+j) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hm : i%2^5 < 2^5 := Nat.mod_lt _ (by decide)
  have hb : i%2^5 * 2^p + j < 2^(p+5) := by
    have hx := Nat.mul_le_mul_right (2^p) (show i%2^5+1 ≤ 2^5 from hm)
    rw [Nat.add_mul, Nat.one_mul] at hx
    rw [Nat.pow_add, Nat.mul_comm (2^p)]
    omega
  rw [h _ _ hb]
  congr 1
  rw [Nat.pow_add, Nat.mul_comm (2^p), ← Nat.mul_assoc, ← Nat.add_assoc,
    ← Nat.add_mul, Nat.mul_comm (i/2^5), Nat.div_add_mod]

theorem flag_eq (z i : Nat) : flag z i = 1 ↔ z.testBit i = true := by
  have pp : PageAt 11 z (smaller 11 (smaller 16 (page 21 z))) :=
    smaller_at (smaller_at (page_at 21 z))
  rw [flag, bindNat_eq]
  let get := smaller 11 (smaller 16 (page 21 z))
  change ((get (i >>> 11) >>> (i &&& (2^11-1))) &&& 1) = 1 ↔ _
  rw [Nat.and_one_is_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have hx := pp (i/2^11) (i%2^11) (Nat.mod_lt _ (by decide))
  rw [Nat.mul_comm, Nat.div_add_mod] at hx
  change _ ↔ z.testBit i = true
  rw [← hx, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]

private theorem shBit {x a b : Nat} (h : x.testBit a = true) :
    (x <<< b).testBit (a+b) = true := by
  rw [Nat.testBit_shiftLeft, decide_eq_true (show a+b ≥ b by omega),
      Nat.add_sub_cancel, Bool.true_and]
  exact h

theorem overlay_bit {zs : List Nat} {y a S mask : Nat} (hi : zs[i]? = some y)
    (hb : y.testBit a = true) :
    (overlay S mask r zs).testBit (a + ((S >>> (r-i)) &&& mask)) = true := by
  induction zs generalizing i r with
  | nil => simp at hi
  | cons t ts ih =>
    rw [overlay]
    change ((t <<< ((S >>> r) &&& mask)) ||| overlay S mask (r-1) ts).testBit
      (a + ((S >>> (r-i)) &&& mask)) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      left
      exact shBit hb
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      right
      rw [show r-(i+1) = r-1-i by omega]
      exact ih hi

private theorem fold_ring {x a : Nat} (hh : x.testBit a = true) (hp : 0 < m) (hu : a ≤ m+m) :
    ((x ||| ((x >>> m) ||| (x >>> (m+m)))) &&& (2^m-1)).testBit (a%m) = true := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true (Nat.mod_lt _ hp), Bool.and_true,
    Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.or_eq_true]
  rcases Nat.lt_or_ge a m with h|h
  · left
    rwa [Nat.mod_eq_of_lt h]
  · right
    rcases Nat.eq_or_lt_of_le hu with he|he
    · right
      subst a
      rw [Nat.add_mod_right, Nat.mod_self, Nat.add_zero]
      exact hh
    left
    rwa [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show a-m < m by omega),
      Nat.add_sub_of_le h]

theorem bitmap_bit {zs : List Nat} {y a S w u : Nat}
    (hi : zs[i]? = some y) (hb : y.testBit (a % 2^w) = true) (hu : u ≤ 2) :
    flag (bitmap S (2^w) r zs) ((a + (S >>> (r-i)) + u) % 2^w) = 1 := by
  let m := 2^w
  let z := overlay S (m-1) r zs
  let v := S >>> (r-i)
  let j := a%m + v%m
  have ho : z.testBit j = true := by
    have h := overlay_bit (r := r) (S := S) (mask := 2^w-1) hi hb
    rw [Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  let b := z ||| ((z <<< 1) ||| (z <<< 2))
  have hh : b.testBit (j+u) = true := by
    rw [show b = z ||| ((z <<< 1) ||| (z <<< 2)) from rfl, Nat.testBit_or, Nat.testBit_or,
      Bool.or_eq_true, Bool.or_eq_true]
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with h|h|h
    · subst u
      exact Or.inl ho
    · subst u
      exact Or.inr (Or.inl (shBit ho))
    · subst u
      exact Or.inr (Or.inr (shBit ho))
  have hp : 0 < m := Nat.pow_pos (by decide)
  have le : j+u ≤ m+m := by
    have h₁ := Nat.mod_lt a hp
    have h₂ := Nat.mod_lt v hp
    unfold j
    omega
  have he : (a+v+u)%m = (j+u)%m := by
    rw [← Nat.mod_add_mod, Nat.add_mod a v, Nat.mod_add_mod]
  rw [flag_eq]
  change (bitmap S m r zs).testBit ((a+v+u)%m) = true
  rw [bitmap, sh1, he]
  exact fold_ring hh hp le

end Collatz.FourRise.Slice
