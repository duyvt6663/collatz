import Relaunch.MinimumRecord

/-!
Two successive score minima, the cost of the intervening word,
and the effect of jumping to a first nonpositive prefix.
-/
namespace Collatz.RestartStudy.IncomingWindow
open ShortReversal RankFloor MinimumRecord

/-- At a visit between a prefix minimum and the final minimum, the
excess on the left fits into the deficit on the right. -/
theorem budget {c e x l j t h H : Nat} (left : LastCut c e x j l)
    (right : LastCut c e x H H) (a : l+t=j) (b : j+h=H) :
    c*t ≤ e*odd t (run l x) ∧
    e*odd t (run l x) + e*odd h (run j x) ≤ c*t+c*h := by
  constructor
  · by_cases hz : t = 0
    · simp [hz]
    exact Nat.le_of_lt (left.following t (by omega) (by omega))
  · have r := right.suffix l (t+h) (by omega)
    rw [odd_add, ←run_add, a, Nat.mul_add, Nat.mul_add] at r
    exact r

/-- All previous departures satisfy the upper budget, even if one
does not start the segment at the prefix minimum. -/
theorem earlier {c e x i j t h H : Nat} (right : LastCut c e x H H)
    (a : i+t=j) (b : j+h=H) :
    e*odd t (run i x) + e*odd h (run j x) ≤ c*t+c*h := by
  have r := right.suffix i (t+h) (by omega)
  rw [odd_add, ←run_add, a, Nat.mul_add, Nat.mul_add] at r
  exact r

/-- Express a multiplier with a nonnegative score using the even
count and the integral surplus. The equality is cross-multiplied. -/
theorem multiplier {c e t k s a : Nat} (len : t = k+s)
    (score : e*k = c*t+a) :
    (3^k)^(e-c) * (2^a*(2^e)^s) =
      (2^t)^(e-c) * (3^a*(3^c)^s) := by
  have A : k*(e-c) = a+c*s := by
    rw [Nat.mul_comm, Nat.sub_mul]
    rw [len, Nat.mul_add] at score
    omega
  have B : t*(e-c) = a+e*s := by
    rw [Nat.mul_comm, Nat.sub_mul]
    have ht : e*t = e*k+e*s := by rw [len, Nat.mul_add]
    omega
  rw [←Nat.pow_mul, A, ←Nat.pow_mul 2, ←Nat.pow_add, ←Nat.pow_mul 2,
      ←Nat.pow_mul 3, ←Nat.pow_add, B, Nat.mul_comm]

/-- A jump takes the first date with nonpositive score. -/
def FirstLow (c e x n : Nat) : Prop :=
  0 < n ∧ e*odd n x ≤ c*n ∧ ∀ i, 0 < i → i < n → c*i < e*odd i x

theorem FirstLow.last {c e x n : Nat} (h : FirstLow c e x n) :
    LastCut c e x n n := by
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact Nat.le_refl _
    have lo := h.2.1
    by_cases zero : i = 0
    · simp [zero,odd,lo]
    have a := h.2.2 i (by omega) hi
    omega
  · intro i hi hle
    omega

/-- No interior point can pass a test whose deadline still reaches
the end of this jump. -/
theorem FirstLow.noSkip {c e x n i : Nat} (h : FirstLow c e x n)
    (before : i < n) (R : Nat → Nat) (fits : n ≤ i+R (run i x)) :
    ∃ j, 0 < j ∧ j ≤ R (run i x) ∧ e*odd j (run i x) ≤ c*j :=
  ⟨n-i, by omega, by omega, h.last.suffix i (n-i) (by omega)⟩

/-- Concatenating completed jumps preserves every suffix inequality. -/
theorem combine {c e x m n : Nat} (left : LastCut c e x m m)
    (right : LastCut c e (run m x) n n) : LastCut c e x (m+n) (m+n) := by
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro i hi
    by_cases low : i ≤ m
    · have a := left.2.1 i low
      have b := right.2.1 0 (Nat.zero_le _)
      rw [odd] at b
      rw [odd_add, Nat.mul_add, Nat.mul_add]
      omega
    · have a := right.2.1 (i-m) (by omega)
      have eq : odd i x = odd m x + odd (i-m) (run m x) := by
        rw [←odd_add, show m+(i-m)=i by omega]
      rw [eq, odd_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have b : c*i = c*m+c*(i-m) := by
        rw [←Nat.mul_add, show m+(i-m)=i by omega]
      omega
  · intro i hi hle
    omega

/-- R(x) is the floor of (A/B) log₂(x). -/
def window (A B x : Nat) := (x^A).log2 / B

/-- On a high prefix the window loses at most the elapsed time. -/
theorem remaining {A B c e i x : Nat} (bp : 0 < B) (ep : e ≠ 0)
    (gap : 2^(B*e)*3^(c*A) ≥ 2^(A*e)) (xp : 0 < x)
    (high : c*i ≤ e*odd i x) :
    window A B x ≤ i+window A B (run i x) := by
  have factor : 2^(i*A) ≤ 2^(i*B)*3^(odd i x*A) := by
    apply (Nat.pow_le_pow_iff_left ep).mp
    have q := Nat.pow_le_pow_left gap i
    rw [Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul, ←Nat.pow_mul] at q
    rw [Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul, ←Nat.pow_mul]
    rw [show i*A*e = A*e*i by ac_rfl, show i*B*e = B*e*i by ac_rfl]
    refine Nat.le_trans q (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
    rw [show c*A*i = c*i*A by ac_rfl, show odd i x*A*e = e*odd i x*A by ac_rfl]
    exact Nat.mul_le_mul_right _ high
  have bound : x^A ≤ 2^(i*B)*(run i x)^A := by
    have h := Nat.pow_le_pow_left (odd_lower i x) A
    rw [Nat.mul_pow, Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul] at h
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n:=i*A))
    refine Nat.le_trans (Nat.mul_le_mul_right _ factor) ?_
    rw [Nat.mul_assoc, Nat.mul_left_comm (2^(i*A))]
    exact Nat.mul_le_mul_left _ h
  have r := Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos xp))) bound
  have t := Nat.lt_of_le_of_lt r
    (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide)))
  rw [←Nat.pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at t
  unfold window
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul bp, Nat.succ_mul, Nat.add_mul]
  have d := Nat.mod_add_div ((run i x)^A).log2 B
  have m := Nat.mod_lt ((run i x)^A).log2 bp
  rw [Nat.mul_comm B] at d
  omega

theorem skip_impossible {A B c e n i x : Nat} (bp : 0 < B) (ep : e ≠ 0)
    (gap : 2^(B*e)*3^(c*A) ≥ 2^(A*e)) (xp : 0 < x)
    (low : FirstLow c e x n) (fits : n ≤ window A B x) (before : i < n) :
    ∃ j, 0 < j ∧ j ≤ window A B (run i x) ∧ e*odd j (run i x) ≤ c*j := by
  apply low.noSkip before
  apply Nat.le_trans fits
  apply remaining bp ep gap xp
  by_cases zero : i = 0
  · simp [zero]
  exact Nat.le_of_lt (low.2.2 i (by omega) before)

/-- On cumulative reverse gap totals g, a residual prefix can be
identified from its strict lower bounds on all final parts and the
forced score drop to its right. -/
def Residual (c e : Nat) (g : Nat → Nat) (n l : Nat) : Prop :=
  l ≤ n ∧
  (∀ i, i < l → c*g l + e*i < c*g i + e*l + (e-c)) ∧
  (∀ j, l < j → j ≤ n → c*g l + e*j + (e-c) ≤ c*g j + e*l)

theorem unique {c e n l r : Nat} {g : Nat → Nat}
    (a : Residual c e g n l) (b : Residual c e g n r) : l = r := by
  rcases Nat.lt_trichotomy l r with h | h | h
  · have u := a.2.2 r h b.1
    have v := b.2.1 l h
    omega
  · exact h
  · have u := b.2.2 l h a.1
    have v := a.2.1 r h
    omega

/-- Remove the final unit gap from a high word. Substitute a
sufficiently long gap and follow by low prefixes. -/
theorem replace_last {c e n l b : Nat} {g : Nat → Nat} (le : c ≤ e)
    (fits : l < n)
    (old : ∀ i, i ≤ l → c*(g l+1) + e*i < c*g i + e*(l+1))
    (new : g (l+1) = g l+b) (gap : e+(e-c) ≤ c*b)
    (low : ∀ j, l < j → j ≤ n → c*g (l+1) + e*j ≤ c*g j + e*(l+1)) :
    Residual c e g n l := by
  refine ⟨Nat.le_of_lt fits, ?_, ?_⟩
  · intro i hi
    have a := old i (Nat.le_of_lt hi)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one] at a
    omega
  · intro j hj bound
    have a := low j hj bound
    rw [new, Nat.mul_add, Nat.mul_add, Nat.mul_one] at a
    omega

set_option exponentiation.threshold 10000

theorem constants :
    3^200 < (2:Nat)^317 ∧ 3^6309 < (2:Nat)^10000 ∧
      (3*4096+1)^3 < (2:Nat)^5*4096^3 ∧
      (2:Nat)^(1*5)*3^(3*20) ≥ 2^(20*5) := by decide

end Collatz.RestartStudy.IncomingWindow
