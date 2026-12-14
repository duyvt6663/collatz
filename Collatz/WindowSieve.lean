import Collatz.WindowCapacity

/-!
Two extra tests from verification. Mark x if floor(x/2) is known to
reach one. Height zero supplies a mark and exponent one propagates it.
At exponent at least three, x = 8k+5 merges with floor(x/4), impossible
when x is marked or has height at most one.
-/
namespace Collatz.Cycles.Window
open Real

lemma reaches_next {n : ℕ} (h : ReachesOne n) : ReachesOne (T n) := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero =>
    change n = 1 at hk
    subst n
    exact ⟨2, by decide⟩
  | succ k => exact ⟨k, by rw [Function.iterate_succ_apply] at hk; exact hk⟩

lemma reaches_prev {n : ℕ} (h : ReachesOne (T n)) : ReachesOne n := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, by rw [Function.iterate_succ_apply, hk]⟩

lemma transport {x y : ℕ} (e : 2*y = 3*x+1) (hy : y%2 = 1)
    (h : ReachesOne (x/2)) : ReachesOne (y/2) := by
  have eq : T (T (x/2)) = y/2 := by
    unfold T
    split_ifs <;> omega
  rw [← eq]
  exact reaches_next (reaches_next h)

lemma merge {x : ℕ} (hx : x%8 = 5) (h : ReachesOne (x/4)) : ReachesOne x := by
  have eq : T (T (T x)) = T (x/4) := by
    unfold T
    split_ifs <;> omega
  apply reaches_prev
  apply reaches_prev
  apply reaches_prev
  rw [eq]
  exact reaches_next h

variable {G : Row} {B : ℕ} (A : Path G B)

lemma below_band (hb : 0 < B) {i k : ℕ} (hi : i < G.den) (hh : A.h i ≤ k) :
    A.x i < B * 2^(k+1) := by
  have hx : (0 : ℝ) < A.x i := by exact_mod_cast hb.trans_le (A.large _ hi)
  have hB : (0 : ℝ) < B := by exact_mod_cast hb
  have hr := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr (rlt A i hi)) (dpos G)
  rw [qd] at hr
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh)
    (log_pos (by norm_num : (1:ℝ) < 2)).le
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  apply (log_lt_log_iff hx (by positivity)).mp
  rw [log_mul hB.ne' (by positivity), log_pow]
  push_cast
  linarith only [he,hr,(A.band i hi).2]

lemma mark_zero (hb : 4 < B) (hv : VerifiedBelow B) {i : ℕ} (hi : i < G.den)
    (hh : A.h i = 0) : ReachesOne (A.x i / 2) := by
  have := A.large _ hi
  have hu := below_band A (by omega) hi hh.le
  norm_num at hu
  apply hv <;> omega

lemma restrict_jump (hb : 4 < B) (hv : VerifiedBelow B) {i a : ℕ} (hi : i < G.den)
    (e : 2^a * A.x (i+1) = 3 * A.x i + 1)
    (h : A.h i ≤ 1 ∨ ReachesOne (A.x i / 2)) : a ≤ 2 := by
  by_contra! ha
  have hd : 8 ∣ 3*A.x i+1 := e ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _
  have hx : A.x i % 8 = 5 := by omega
  apply A.avoids _ hi hb
  apply merge hx
  rcases h with h|h
  · have hu := below_band A (by omega) hi h
    norm_num at hu
    apply hv <;> omega
  have eq : T (A.x i / 2) = A.x i / 4 := by unfold T; split <;> omega
  rw [← eq]
  exact reaches_next h

/-- For odd exponents 3, 5, 7 the immediate predecessor with exponent
one is x divided by 4, 16, 64 respectively, rounding down. -/
lemma smaller {x y a : ℕ} (e : 2^a * y = 3*x+1) :
    (a = 3 → 2*y = 3*(x/4)+1) ∧ (a = 5 → 2*y = 3*(x/16)+1) ∧
    (a = 7 → 2*y = 3*(x/64)+1) := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> norm_num at e <;> omega

lemma smaller_mark (hb : 4 < B) (hv : VerifiedBelow B) {i a : ℕ}
    (hi : i+1 < G.den) (e : 2^a * A.x (i+1) = 3*A.x i+1)
    (test : (A.h i = 2 ∧ a = 3) ∨ (A.h i = 4 ∧ a = 5)) :
    ReachesOne (A.x (i+1)/2) := by
  have hy := A.odd _ hi
  rcases test with ⟨hh,ha⟩ | ⟨hh,ha⟩
  · have hu := below_band A (by omega) (by omega) hh.le
    norm_num at hu
    have eq := (smaller e).1 ha
    apply transport eq hy
    apply hv <;> omega
  · have hu := below_band A (by omega) (by omega) hh.le
    norm_num at hu
    have eq := (smaller e).2.1 ha
    apply transport eq hy
    apply hv <;> omega

lemma smaller_exclude (hb : 4 < B) (hv : VerifiedBelow B) {i a : ℕ}
    (hi : i+1 < G.den) (e : 2^a * A.x (i+1) = 3*A.x i+1)
    (test : (A.h i = 3 ∧ a = 5) ∨ (A.h i = 5 ∧ a = 7)) : False := by
  have no (u : ℕ) (eq : 2*A.x (i+1) = 3*u+1) (hu : u < B) : False := by
    have et : T (T u) = A.x (i+1) := by unfold T; split_ifs <;> omega
    apply A.avoids _ hi hb
    rw [← et]
    exact reaches_next (reaches_next (hv u (by omega) hu))
  rcases test with ⟨hh,ha⟩ | ⟨hh,ha⟩
  · have hu := below_band A (by omega) (by omega) hh.le
    norm_num at hu
    exact no _ ((smaller e).2.1 ha) (by omega)
  · have hu := below_band A (by omega) (by omega) hh.le
    norm_num at hu
    exact no _ ((smaller e).2.2 ha) (by omega)

end Collatz.Cycles.Window
