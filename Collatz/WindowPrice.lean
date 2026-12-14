import Collatz.WindowPath

namespace Collatz.Cycles.Window
open Finset Real

/-! Integer lower enclosures for exp(-r d), via 26 squarings with downward
rounding. The same lower enclosure controls both fees and interval widths. -/

abbrev M : ℕ := 10^21
def sq (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => sq a k * sq a k / M

variable (G : Row)

def lo (r : ℕ) : ℕ :=
  let b := 100000 * G.den * 2^26
  max (M/2) (sq (M * (b - 69315*r) / b) 26)

def price (S r H : ℕ) : ℕ := S * lo G r * (2^H - 1) / (M * 2^H)
def width (B z w : ℕ) : ℕ := B * M * (w-z+3) * 69315 / (lo G w * 100000 * G.den)
def cap (B z w f H : ℕ) : ℕ :=
  let m := (width G B z w + 1) * 2^H / 2^(f+1) + 1
  m - m/3

lemma floor_le (a b : ℕ) : ((a / b : ℕ) : ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

lemma sq_le (a k : ℕ) (y : ℝ) (hy : (a : ℝ) ≤ M * exp y) :
    (sq a k : ℝ) ≤ M * exp (2^k * y) := by
  induction k with
  | zero => simpa [sq] using hy
  | succ k ih =>
    have hM : (0 : ℝ) < M := by norm_num [M]
    rw [sq, pow_succ, mul_comm _ (2:ℝ), mul_assoc, two_mul, exp_add]
    apply le_of_mul_le_mul_right _ hM
    refine (floor_le _ _).trans ?_
    rw [Nat.cast_mul]
    exact (mul_self_le_mul_self (Nat.cast_nonneg _) ih).trans_eq (by ring)

lemma lo_le {r : ℕ} (hr : r ≤ G.den) : (lo G r : ℝ) ≤ M * exp (-(r : ℝ) * G.d) := by
  have hM : (0 : ℝ) < M := by norm_num [M]
  unfold lo
  rw [Nat.cast_max]
  apply max_le
  · calc
      _ = (M : ℝ) * exp (-(G.den : ℝ) * G.d) := by
        rw [neg_mul, qd G, exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]
        norm_num [M]
      _ ≤ _ := by gcongr; exact (dpos G).le
  let b : ℕ := 100000 * G.den * 2^26
  have hb : 69315*r ≤ b := by unfold b; omega
  have h : ((M * (b - 69315*r) / b : ℕ) : ℝ) ≤ M * exp (-(r : ℝ) * G.d / 2^26) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hM.le)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < b by have := den_pos G; unfold b; positivity)
    refine (floor_le _ _).trans ?_
    rw [Nat.cast_mul, Nat.cast_sub hb]
    cases G <;> norm_num [b,Row.den,Window.Q,M,Row.d] <;>
        linarith only [mul_le_mul_of_nonneg_left log_two_lt.le (Nat.cast_nonneg (α := ℝ) r)]
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ)^26 ≠ 0)] using sq_le _ 26 _ h

noncomputable def loss (r H : ℕ) : ℝ := exp (-(r : ℝ) * G.d) * (1 - 1/2^H)

lemma price_le (S H r w : ℕ) (hr : r ≤ w) (hw : w ≤ G.den) :
    (price G S w H : ℝ) ≤ S * loss G r H := by
  have hM : (0:ℝ) < M := by norm_num [M]
  have he := (lo_le G hw).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hr)) (dpos G).le)) hM.le)
  have hp : 1 ≤ 2^H := Nat.one_le_pow H 2 (by decide)
  unfold price loss
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((M*2^H : ℕ) : ℝ) by positivity)
  refine (floor_le _ _).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg S))
    (sub_nonneg.mpr (Nat.cast_le.mpr hp))).trans_eq ?_
  push_cast
  field_simp

lemma width_le {B z w h x y : ℕ} (hb : 0 < B) (hz : z ≤ w) (hw : w ≤ G.den)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y)
    (hl : log B + h * log 2 + z * G.d - 3*G.d ≤ log x)
    (hu : log y ≤ log B + h * log 2 + w * G.d) :
    (y-x) / 2^h ≤ width G B z w := by
  have hd := dpos G
  have hM : (0:ℝ) < M := by norm_num [M]
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hlw : (0:ℝ) < lo G w := by
    exact_mod_cast (show 0 < lo G w from lt_of_lt_of_le (by decide : 0 < M/2) (le_max_left _ _))
  have hyw : (y : ℝ) * lo G w ≤ B * (2:ℝ)^h * M := by
    refine (mul_le_mul_of_nonneg_left (lo_le G hw) hy'.le).trans ?_
    rw [mul_left_comm, ← exp_log hy', ← exp_add, neg_mul]
    have he := exp_le_exp.mpr (show log y + -(w*G.d) ≤ log B + h * log 2 by linarith)
    rw [exp_add (log B), exp_log hB, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] at he
    exact (mul_le_mul_of_nonneg_left he hM.le).trans_eq (by ring)
  have gap : (y : ℝ) - x ≤ y * ((w : ℝ)-z+3) * (69315/(100000*G.den)) := by
    have hh := add_one_le_exp (log x - log y)
    rw [exp_sub, exp_log hx', exp_log hy', le_div_iff₀ hy'] at hh
    have he : G.d ≤ 69315 / (100000 * (G.den : ℝ)) := by
      cases G <;> norm_num [Row.d,Row.den,Window.Q] <;> linarith only [log_two_lt]
    have hh' := mul_le_mul_of_nonneg_left he
      (show 0 ≤ (w : ℝ)-z+3 by linarith [Nat.cast_le (α := ℝ) |>.mpr hz])
    have ht : -( ((w : ℝ)-z+3) * (69315/(100000*G.den))) ≤ log x - log y := by
      linarith only [hl,hu,hh']
    linarith only [hh,mul_le_mul_of_nonneg_right ht hy'.le]
  have lp : 0 < lo G w := by exact_mod_cast hlw
  unfold width
  apply (Nat.le_div_iff_mul_le (by have := den_pos G; positivity)).mpr
  have hn := Nat.div_mul_le_self (y-x) (2^h)
  have hr : (((y-x)/2^h : ℕ) : ℝ) * 2^h ≤ (y : ℝ)-x := by
    rw [← Nat.cast_sub hxy]; exact_mod_cast hn
  have hg := mul_le_mul_of_nonneg_right (hr.trans gap) hlw.le
  have hm := mul_le_mul_of_nonneg_right hyw
    (show (0:ℝ) ≤ ((w:ℝ)-z+3)*(69315/(100000*G.den)) by
      have : (0:ℝ) ≤ (w:ℝ)-z := sub_nonneg.mpr (Nat.cast_le.mpr hz)
      positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_mul (B*M*(w-z+3)), Nat.cast_mul (B*M), Nat.cast_add, Nat.cast_sub hz]
  push_cast
  cases G <;> norm_num [Row.den,Window.Q] at hm hg ⊢ <;>
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^h by positivity) <;> linarith only [hg,hm]

end Collatz.Cycles.Window
