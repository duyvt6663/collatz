import Collatz.PeriodElevenZero

/-!
# Reversal tests on a chain of shared destinations

Counts come from finite trajectories. A positive test requires a strict
excess above a common budget. The estimates producing the counts on
random strips are separate from the deterministic lemmas below.
-/

namespace Collatz.PeriodEleven.Shared
open Finset

def score (x y : Bool) (f b : ℕ) : ℕ :=
  if x && !y then f else if y && !x then b else 0

def passed (q : ℕ) (x y : Bool) (f b : ℕ) : ℕ :=
  if q < score x y f b then 1 else 0

theorem narrow (x y : Bool) {q f b : ℕ} (hf : q < f) (hb : b ≤ q) :
    passed q x y f b = (x && !y).toNat := by
  cases x <;> cases y <;> simp [passed, score, hf, Nat.not_lt.mpr hb]

theorem wide (x y : Bool) {q f b : ℕ} (hf : q < f) (hb : q < b) :
    passed q x y f b = (x != y).toNat := by
  cases x <;> cases y <;> simp [passed, score, hf, hb]

theorem neighbors (x y z : Bool) {q f b g c : ℕ}
    (hf : q < f) (hb : b ≤ q) (hg : q < g) (hc : c ≤ q) :
    passed q x y f b + passed q y z g c ≤ 1 := by
  rw [narrow x y hf hb, narrow y z hg hc]
  cases x <;> cases y <;> cases z <;> decide

/-- Counting both kinds of change gives an exact endpoint correction. -/
theorem path (x : ℕ → Bool) (k q : ℕ) (f b : ℕ → ℕ)
    (hf : ∀ i < k, q < f i) (hb : ∀ i < k, b i ≤ q) :
    2 * (∑ i ∈ range k, passed q (x i) (x (i+1)) (f i) (b i)) + (x k).toNat =
      (∑ i ∈ range k, (x i != x (i+1)).toNat) + (x 0).toNat := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih (fun i h => hf i (by omega)) (fun i h => hb i (by omega))
    rw [sum_range_succ, sum_range_succ, narrow _ _ (hf k (by omega)) (hb k (by omega))]
    have step (a b : Bool) :
        2 * (a && !b).toNat + b.toNat = (a != b).toNat + a.toNat := by
      cases a <;> cases b <;> decide
    have := step (x k) (x (k+1))
    omega

theorem half (x : ℕ → Bool) (k q : ℕ) (f b : ℕ → ℕ)
    (hf : ∀ i < k, q < f i) (hb : ∀ i < k, b i ≤ q) :
    (∑ i ∈ range k, passed q (x i) (x (i+1)) (f i) (b i)) ≤ (k+1)/2 := by
  have p := path x k q f b hf hb
  have upper (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
  have h : (∑ i ∈ range k, (x i != x (i+1)).toNat) ≤ k := by
    calc
      _ ≤ ∑ _i ∈ range k, 1 := sum_le_sum fun _ _ => upper _
      _ = k := by simp
  have := upper (x 0)
  omega

/-- Later identification of states can only erase boundaries. -/
theorem later {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : ℕ → α) (g : α → β) (k : ℕ) :
    (∑ i ∈ range k, if g (x i) = g (x (i+1)) then 0 else 1 : ℕ) ≤
    (∑ i ∈ range k, if x i = x (i+1) then 0 else 1 : ℕ) := by
  apply sum_le_sum
  intro i _
  by_cases h : x i = x (i+1)
  · simp [h]
  · simp only [h, if_false]
    split <;> decide

/-- The missing contribution when one takes the positive part. -/
theorem loss (a b : ℕ) : a - b + min a b = a ∧ b - a + min a b = b := by
  omega

theorem outer_margin (a m : ℝ) (ha : 2.6125 ≤ a) (hm : 0.99990 ≤ m) :
    0.5374 < (a-1)*m/3 ∧ 0.8706 < a*m/3 := by
  constructor <;> nlinarith

theorem inner_margin (a m : ℝ) (hm : 0 < m)
    (ht : (a - 1/2)*m = 3*0.5374) :
    (a-1)*m/3 < 0.5374 ∧ 0.5374 < a*m/3 := by
  constructor <;> linarith

/-- The two fresh-bit choices give opposite increments in a rank difference. -/
theorem energy (g v : ℝ) : ((g+v)^2 + (g-v)^2)/2 = g^2 + v^2 := by
  ring

/-- Any selected collection of grid links is charged to the full square sum. -/
theorem select_links {ι : Type*} (s t : Finset ι) (p : ι → ℝ) (h : t ⊆ s) :
    (∑ i ∈ t, p i)^2 ≤ (t.card : ℝ) * ∑ i ∈ s, p i ^ 2 := by
  have aux := sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) p
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at aux
  exact aux.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg (p i))) (by positivity))

/-- The consecutive three-point costs telescope on a mesh. -/
theorem mesh (n : ℕ) (u : ℕ → ℝ) (hz : u 0 = 0) :
    (∑ i ∈ range n, (u 1 + u i - u (i+1))) = n * u 1 - u n := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem mesh_margin : (12 : ℝ)*0.036*(0.000000663)^3 < 1.26/10^19 := by
  norm_num

theorem single_margin :
    (402.028487443 - 399.396055075 : ℝ)/10^6 - 1.26/10^19 > 2.632432/10^6 := by
  norm_num

end Collatz.PeriodEleven.Shared
