import Relaunch.ShortReversal

/-!
Integer part of the 5K rank test. Each observation is a start and a prediction.
The ordering used to obtain the predictions is unrestricted. No limiting law is used.
-/
namespace Collatz.RestartStudy.RankFloor
open ShortReversal

theorem run_add (u v x : Nat) : run (u+v) x = run v (run u x) := by
  induction u generalizing x with
  | zero => simp [run]
  | succ u ih => rw [Nat.succ_add, run, run, ih]

theorem odd_add (u v x : Nat) : odd (u+v) x = odd u x + odd v (run u x) := by
  induction u generalizing x with
  | zero => simp [odd, run]
  | succ u ih =>
    rw [Nat.succ_add, odd, odd, run, ih]
    omega

private theorem step (x : Nat) : 3^(x%2)*x ≤ 2*T x := by
  by_cases h : x%2=0
  · simp [T,h]
    omega
  · have g : x%2=1 := by omega
    simp [T,g]
    omega

theorem odd_lower (t x : Nat) : 3^odd t x * x ≤ 2^t * run t x := by
  induction t generalizing x with
  | zero => simp [odd, run]
  | succ t ih =>
    rw [odd, run, Nat.pow_add, Nat.mul_assoc, Nat.pow_succ, Nat.mul_right_comm]
    calc
      _ ≤ 3^odd t (T x) * (2*T x) := Nat.mul_le_mul_left _ (step x)
      _ = (3^odd t (T x) * T x) * 2 := by rw [Nat.mul_comm 2, Nat.mul_assoc]
      _ ≤ (2^t * run t (T x)) * 2 := Nat.mul_le_mul_right _ (ih (T x))

private theorem cycle (t x : Nat) (small : x ≤ 2) :
    2*odd t x + run t x % 2 ≤ t + x%2 := by
  induction t generalizing x with
  | zero => simp [odd,run]
  | succ t ih =>
    have h : T x ≤ 2 ∧ T x%2+x%2 ≤ 1 := by unfold T; split <;> omega
    have y := ih (T x) h.1
    rw [run,odd]
    omega

theorem entry_count {x K u : Nat} (start : 2^K ≤ x) (hit : run u x ≤ 2) :
    84 * odd u x + 53 * K ≤ 53 * (u+1) := by
  have h : 3^odd u x * 2^K ≤ 2^(u+1) := by
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ start)
      (Nat.le_trans (odd_lower u x) (Nat.mul_le_mul_left _ hit))
  have a := Nat.pow_le_pow_left h 53
  have b := Nat.pow_le_pow_left (show 2^84 ≤ 3^53 by decide) (odd u x)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at a
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 53] at b
  have ab := Nat.le_trans (Nat.mul_le_mul_right (2^(K*53)) b) a
  rw [← Nat.pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ab
  omega

/-- The larger count cannot occur after any early visit to the closed cycle. -/
theorem count_forces_delay {x K : Nat} (large : 600 ≤ K) (start : 2^K ≤ x)
    (bit : 251*K < 100*odd (5*K) x) {u : Nat} (early : 25*u ≤ 122*K) :
    2 < run u x := by
  apply Nat.lt_of_not_ge
  intro hit
  have a := entry_count start hit
  have b := cycle (5*K-u) (run u x) hit
  have g := odd_add u (5*K-u) x
  rw [show u+(5*K-u)=5*K by omega] at g
  omega

def floorValue : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => min x (floorValue t (T x))

theorem floor_attained (n x : Nat) :
    ∃ i ≤ n, run i x = floorValue n x := by
  induction n generalizing x with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    rw [floorValue]
    by_cases h : x ≤ floorValue n (T x)
    · exact ⟨0, Nat.zero_le _, (Nat.min_eq_left h).symm⟩
    · obtain ⟨i, hi, eq⟩ := ih (T x)
      exact ⟨i+1, by omega, by rw [Nat.min_eq_right (by omega), run, eq]⟩

theorem floor_lower (x n i : Nat) (h : i ≤ n) : floorValue n x ≤ run i x := by
  induction n generalizing x i with
  | zero =>
    have : i = 0 := by omega
    simp [this, floorValue, run]
  | succ n ih =>
    rw [floorValue]
    cases i with
    | zero => exact Nat.min_le_left _ _
    | succ i => exact Nat.le_trans (Nat.min_le_right _ _) (ih (T x) i (by omega))

def earlyMin (K x : Nat) := floorValue (243*K/50) x

theorem delay_at_min {x K : Nat} (large : 600 ≤ K) (start : 2^K ≤ x)
    (bit : 251*K < 100*odd (5*K) x) :
    2 < floorValue (K/50) (earlyMin K x) := by
  obtain ⟨i, hi, ei⟩ := floor_attained (243*K/50) x
  obtain ⟨j, hj, ej⟩ := floor_attained (K/50) (earlyMin K x)
  have hx := count_forces_delay large start bit (u:=i+j) (by omega)
  rw [run_add, ei] at hx
  exact ej ▸ hx

abbrev Observation := Nat × Bool
abbrev Block := List Observation

def high (K M : Nat) (z : Observation) := decide (M ≤ earlyMin K z.1)
def low (K M : Nat) (z : Observation) :=
  decide (earlyMin K z.1 < M ∧ 2 < floorValue (K/50) (earlyMin K z.1))
def wrong (K : Nat) (z : Observation) :=
  z.2 != decide (251*K < 100*odd (5*K) z.1)

theorem block_bound (K M : Nat) (large : 600 ≤ K) (b : Block)
    (starts : ∀ z ∈ b, 2^K ≤ z.1) :
    b.countP Prod.snd ≤ b.countP (wrong K) + b.countP (high K M) + b.countP (low K M) := by
  induction b with
  | nil => simp
  | cons z rest ih =>
    have hs := starts z (by simp)
    have h := ih (fun y hy => starts y (by simp [hy]))
    have single : (if z.2 = true then 1 else 0) ≤
        (if wrong K z = true then 1 else 0) +
        (if high K M z = true then 1 else 0) +
        (if low K M z = true then 1 else 0) := by
      by_cases hz : z.2 = true
      · by_cases bit : 251*K < 100*odd (5*K) z.1
        · have late := delay_at_min large hs bit
          by_cases highCase : M ≤ earlyMin K z.1
          · simp [high, highCase, hz] <;> omega
          · have hlow : earlyMin K z.1 < M := by omega
            simp [high, low, highCase, hlow, late, hz] <;> omega
        · simp [wrong,hz,bit] <;> omega
      · simp [hz]
    simp only [List.countP_cons]
    omega

def accurate (K : Nat) (b : Block) := decide (20*b.countP (wrong K) ≤ b.length)

/-- Exact finite form of the 5 percent bound. For any given list of blocks,
    a fifth of the observations in accurate blocks are accounted for. -/
theorem frequency_bound (K M L : Nat) (large : 600 ≤ K) (blocks : List Block)
    (spec : ∀ b ∈ blocks, b.length = L ∧ 4*b.countP Prod.snd = L ∧
      ∀ z ∈ b, 2^K ≤ z.1) :
    L*blocks.countP (accurate K) ≤
      5*(blocks.flatten.countP (high K M) + blocks.flatten.countP (low K M)) := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    obtain ⟨len, quarter, starts⟩ := spec b (by simp)
    have h := ih (fun y hy => spec y (by simp [hy]))
    have one := block_bound K M large b starts
    simp only [List.countP_cons, List.flatten_cons, List.countP_append, Nat.mul_add]
    by_cases acc : accurate K b = true
    · rw [if_pos acc, Nat.mul_one]
      simp only [accurate, decide_eq_true_eq] at acc
      omega
    · rw [if_neg acc, Nat.mul_zero]
      omega

end Collatz.RestartStudy.RankFloor
