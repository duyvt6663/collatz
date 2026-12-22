import Relaunch.IncomingWindow

/-!
The integer part of the selection in LongTriggerSupport.md.
Select 47 windows with a positive internal slope and gaps having all
suffix slopes small. Count the rejected steps exactly. No Fourier estimate
is part of this module.
-/
namespace Collatz.RestartStudy.ReturnSlots
open ShortReversal RankFloor MinimumRecord IncomingWindow

def Trigger (x : Nat) : Prop :=
  ∀ n, FirstLow 630929 1000000 x n → run n x ≤ 2^20

def High (x n : Nat) : Prop :=
  ∀ i, 0 < i → i ≤ n → 63092900*i < 100000000*odd i x

set_option exponentiation.threshold 600 in
set_option maxRecDepth 4096 in
theorem floor_lt {b i k : Nat} (size : 40 ≤ b) (fits : i ≤ 107000*b)
    (prev : 630929*i ≤ 1000000*k+630929) :
    2^i*2^20 < 3^k*2^b := by
  have cert : 2^569 ≤ 3^359 := by decide
  have scale : (i+20)*359 < 569*k+b*359 := by omega
  have raised : (2^i*2^20)^359 < (3^k*2^b)^359 := by
    calc
      _ = 2^((i+20)*359) := by rw [← Nat.pow_add, Nat.pow_mul]
      _ < 2^(569*k+b*359) := Nat.pow_lt_pow_right (by decide) scale
      _ = (2^569)^k*(2^b)^359 := by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
      _ ≤ (3^359)^k*(2^b)^359 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cert _)
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm 359 k, Nat.pow_mul, Nat.mul_pow]
  apply Nat.lt_of_not_ge
  intro h
  exact (Nat.not_le_of_lt raised) (Nat.pow_le_pow_left h _)

theorem through {x b : Nat} (tr : Trigger x) (size : 40 ≤ b) (hx : 2^b ≤ x) :
    High x (107000*b) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro pos hi
    apply Nat.lt_of_not_ge
    intro low
    have first : FirstLow 630929 1000000 x i := by
      refine ⟨pos, by omega, ?_⟩
      intro j jp ji
      have := ih j ji jp (by omega)
      omega
    have prev : 630929*i ≤ 1000000*odd i x + 630929 := by
      by_cases one : i = 1
      · omega
      · have a := first.2.2 (i-1) (by omega) (by omega)
        have e := odd_add (i-1) 1 x
        rw [show i-1+1=i by omega] at e
        omega
    have h := floor_lt size hi prev
    exact (Nat.not_le_of_lt h) (Nat.le_trans (Nat.mul_le_mul_left (3^odd i x) hx)
      (Nat.le_trans (odd_lower i x) (Nat.mul_le_mul_left _ (tr i first))))

def Clean (x i n : Nat) : Prop :=
  ∀ j, 0 < j → i+j ≤ n → 63092375*j < 100000000*odd j (run i x)

/-- Each entry consists of one window and the gap after it, possibly empty.
The last two indices are total gap length and odd departures inside windows. -/
inductive Slots (x n h : Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil {i} (le : i ≤ n) : Slots x n h i 0 0 0
  | cons {i m g G W} (fits : i+h ≤ n) (clean : Clean x i (i+h))
      (gap : LastCut 63092375 100000000 (run (i+h) x) (n-(i+h)) g)
      (rest : Slots x n h (i+h+g) m G W) :
      Slots x n h i (m+1) (g+G) (odd h (run i x)+W)

theorem Slots.account {x n h i m G W : Nat} (s : Slots x n h i m G W) :
    i + m*h + G ≤ n ∧
    100000000*odd (i+m*h+G) x ≤
      100000000*odd i x + 100000000*W + 63092375*G := by
  induction s with
  | nil le => simp [le]
  | @cons i m g G W fits clean gap rest ih =>
    have e := gap.suffix 0 g (by omega)
    simp only [run] at e
    have a := ih.2
    rw [odd_add (i+h) g, odd_add i h] at a
    have eq : i+(m+1)*h+(g+G)=i+h+g+m*h+G := by rw [Nat.succ_mul]; omega
    rw [eq]
    exact ⟨ih.1, by omega⟩

private theorem length_bound (i x : Nat) : odd i x ≤ i := by
  induction i generalizing x with
  | zero => simp [odd]
  | succ i ih =>
    rw [odd]
    have := ih (T x)
    omega

theorem select {x b h : Nat} (high : High x (107000*b)) (width : 31*h ≤ b)
    (i used m : Nat) (fits : i ≤ 107000*b) (left : used + m*h ≤ 47*h)
    (upper : 100000000*odd i x ≤ 63092375*i + 36907625*used)
    (clean : Clean x i (107000*b)) :
    ∃ G W, Slots x (107000*b) h i m G W := by
  induction m generalizing i used with
  | zero => exact ⟨0, 0, .nil fits⟩
  | succ m ih =>
    rw [Nat.succ_mul] at left
    have lower : 63092900*i ≤ 100000000*odd i x := by
      by_cases z : i=0
      · omega
      exact Nat.le_of_lt (high i (by omega) fits)
    have room : i+h ≤ 107000*b := by omega
    obtain ⟨g, gap⟩ :=
      last_exists 63092375 100000000 (run (i+h) x) (107000*b-(i+h))
    have gg := gap.1
    have upd : 100000000*odd (i+h+g) x ≤
        63092375*(i+h+g) + 36907625*(used+h) := by
      rw [odd_add (i+h) g, odd_add i h]
      have ga := gap.suffix 0 g (by omega)
      simp only [run] at ga
      have wm := length_bound h (run i x)
      omega
    have after : Clean x (i+h+g) (107000*b) := by
      intro j hj hle
      rw [run_add (i+h) g]
      exact gap.following j hj (by omega)
    obtain ⟨G,W,s⟩ := ih (i+h+g) (used+h) (by omega) (by omega) upd after
    exact ⟨_, _, .cons room (fun j hj le => clean j hj (by omega)) gap s⟩

/-- The inequality at the end is the lower on the combined window gains,
in counts with the two rational slopes and without real logarithms. -/
theorem forty_seven {x b h : Nat} (tr : Trigger x) (size : 40 ≤ b)
    (hx : 2^b ≤ x) (width : 31*h ≤ b) :
    ∃ G W, Slots x (107000*b) h 0 47 G W ∧
      47*h + G ≤ 107000*b ∧
      63092900*(47*h) + 525*G ≤ 100000000*W := by
  have hi := through tr size hx
  have clean : Clean x 0 (107000*b) := by
    intro j hj hle
    have := hi j hj (by omega)
    simp only [run]
    omega
  obtain ⟨G,W,s⟩ := select hi width 0 0 47 (by omega) (by omega)
    (by simp [odd]) clean
  have ⟨fits, acc⟩ := s.account
  simp only [Nat.zero_add, odd] at fits acc
  refine ⟨G, W, s, fits, ?_⟩
  by_cases z : 47*h+G=0
  · omega
  have := hi (47*h+G) (by omega) fits
  omega

end Collatz.RestartStudy.ReturnSlots
