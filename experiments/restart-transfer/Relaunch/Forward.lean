import Relaunch.Packet
import Relaunch.Growth

/-! On an actual allowed orbit every nonzero choice has a small positive score.
    The estimates also give multiplicity bounds on exact integer scores. -/
namespace Collatz.RestartStudy.Packet
open Finset

variable {w : ℕ → Bool} {x : ℕ → ℕ} {n H : ℕ} {T : ℤ} {r : ℕ → ℤ}

theorem score_bounds (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (bound : 36*x 0*Mul w n ≤ H*Den w n) (c : Choices n) :
    0 ≤ score (fun i => (x i : ℤ)) c ∧ score (fun i => (x i : ℤ)) c ≤ H := by
  have lim := Nat.le_of_mul_le_mul_right ((growth_sum p path).trans bound) (Den_pos w n)
  have val : (∑ i, (c i).val * x i.val) ≤ H := by
    apply le_trans _ lim
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := (c i).isLt; omega)
  dsimp only [score]
  exact ⟨Finset.sum_nonneg (fun i _ => by positivity), by exact_mod_cast val⟩

theorem score_pos (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (c : Choices n) :
    0 < score (fun i => (x i : ℤ)) c ↔ c ≠ 0 := by
  constructor
  · intro h zero
    rw [zero] at h
    simp [score] at h
  · intro h
    have diff : ∃ i, c i ≠ 0 := by
      by_contra! bad
      exact h (funext bad)
    obtain ⟨i,ne⟩ := diff
    have xi := (growth_full (w:=w) (n:=i.val) p (fun j l => path j (by omega))).1
    dsimp only [score]
    exact Finset.sum_pos' (fun j _ => by positivity)
      ⟨i,mem_univ i,mul_pos (by omega) (by omega)⟩

theorem score_residue (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (room : Room T H n) (bound : 36*x 0*Mul w n ≤ H*Den w n)
    (res : ∀ i≤n, r i ≡ (x i : ℤ) [ZMOD 4*T]) (c : Choices n) :
    score r c % (4*T) = score (fun i => (x i : ℤ)) c := by
  have cong (s : Finset (Fin (n+1))) :
      (∑ i ∈ s, ((c i).val : ℤ) * r i.val) ≡
      (∑ i ∈ s, ((c i).val : ℤ) * x i.val) [ZMOD 4*T] := by
    induction s using Finset.induction_on with
    | empty => simp [Int.ModEq]
    | @insert i s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact ((res i.val (by omega)).mul_left _).add ih
  have low := score_bounds p path bound c
  have high : (H:ℤ) < T := by
    unfold Room at room
    exact lt_of_le_of_lt (by nlinarith) room
  calc
    _ = score (fun i => (x i : ℤ)) c % (4*T) := cong univ
    _ = _ := Int.emod_eq_of_lt low.1 (by omega)

theorem forward_small (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (room : Room T H n) (bound : 36*x 0*Mul w n ≤ H*Den w n)
    (res : ∀ i≤n, r i ≡ (x i : ℤ) [ZMOD 4*T]) :
    small T H r n = univ.erase 0 := by
  ext c
  simp only [small,mem_filter,mem_univ,true_and,mem_erase,and_true]
  rw [score_residue p path room bound res c, score_pos p path c]
  exact and_iff_left (score_bounds p path bound c).2

theorem forward_dense (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (room : Room T H n) (bound : 36*x 0*Mul w n ≤ H*Den w n)
    (res : ∀ i≤n, r i ≡ (x i : ℤ) [ZMOD 4*T]) :
    Dense T H r n := by
  unfold Dense
  apply Nat.le_of_lt
  rw [forward_small p path room bound res, Finset.card_erase_of_mem (mem_univ _)]
  simp only [card_univ,Choices,Fintype.card_fun,Fintype.card_fin,pow_succ]
  have : 0 < 5^n := by positivity
  omega

theorem exact_fiber (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (bound : 36*x 0*Mul w n ≤ H*Den w n)
    {m : ℕ} (many : (H+1)*m < 5^(n+1)) :
    ∃ y : ℕ, y ≤ H ∧ m < (univ.filter
      (fun c : Choices n => score (fun i => (x i : ℤ)) c = (y:ℤ))).card := by
  let f (c : Choices n) := (score (fun i => (x i : ℤ)) c).toNat
  have maps (c : Choices n) (_ : c ∈ univ) : f c ∈ range (H+1) := by
    rw [mem_range]
    unfold f
    have := score_bounds p path bound c
    omega
  by_contra! no
  have count := Finset.card_eq_sum_card_fiberwise
    (s:=univ) (t:=range (H+1)) (f:=f) (fun c hc => maps c hc)
  have upper : (univ : Finset (Choices n)).card ≤ (H+1)*m := by
    rw [count]
    have limit (y : ℕ) (hy : y ∈ range (H+1)) :
        (univ.filter (fun c => f c = y)).card ≤ m := by
      refine le_trans (card_le_card ?_) (no y (Nat.le_of_lt_succ (mem_range.mp hy)))
      intro c hc
      obtain ⟨hc,eq⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hc, by rw [←eq]; exact (Int.toNat_of_nonneg
        (score_bounds p path bound c).1).symm⟩
    simpa only [card_range,smul_eq_mul] using Finset.sum_le_card_nsmul _ _ m limit
  simp only [card_univ,Choices,Fintype.card_fun,Fintype.card_fin] at upper
  exact many.not_ge upper

theorem exact_collision (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (bound : 36*x 0*Mul w n ≤ H*Den w n) (many : H+1 < 5^(n+1)) :
    ∃ a b : Choices n, a ≠ b ∧
      score (fun i => (x i : ℤ)) a = score (fun i => (x i : ℤ)) b := by
  obtain ⟨y,_,card⟩ := exact_fiber p path bound (m:=1) (by simpa only [mul_one] using many)
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp card
  exact ⟨a,b,ne,(mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm⟩

/-- Every row has slope at most three halves. -/
theorem slope (w : ℕ → Bool) (n : ℕ) :
    2^n * Mul w n ≤ 3^n * Den w n := by
  induction n with
  | zero => simp [Mul,Den]
  | succ i ih =>
    have step : 2 * factor (w i) ≤ 3 * width (w i) := by
      unfold factor width
      cases w i <;> decide
    rw [pow_succ,pow_succ,Mul,Den,mul_mul_mul_comm (2^i),mul_mul_mul_comm (3^i)]
    exact Nat.mul_le_mul ih step

/-- Arbitrary multiplicity using only the starting value and length. -/
theorem fiber_from_start (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    {m : ℕ} (many : (36*x 0+2)*3^n*m < 5^(n+1)*2^n) :
    ∃ y : ℕ, m < (univ.filter
      (fun c : Choices n => score (fun i => (x i : ℤ)) c = (y:ℤ))).card := by
  let a := 36*x 0*3^n
  let h := a/2^n+1
  have b : a ≤ 2^n*h := (Nat.lt_mul_div_succ a (by positivity : 0 < 2^n)).le
  have bound : 36*x 0*Mul w n ≤ h*Den w n := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^n)
    calc
      _ = (36*x 0)*(2^n*Mul w n) := by ring
      _ ≤ (36*x 0)*(3^n*Den w n) := Nat.mul_le_mul_left _ (slope w n)
      _ = a * Den w n := by unfold a; ring
      _ ≤ 2^n*h*Den w n := Nat.mul_le_mul_right _ b
      _ = _ := by ring
  have cap : (h+1)*2^n ≤ (36*x 0+2)*3^n := by
    have d := Nat.div_mul_le_self a (2^n)
    have e := Nat.pow_le_pow_left (by decide : 2≤3) n
    change (a/2^n + 1 + 1) * 2^n ≤ _
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul (36*x 0)]
    unfold a at *
    omega
  have large : (h+1)*m < 5^(n+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^n)
    rw [Nat.mul_right_comm (h+1)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ cap) many
  obtain ⟨y,_,hy⟩ := exact_fiber p path bound large
  exact ⟨y,hy⟩

/-- More than 3^n different coefficient vectors give one exact integer score
    once the orbit length reaches seven times a binary size bound for 8*x₀. -/
theorem exponential_fiber (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1))
    (long : 8*x 0 ≤ 2^(n/7)) :
    ∃ y : ℕ, 3^n < (univ.filter
      (fun c : Choices n => score (fun i => (x i : ℤ)) c = (y:ℤ))).card := by
  apply fiber_from_start p path
  have scale : 2^(n/7) * 9^n ≤ 10^n := by
    have a := Nat.pow_le_pow_left (by decide : 2 * 9^7 ≤ 10^7) (n/7)
    rw [mul_pow,←pow_mul,←pow_mul] at a
    have b := Nat.pow_le_pow_left (by decide : 9≤10) (n%7)
    have g := Nat.mul_le_mul a b
    rw [mul_assoc,←pow_add,←pow_add,show 7*(n/7)+n%7=n by omega] at g
    exact g
  calc
    _ = (36*x 0+2)*9^n := by rw [Nat.mul_assoc, ←mul_pow, show (3:ℕ)*3=9 by decide]
    _ < (5*2^(n/7))*9^n := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ 5*10^n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ scale
    _ = _ := by rw [pow_succ',Nat.mul_assoc,←mul_pow,show (5:ℕ)*2=10 by decide]

end Collatz.RestartStudy.Packet
