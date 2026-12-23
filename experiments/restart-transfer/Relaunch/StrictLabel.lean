import Relaunch.VerifiedFloor

/-!
A failed start must lead to a failed unit whose score is strictly positive
at every later date.  A bounded prefix suffices for the last cut.
-/
namespace Collatz.RestartStudy.StrictLabel
open ShortReversal RankFloor MinimumRecord VisitSites

theorem unit_step {x : Nat} (hx : x%3 ≠ 0) : (T x)%3 ≠ 0 := by
  unfold T
  split <;> omega

theorem unit_run {x : Nat} (hx : x%3 ≠ 0) (t : Nat) : (run t x)%3 ≠ 0 := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih (unit_step hx)

theorem unit_on_path (x : Nat) (xp : 0 < x) : ∃ j, (run j x)%3 ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2 = 0
    · have lt : T x < x := by rw [T,if_pos h]; omega
      obtain ⟨j,e⟩ := ih _ lt (positive _ xp)
      exact ⟨j+1,e⟩
    · refine ⟨1, ?_⟩
      simp only [run,T,if_neg h]
      omega

set_option exponentiation.threshold 317

private theorem ratio : (3*65536+1)^200 ≤ 2^317*65536^200 := by decide

/-- Compare the entire prefix in the region above the table. -/
theorem high_clock {x n : Nat} (high : ∀ j, j ≤ n → 65536 < run j x) :
    200*n < 317*odd n x + 200*(x.log2+1) := by
  have xs : 65536 ≤ x := Nat.le_of_lt (high 0 (Nat.zero_le _))
  have h := path_bound 65536 x n (fun i _ hi => Nat.le_of_lt (high i hi))
  rw [Nat.max_eq_right xs] at h
  have out : 1 ≤ run n x := by have := high n (Nat.le_refl _); omega
  have p := Nat.le_trans (Nat.le_mul_of_pos_right _ out) h
  have q := Nat.pow_le_pow_left p 200
  rw [Nat.mul_pow, Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul, ←Nat.pow_mul,
      Nat.mul_comm (odd n x) 200] at q
  have r := Nat.pow_le_pow_left ratio (odd n x)
  rw [Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul, ←Nat.pow_mul] at r
  have xx := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=x)) (by decide : 200 ≠ 0)
  rw [←Nat.pow_mul] at xx
  have hp : 0 < 2^(317*odd n x)*65536^(200*odd n x) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have u := Nat.lt_of_le_of_lt q
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ r) (Nat.mul_lt_mul_of_pos_left xx hp))
  rw [Nat.mul_right_comm (2^_), ←Nat.pow_add] at u
  have a := Nat.lt_of_mul_lt_mul_right u
  rw [Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at a
  omega

def cap (x : Nat) := 50000*(x.log2+1)

/-- No zero or negative score after this deadline on a failed path. -/
theorem deadline {x : Nat} (xp : 0 < x) (f : Fails x) (j : Nat) (late : cap x < j) :
    6309*j < 10000*odd j x := by
  have a := high_clock (x:=x) (n:=j) (fun i _ => floor (run_pos xp i) (onward f))
  unfold cap at late
  omega

theorem cut_strict {x l : Nat} (xp : 0 < x) (f : Fails x)
    (hit : LastCut 6309 10000 x (cap x) l) (i : Nat) (ip : 0 < i) :
    6309*i < 10000*odd i (run l x) := by
  by_cases le : l+i ≤ cap x
  · exact hit.following i ip le
  have h := deadline xp f (l+i) (by omega)
  rw [odd_add] at h
  have low := hit.2.1 0 (Nat.zero_le _)
  rw [odd] at low
  omega

def PermanentLabel (y : Nat) :=
  65536 < y ∧ y%3 ≠ 0 ∧ Fails y ∧ ∀ i, 0 < i → 6309*i < 10000*odd i y

theorem reached {x : Nat} (xp : 0 < x) (f : Fails x) :
    ∃ j l, l ≤ cap (run j x) ∧ PermanentLabel (run (j+l) x) := by
  obtain ⟨j,u⟩ := unit_on_path x xp
  let y := run j x
  have yp : 0 < y := run_pos xp j
  have fy : Fails y := onward f
  obtain ⟨l,h⟩ := last_exists 6309 10000 y (cap y)
  refine ⟨j,l,h.1,?_⟩
  rw [run_add]
  exact ⟨floor (run_pos yp l) (onward fy),unit_run u l,onward fy,cut_strict yp fy h⟩

theorem every_start_iff :
    (∀ x, 0 < x → HitsOne x) ↔ ¬∃ y, PermanentLabel y := by
  constructor
  · rintro all ⟨y,hy,_,f,_⟩
    exact f (all y (by omega))
  intro none x xp
  exact Classical.byContradiction (fun f => by
    obtain ⟨j,l,_,h⟩ := reached xp f
    exact none ⟨_,h⟩)

def BeforeFour (x n : Nat) := ∀ j, j < n → run j x ≠ 4

theorem before_iff {x n : Nat} (start : 2 < x) : BeforeFour x n ↔ 2 < run n x := by
  constructor
  · intro h
    induction n generalizing x with
    | zero => exact start
    | succ n ih =>
      have ne : x ≠ 4 := h 0 (by omega)
      have tx : 2 < T x := by unfold T; split <;> omega
      exact ih tx (fun j hj => h (j+1) (by omega))
  intro high j lt eq
  have aux : ∀ i v, v ≤ 2 → run i v ≤ 2 := by
    intro i
    induction i with
    | zero => exact fun _ h => h
    | succ i ih =>
      intro v small
      exact ih _ (show T v ≤ 2 by unfold T; split <;> omega)
  have bad : run n x ≤ 2 := by
    rw [show n = j+(n-j-1+1) by omega,run_add,eq,run]
    exact aux _ _ (by decide : T 4 ≤ 2)
  omega

def screen (x : Nat) := 50000*(x.log2+1+135*65536)

theorem after_screen {x j : Nat} (xp : 2 < x) (late : screen x < j)
    (before : BeforeFour x j) : 6309*j < 10000*odd j x := by
  let k := j-135*65536
  unfold screen at late
  have high : ∀ i, i ≤ k → 65536 < run i x := by
    intro i hi
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨l,ll,eq⟩ := small_hits (run_pos (by omega : 0 < x) i) small
    have bound : i+l ≤ j := by dsimp [k] at hi; omega
    have pre : BeforeFour x (i+l) := fun t ht => before t (by omega)
    have g := (before_iff xp).mp pre
    rw [run_add,eq] at g
    omega
  have h := high_clock high
  have s := odd_add k (j-k) x
  rw [Nat.add_sub_of_le (by dsimp [k]; omega : k ≤ j)] at s
  dsimp [k] at h s
  omega

def StrictUntilFour (x : Nat) :=
  ∀ i, 0 < i → BeforeFour x i → 6309*i < 10000*odd i x

/-- The possibly infinite condition is testable at finitely many dates. -/
theorem strict_finite {x : Nat} (high : 2 < x) :
    StrictUntilFour x ↔
    ∀ i, 0 < i → i ≤ screen x → 2 < run i x → 6309*i < 10000*odd i x := by
  constructor
  · exact fun h i ip _ a => h i ip ((before_iff high).mpr a)
  intro h i ip before
  by_cases e : i ≤ screen x
  · exact h i ip e ((before_iff high).mp before)
  exact after_screen high (by omega) before

/-- A label above the table passes its entire first parity word. -/
theorem first_word {x : Nat} (high : 65536 < x) (h : StrictUntilFour x) :
    Strong x x.log2 := by
  intro i ip hi
  apply h i ip
  intro j ji hit
  have pre : BeforeFour x j := by
    rw [before_iff (by omega : 2 < x),hit]
    decide
  have lead : Strong x j := fun k kp kj => h k kp
    (fun t ht => pre t (by omega))
  have long := no_short_entry high (n:=j) (by omega) lead
  omega

/-- Membership concerns only the score. Whether a member reaches 4
is a separate question. -/
def Candidate (x : Nat) := 65536 < x ∧ x%3 ≠ 0 ∧
  ∀ i, 0 < i → i ≤ screen x → 2 < run i x → 6309*i < 10000*odd i x

theorem candidates_iff :
    (∀ x, 0 < x → HitsOne x) ↔ ∀ y, Candidate y → ∃ t, run t y = 4 := by
  constructor
  · rintro all y ⟨above,_⟩
    obtain ⟨j,eq⟩ := all y (by omega)
    apply Classical.byContradiction
    intro none
    have pre : BeforeFour y j := fun i _ ri => none ⟨i,ri⟩
    have bad := (before_iff (by omega : 2 < y)).mp pre
    omega
  intro hits
  apply every_start_iff.mpr
  rintro ⟨y,above,u,f,g⟩
  obtain ⟨t,eq⟩ := hits y ⟨above,u,fun i ip _ _ => g i ip⟩
  exact f ⟨t+2,by rw [run_add,eq]; rfl⟩

end Collatz.RestartStudy.StrictLabel
