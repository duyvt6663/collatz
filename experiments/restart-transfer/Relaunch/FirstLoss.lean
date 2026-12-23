import Relaunch.StrictLabel

/-!
Detect the least member of a missed component through a finite intersection test.
The two clocks need not agree. See FirstLoss.md for the weights.
-/
namespace Collatz.RestartStudy.FirstLoss
open ShortReversal RankFloor StrictLabel

def Clear (x n : Nat) : Prop :=
  ∀ (y : Nat), 0 < y → y < x → ∀ (i j : Nat), i ≤ n → j ≤ n → run i x ≠ run j y

def Above (x n : Nat) : Prop :=
  ∀ (i : Nat), i ≤ n → x ≤ run i x

theorem clear_above {x n : Nat} (xp : 0 < x) (ok : Clear x n) : Above x n := by
  intro i hi
  exact Nat.le_of_not_lt (fun h => ok _ (run_pos xp i) h i 0 hi (Nat.zero_le n) rfl)

theorem clear_mono {x n m : Nat} (ok : Clear x n) (h : m ≤ n) : Clear x m :=
  fun y yp ys i j hi hj => ok y yp ys i j (Nat.le_trans hi h) (Nat.le_trans hj h)

theorem hit_at (x n : Nat) : HitsOne x = HitsOne (run n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [run,← ih,← hits_invariant]

theorem success_transfer {x y i j : Nat} (join : run i x = run j y) :
    HitsOne x = HitsOne y := by
  rw [hit_at x i, hit_at y j, join]

theorem all_iff :
    (∀ x, 0 < x → HitsOne x) ↔ ¬∃ x, 1 < x ∧ ∀ n, Clear x n := by
  constructor
  · rintro all ⟨x,hx,h⟩
    obtain ⟨i,hi⟩ := all x (by omega)
    exact h i 1 (by decide) hx i 0 (Nat.le_refl _) (Nat.zero_le _) hi
  intro none x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro xp
    by_cases he : x = 1
    · exact ⟨0,he⟩
    apply Classical.byContradiction
    intro miss
    apply none
    refine ⟨x,by omega,?_⟩
    intro n y yp ys i j _ _ eq
    exact miss ((success_transfer eq).symm ▸ ih y ys yp)

def Siblings (u v : Nat) : Prop :=
  (u%2 = 1 ∧ v = 3*u+1) ∨ (v%2 = 1 ∧ u = 3*v+1)

theorem two_parents (u v : Nat) : Siblings u v ↔ T u = T v ∧ u ≠ v := by
  unfold Siblings T
  split <;> split <;> omega

def Join (x n : Nat) : Prop :=
  ∃ y, 0 < y ∧ y < x ∧ ∃ i j, max i j = n ∧ Siblings (run i x) (run j y)

def Entry (x n : Nat) : Prop := ∃ y, 0 < y ∧ y < x ∧ run (n+1) y = x

private theorem next_run (n x : Nat) : run (n+1) x = T (run n x) := run_add n 1 x

/-- All ways a currently clear start can become blocked at the next date. -/
theorem loss_iff {x n : Nat} (xp : 0 < x) (ok : Clear x n) :
    ¬ Clear x (n+1) ↔ run (n+1) x < x ∨ Entry x n ∨ Join x n := by
  constructor
  · intro lost
    apply Classical.byContradiction
    intro bad
    apply lost
    intro y yp ys i j il jl eq
    have fresh : ¬(i ≤ n ∧ j ≤ n) :=
      fun h => ok y yp ys i j h.1 h.2 eq
    cases j with
    | zero =>
      have e : i = n+1 := by omega
      rw [e,run] at eq
      exact bad (.inl (eq ▸ ys : run (n+1) x < x))
    | succ j =>
      cases i with
      | zero =>
        rw [run,show j = n by omega] at eq
        exact bad (.inr (.inl ⟨y,yp,ys,eq.symm⟩))
      | succ i =>
        rw [next_run,next_run] at eq
        have ne := ok y yp ys i j (by omega) (by omega)
        exact bad (.inr (.inr ⟨y,yp,ys,i,j,by omega,(two_parents _ _).mpr ⟨eq,ne⟩⟩))
  rintro (drop | ⟨y,yp,ys,enter⟩ | ⟨y,yp,ys,i,j,hi,merge⟩) clear
  · exact Nat.not_lt_of_ge (clear_above xp clear _ (Nat.le_refl _)) drop
  · exact clear y yp ys 0 (n+1) (Nat.zero_le _) (Nat.le_refl _) enter.symm
  · apply clear y yp ys (i+1) (j+1) (by omega) (by omega)
    rw [next_run,next_run]
    exact ((two_parents _ _).mp merge).1


private theorem pass_even {a b c x y z : Nat}
    (h : a*b*(y+1) ≤ c*(b*x+a)) (hy : 2*z=y) (ha : a*b ≤ a*c) :
    a*2*b*(z+1) ≤ c*(b*x+a*2) := by
  rw [← hy] at h
  grind

private theorem pass_odd {a b c x y z : Nat}
    (h : a*b*(y+1) ≤ c*(b*x+a)) (hy : 2*z=3*y+1) :
    a*2*(b*2)*(z+1) ≤ c*3*(b*2*x+a*2) := by
  have h' := congrArg (fun u => a*b*u) hy
  grind

private theorem finish {a b c d x y z : Nat}
    (h : a*b*(y+1) ≤ c*(b*x+a)) (hy : d*z=a*y)
    (ht : d*b*x ≤ d*b*z) (hb : b ≤ c) (ha : a ≤ x) :
    (d*b+b)*x ≤ c*(b+1)*x := by
  have eq := congrArg (fun u => u*b) hy
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ha
  have aux := Nat.mul_le_mul_right i hb
  subst x
  grind

/-- The largest additive part is obtained by putting the odd steps last. -/
theorem affine_bound (x t : Nat) :
    2^t * 2^(odd t x) * (run t x + 1) ≤
    3^(odd t x) * (2^(odd t x) * x + 2^t) := by
  induction t with
  | zero => simp [odd,run]
  | succ t ih =>
    rw [next_run,odd_add,show odd 1 (run t x) = run t x % 2 from
      Nat.zero_add _, Nat.pow_succ]
    let y := run t x
    by_cases hp : y%2=0
    · have cnt : run t x % 2 = 0 := hp
      rw [cnt,Nat.add_zero]
      have even : 2*T (run t x) = run t x := by rw [T,if_pos cnt]; omega
      have a := Nat.mul_le_mul_left (2^t) (Nat.pow_le_pow_left
        (show 2 ≤ 3 by decide) (odd t x))
      exact pass_even ih even a
    · have cnt : run t x % 2 = 1 := by change y%2 = 1; omega
      rw [cnt,Nat.pow_succ 2 (odd t x),Nat.pow_succ 3 (odd t x)]
      have eo : 2*T (run t x) = 3*run t x+1 := by rw [T,if_neg hp]; omega
      exact pass_odd ih eo

/-- For a new odd-gap representative, the input already covers all bits
through the last odd departure. Only powers of two follow that departure. -/
theorem new_bound {x p t : Nat} (fresh : 2^p ≤ x)
    (above : x ≤ run t x) (count : odd t x = odd p x)
    (evens : 2^t * run t x = 2^p * run p x) :
    2^t * 2^(odd t x) + 2^(odd t x) ≤ 3^(odd t x) * (2^(odd t x) + 1) := by
  have pos : 0 < x := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) fresh
  have b := affine_bound x p
  rw [← count] at b
  have a := Nat.mul_le_mul_left (2^t * 2^(odd t x)) above
  exact Nat.le_of_mul_le_mul_right (finish b evens a
    (Nat.pow_le_pow_left (by decide) _) fresh) pos

theorem new_prefix {x p t : Nat} (fresh : 2^p ≤ x)
    (above : x ≤ run t x) (count : odd t x = odd p x)
    (evens : 2^t * run t x = 2^p * run p x) :
    2^t < 2*3^(odd t x) := by
  have h := new_bound fresh above count evens
  have pos : 0 < 2^(odd t x) := Nat.pow_pos (by decide)
  have u : 2^(odd t x)+1 ≤ 2^(odd t x)*2 := by omega
  have a := Nat.mul_le_mul_left (3^(odd t x)) u
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(odd t x))
  rw [Nat.mul_comm 2 (3^_), Nat.mul_assoc, Nat.mul_comm 2 (2^_)]
  omega

private theorem power_gate {k a u : Nat} (odd : u%2 = 1) :
    2^k ∣ 2^a*u ↔ k ≤ a := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro high
    have b := Nat.dvd_trans (Nat.pow_dvd_pow 2 high) h
    rw [Nat.pow_succ] at b
    have d : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) b
    omega
  intro h
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right _ _)

/-- One divisibility decides loss on the next full odd gap. -/
theorem drop_iff {x v w a b : Nat}
    (gap : 3*v+1 = 2^a*w) (od : w%2 = 1)
    (low : 2^b*x ≤ 3*v+1) (hi : 3*v+1 < 2^(b+1)*x) :
    w < x ↔ 2^(b+1) ∣ 3*v+1 := by
  rw [gap,power_gate od]
  rw [gap] at low hi
  constructor
  · intro drop
    apply Nat.le_of_not_gt
    intro bad
    have a1 := Nat.mul_le_mul_right x (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show a ≤ b by omega))
    have a2 := Nat.mul_lt_mul_of_pos_left drop (show 0 < 2^a from Nat.pow_pos (by decide))
    omega
  intro big
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hi
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)))

/-- A prefix with no drop gives exactly the same full criterion,
even if it need not be clear of smaller paths yet. -/
theorem above_iff :
    (∀ x, 0 < x → HitsOne x) ↔ ¬∃ x, 1 < x ∧ ∀ n, Above x n := by
  constructor
  · rintro all ⟨x,hx,h⟩
    obtain ⟨i,e⟩ := all x (by omega)
    have le := h i i (Nat.le_refl _)
    omega
  intro none
  apply all_iff.mpr
  rintro ⟨x,hx,h⟩
  exact none ⟨x,hx,fun n => clear_above (by omega) (h n)⟩

theorem first_loss {x n m : Nat} (xp : 0 < x) (fromHere : Clear x n)
    (blocked : ¬Clear x m) :
    ∃ k, n ≤ k ∧ k < m ∧ Clear x k ∧
      (run (k+1) x < x ∨ Entry x k ∨ Join x k) := by
  induction m with
  | zero => exact False.elim (blocked (clear_mono fromHere (Nat.zero_le _)))
  | succ m ih =>
    by_cases h : Clear x m
    · have mn : n ≤ m := Nat.le_of_not_gt (fun e => blocked (clear_mono fromHere e))
      exact ⟨m,mn,Nat.lt_succ_self m,h,(loss_iff xp h).mp blocked⟩
    obtain ⟨k,a,b,c,d⟩ := ih h
    exact ⟨k,a,by omega,c,d⟩

/-- The odd departure count in the first b bits places a start in
exactly one group of newly selected representatives. -/
theorem octave {x b t p : Nat} (lo : 2^b ≤ x) (hi : x < 2^(b+1)) :
    (2^p ≤ x ∧ x < 2^(t+1)) ↔ p ≤ b ∧ b ≤ t := by
  have le (i j : Nat) (e : 2^i < 2^(j+1)) : i ≤ j :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e)
  constructor
  · rintro ⟨a,c⟩
    exact ⟨le _ _ (Nat.lt_of_le_of_lt a hi),le _ _ (Nat.lt_of_le_of_lt lo c)⟩
  rintro ⟨a,c⟩
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) a) lo,
    Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ c))⟩

theorem count_mono (x : Nat) {a b : Nat} (h : a ≤ b) : odd a x ≤ odd b x := by
  have e := odd_add a (b-a) x
  rw [Nat.add_sub_of_le h] at e
  omega

theorem octave_count {x b t p : Nat} (lo : 2^b ≤ x) (hi : x < 2^(b+1))
    (first : 2^p ≤ x) (last : x < 2^(t+1)) (noOdd : odd t x = odd p x) :
    odd b x = odd t x := by
  have d := (octave lo hi).mp ⟨first,last⟩
  have a := count_mono x d.1
  have c := count_mono x d.2
  omega

end Collatz.RestartStudy.FirstLoss
