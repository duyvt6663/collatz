import Relaunch.FirstLoss

/-!
A finite separation for the sampled inverse operator. Every orbit without
a hit contracts the displayed ratio. After arrival at one the ratio grows
by 49/48 every two dates. This module also proves the uniform budget test.
-/
namespace Collatz.RestartStudy.PositiveSample
open ShortReversal RankFloor StrictLabel FirstLoss

def top (x n : Nat) := 7^n * run n x
def bot (x n : Nat) := 4^n * 3^odd n x

theorem one_step {x : Nat} (high : 2 < x) :
    36*(7*T x) ≤ 35*((4*3^(x%2))*x) := by
  by_cases h : x%2 = 0
  · simp [T,h]
    omega
  · have a : x%2=1 := by omega
    simp [T,a]
    omega

theorem contracts {x : Nat} (xp : 0 < x) (miss : ¬ HitsOne x) (n : Nat) :
    36^n * top x n ≤ 35^n * bot x n * x := by
  induction n generalizing x with
  | zero => simp [top, bot, run, odd]
  | succ n ih =>
    have high : 2 < x := by
      by_cases t : 2 < x
      · exact t
      have h : x=1 ∨ x=2 := by omega
      rcases h with rfl | rfl
      · exact False.elim (miss ⟨0,rfl⟩)
      · exact False.elim (miss ⟨1,rfl⟩)
    have h := ih (x := T x) (run_pos xp 1) (by rw [← hits_invariant]; exact miss)
    have a : top x (n+1) = 7*top (T x) n := by
      rw [top, top, Nat.pow_succ, run]
      ac_rfl
    have b : bot x (n+1) = (4*3^(x%2))*bot (T x) n := by
      rw [bot, bot, Nat.pow_succ, odd, Nat.pow_add]
      ac_rfl
    rw [a,b,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = 36*7*(36^n * top (T x) n) := by ac_rfl
      _ ≤ 36*7*(35^n*bot (T x) n*T x) := Nat.mul_le_mul_left _ h
      _ = (35^n*bot (T x) n)*(36*(7*T x)) := by ac_rfl
      _ ≤ (35^n*bot (T x) n)*(35*((4*3^(x%2))*x)) :=
        Nat.mul_le_mul_left _ (one_step high)
      _ = _ := by ac_rfl

theorem growth (n : Nat) : n*48^n ≤ 48*49^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Nat.mul_le_mul_right 48 ih
    have p : 48^n ≤ 49^n := Nat.pow_le_pow_left (by decide) _
    rw [Nat.succ_mul, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem growth_large {a n : Nat} (ha : 48*a < n) : a*48^n < 49^n := by
  have p := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide : 0 < 48) (n:=n))
  rw [Nat.mul_assoc 48] at p
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le p (growth n))

theorem periodic {y : Nat} (hy : y=1 ∨ y=2) (j : Nat) :
    run (2*j) y = y ∧ odd (2*j) y = j := by
  induction j with
  | zero => simp [run, odd]
  | succ j ih =>
    rw [Nat.mul_succ, run_add, odd_add, ih.1, ih.2]
    rcases hy with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem after {x i : Nat} (h : run i x = 1 ∨ run i x = 2) (m : Nat) :
    top x (i+2*m) = top x i * 49^m ∧ bot x (i+2*m) = bot x i * 48^m := by
  have a := periodic h m
  constructor
  · unfold top
    rw [run_add, a.1, Nat.pow_add, Nat.pow_mul, show 7^2=49 by decide]
    ac_rfl
  · unfold bot
    rw [odd_add, a.2, Nat.pow_add, Nat.pow_mul, Nat.pow_add,
      show 48 = 4^2*3 by decide, Nat.mul_pow]
    ac_rfl

private theorem large {x i m B : Nat} (h : run i x = 1 ∨ run i x = 2)
    (many : 48*(B*bot x i) < m) : B*bot x (i+2*m) < top x (i+2*m) := by
  have a := after h m
  have pos : 0 < top x i := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  rw [a.1, a.2, ← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (growth_large many) (Nat.le_mul_of_pos_left _ pos)

theorem eventually_large {x : Nat} (hit : HitsOne x) (B : Nat) :
    ∃ t, ∀ n, t ≤ n → B*bot x n < top x n := by
  obtain ⟨i,hi⟩ := hit
  have hj : run (i+1) x = 2 := by rw [run_add, hi]; rfl
  refine ⟨i+2+2*(48*(B*bot x i)+48*(B*bot x (i+1))), ?_⟩
  intro n hn
  let m := (n-i)/2
  have e : n=i+2*m ∨ n=i+1+2*m := by dsimp [m]; omega
  rcases e with e | e
  · rw [e]
    exact large (.inl hi) (by dsimp [m]; omega)
  · rw [e]
    exact large (.inr hj) (by dsimp [m]; omega)

def Test (B n : Nat) : Prop := ∀ x, 0 < x → x ≤ B → B*bot x n < top x n

theorem eventually_test (all : ∀ x, 0 < x → HitsOne x) (B M : Nat) :
    ∃ t, ∀ n, t ≤ n → ∀ x, 0 < x → x ≤ M → B*bot x n < top x n := by
  induction M with
  | zero => exact ⟨0, fun _ _ _ hx he => False.elim (by omega)⟩
  | succ M ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := eventually_large (all (M+1) (by omega)) B
    refine ⟨max i j, ?_⟩
    intro n hn x xp hx
    by_cases e : x=M+1
    · exact e.symm ▸ hj n (by omega)
    exact hi n (by omega) x xp (by omega)

theorem test_iff : (∀ x, 0 < x → HitsOne x) ↔ ∀ B, ∃ n, Test B n := by
  constructor
  · intro all B
    obtain ⟨n,h⟩ := eventually_test all B B
    exact ⟨n,h n (Nat.le_refl _)⟩
  intro ok x xp
  obtain ⟨n,h⟩ := ok x
  apply Classical.byContradiction
  intro miss
  have a := contracts xp miss n
  have b := h x xp (Nat.le_refl _)
  have c := Nat.pow_le_pow_left (by decide : 35 ≤ 36) n
  have q := Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos (by decide : 0 < 35) (n:=n))
  rw [Nat.mul_comm x, ← Nat.mul_assoc] at q
  exact (Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_right _ c) a)) q

end Collatz.RestartStudy.PositiveSample
