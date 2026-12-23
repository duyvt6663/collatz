import Std

/-!
The first two possible spacings on the list `X i x = 3^i (x+1) - 1`.
The trajectory identities below have no hypotheses about convergence.
-/

namespace Collatz.RestartStudy.ShortReversal

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1) / 2

def run : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => run t (T x)

def odd : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => odd t (T x) + x % 2

def X (i x : Nat) : Nat := 3^i * (x+1) - 1

/-- State and odd count agree once the right-hand tag starts one ahead. -/
def Align (t x y : Nat) : Prop :=
  run t x = run t y ∧ odd t x = odd t y + 1

private theorem evenAlign (x : Nat) (hx : x % 2 = 0) :
    Align 2 x (3*x+2) ∨ Align 2 (3*x+2) (9*x+8) := by
  have h0 : T x = x/2 := by simp [T, hx]
  have h1 : T (3*x+2) = 3*(x/2)+1 := by unfold T; split <;> omega
  have h2 : T (9*x+8) = 9*(x/2)+4 := by unfold T; split <;> omega
  by_cases hz : x/2 % 2 = 0
  · right
    simp only [Align, run, odd, h1, h2]
    unfold T
    split <;> split <;> omega
  · left
    simp only [Align, run, odd, h0, h1]
    unfold T
    split <;> split <;> omega

private theorem oddAlign (x : Nat) (hx : x % 2 = 1) (t : Nat)
    (h : Align t (T x) (3*T x+2) ∨ Align t (3*T x+2) (9*T x+8)) :
    Align (t+1) x (3*x+2) ∨ Align (t+1) (3*x+2) (9*x+8) := by
  have h1 : T (3*x+2) = 3*T x+2 := by unfold T; split <;> split <;> omega
  have h2 : T (9*x+8) = 9*T x+8 := by unfold T; split <;> split <;> omega
  simp only [Align, run, odd, h1, h2] at *
  rcases h with h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact .inr ⟨h.1, by omega⟩

/-- Strip powers of two from a factor of x+1, keeping the other factor odd. -/
private theorem strip (n a x : Nat) (ha : a % 2 = 1) (e : x+1 = n*a) :
    ∃ t, Align t x (3*x+2) ∨ Align t (3*x+2) (9*x+8) := by
  induction n using Nat.strongRecOn generalizing a x with
  | ind n ih =>
    by_cases hx : x%2 = 0
    · exact ⟨2, evenAlign x hx⟩
    have hn : n%2 = 0 := by
      have b := congrArg (fun j => j % 2) e
      change (x+1)%2 = n*a%2 at b
      rw [Nat.mul_mod, ha, Nat.mul_one] at b
      omega
    have pos : n ≠ 0 := by intro hz; simp [hz] at e
    have he : T x + 1 = (n/2)*(3*a) := by
      have b := calc
        x+1 = n*a := e
        _ = 2*((n/2)*a) := by rw [← Nat.mul_assoc, show 2*(n/2) = n by omega]
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    obtain ⟨t,h⟩ := ih (n/2) (by omega) (3*a) (T x) (by omega) he
    exact ⟨t+1, oddAlign x (by omega) t h⟩

theorem spacing_one_alignment (x : Nat) :
    ∃ t, Align t (X 0 x) (X 1 x) ∨ Align t (X 1 x) (X 2 x) := by
  have h0 : X 0 x = x := by change 1 * (x+1) - 1 = x; omega
  have h1 : X 1 x = 3*x+2 := by change 3 * (x+1) - 1 = _; omega
  have h2 : X 2 x = 9*x+8 := by change 9 * (x+1) - 1 = _; omega
  rw [h0,h1,h2]
  exact strip (x+1) 1 x rfl (by omega)

/-- A length-t word fixes its odd count and the affine dependence on the
untouched quotient. The base x need not be less than 2^t. -/
theorem lift (t x z : Nat) :
    run t (x+2^t*z) = run t x + 3^(odd t x)*z ∧
    odd t (x+2^t*z) = odd t x := by
  induction t generalizing x z with
  | zero => simp [run, odd]
  | succ t ih =>
    have scale : 2^(t+1)*z = 2*(2^t*z) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^t) 2, Nat.mul_assoc]
    have par : (x+2^(t+1)*z)%2 = x%2 := by rw [scale]; omega
    have step : T (x+2^(t+1)*z) = T x + 2^t*(3^(x%2)*z) := by
      unfold T
      rw [par,scale]
      split
      · next h => rw [h, Nat.pow_zero, Nat.one_mul]; omega
      · rw [show x%2 = 1 by omega, Nat.pow_one, Nat.mul_left_comm (2^t) 3]
        omega
    obtain ⟨val, cnt⟩ := ih (T x) (3^(x%2)*z)
    simp only [run, odd, step, par, val, cnt]
    rw [Nat.pow_add, Nat.mul_assoc]
    exact ⟨rfl, trivial⟩

def start (z : Nat) : Nat := 65536*z + 56444

def target (z : Nat) : Nat := 6561*z + 5651

private theorem certificate (i base slope count endpoint : Nat)
    (h : ∀ z, X i (start z) = base + 2^16*(slope*z))
    (e : run 16 base = endpoint)
    (o : odd 16 base + i = count)
    (s : slope = 3^i) (z : Nat) :
    run 16 (X i (start z)) = endpoint + 3^count*z ∧
    odd 16 (X i (start z)) + i = count := by
  rw [h]
  obtain ⟨hval, hcnt⟩ := lift 16 base (slope*z)
  rw [hval,hcnt,e,s,← o,Nat.pow_add,Nat.mul_assoc]
  exact ⟨rfl,rfl⟩

theorem spacing_two_certificate (z : Nat) :
    run 16 (X 0 (start z)) = 3*target z+2 ∧
    run 16 (X 1 (start z)) = target z ∧
    run 16 (X 2 (start z)) = target z ∧
    run 16 (X 3 (start z)) = 3*target z+2 ∧
    run 16 (X 4 (start z)) = 3*target z+2 ∧
    odd 16 (X 0 (start z)) + 0 = 9 ∧
    odd 16 (X 1 (start z)) + 1 = 8 ∧
    odd 16 (X 2 (start z)) + 2 = 8 ∧
    odd 16 (X 3 (start z)) + 3 = 9 ∧
    odd 16 (X 4 (start z)) + 4 = 9 := by
  obtain ⟨a,ta⟩ := certificate 0 56444 1 9 16955
    (by intro w; unfold X start; omega) rfl rfl rfl z
  obtain ⟨b,tb⟩ := certificate 1 169334 3 8 5651
    (by intro w; unfold X start; omega) rfl rfl rfl z
  obtain ⟨c,tc⟩ := certificate 2 508004 9 8 5651
    (by intro w; unfold X start; omega) rfl rfl rfl z
  obtain ⟨d,td⟩ := certificate 3 1524014 27 9 16955
    (by intro w; unfold X start; omega) rfl rfl rfl z
  obtain ⟨e,te⟩ := certificate 4 4572044 81 9 16955
    (by intro w; unfold X start; omega) rfl rfl rfl z
  have lo : 5651 + 3^8*z = target z := by unfold target; omega
  have hi : 16955 + 3^9*z = 3*target z+2 := by unfold target; omega
  exact ⟨a.trans hi, b.trans lo, c.trans lo, d.trans hi, e.trans hi, ta,tb,tc,td,te⟩

variable {α : Sort _} {c : Nat → α}

def Alternates (c : Nat → α) (x i j k : Nat) : Prop :=
  c (X i x) = c (X k x) ∧ c (X i x) ≠ c (X j x)

theorem run_label (hc : ∀ n, c n = c (T n)) (t x : Nat) :
    c x = c (run t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact (hc x).trans (ih (T x))

theorem spacing_one (hc : ∀ n, c n = c (T n)) (x : Nat) :
    ¬ Alternates c x 0 1 2 := by
  have joined {t a b : Nat} (h : Align t a b) : c a = c b :=
    (run_label hc t a).trans ((congrArg c h.1).trans (run_label hc t b).symm)
  rintro ⟨outer, diff⟩
  obtain ⟨t, h | h⟩ := spacing_one_alignment x
  · exact diff (joined h)
  · exact diff (outer.trans (joined h).symm)

theorem five_labels (hc : ∀ n, c n = c (T n)) (z : Nat) :
    c (X 0 (start z)) = c (3*target z+2) ∧
    c (X 1 (start z)) = c (target z) ∧
    c (X 2 (start z)) = c (target z) ∧
    c (X 3 (start z)) = c (3*target z+2) ∧
    c (X 4 (start z)) = c (3*target z+2) := by
  obtain ⟨a,b,d,e,f,_⟩ := spacing_two_certificate z
  have lab {x y : Nat} (h : run 16 x = y) : c x = c y :=
    (run_label hc 16 x).trans (congrArg c h)
  exact ⟨lab a, lab b, lab d, lab e, lab f⟩

theorem spacing_two_iff (hc : ∀ n, c n = c (T n)) (z : Nat) :
    Alternates c (start z) 0 2 4 ↔ c (3*target z+2) ≠ c (target z) := by
  obtain ⟨a,_,d,_,f⟩ := five_labels hc z
  simp [Alternates,a,d,f]

theorem shortest_run_iff (hc : ∀ n, c n = c (T n)) (z : Nat) :
    Alternates c (start z) 0 1 3 ↔ c (3*target z+2) ≠ c (target z) := by
  obtain ⟨a,b,_,e,_⟩ := five_labels hc z
  simp [Alternates,a,b,e]

def HitsOne (x : Nat) : Prop := ∃ t, run t x = 1

theorem hits_invariant (x : Nat) : HitsOne x = HitsOne (T x) := by
  apply propext
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | zero =>
      change x = 1 at h
      subst x
      exact ⟨1, rfl⟩
    | succ t => exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨t+1,h⟩

def Fails (x : Nat) : Prop := ¬ HitsOne x

theorem fails_invariant (x : Nat) : Fails x = Fails (T x) :=
  congrArg Not (hits_invariant x)

theorem no_alternating_failures (x : Nat) : ¬ Alternates Fails x 0 1 2 :=
  spacing_one fails_invariant x

theorem alternating_failures_iff (z : Nat) :
    Alternates Fails (start z) 0 2 4 ↔ Fails (3*target z+2) ≠ Fails (target z) :=
  spacing_two_iff fails_invariant z

end Collatz.RestartStudy.ShortReversal
