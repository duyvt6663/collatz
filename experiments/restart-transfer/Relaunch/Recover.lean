import Relaunch.Extract

/-! Recover an ordinary path, uniformly bounded at its first integer
    site. The first row B makes that integer a positive multiple of 3. -/
namespace Collatz.RestartStudy.Packet

variable {w : ℕ → Bool} {T : ℤ} {r z : ℕ → ℤ} {H n B : ℕ}

private theorem model_growth (step : Model w z n) (i : ℕ) (le : i≤n) :
    Mul w i * ((z 0).toNat-3) ≤ Den w i * ((z i).toNat-3) := by
  induction i with
  | zero => simp [Mul,Den]
  | succ i ih =>
    have prev := ih (by omega)
    have edge := step i le
    have bound : factor (w i) * ((z i).toNat-3) ≤
        width (w i) * ((z (i+1)).toNat-3) := by
      cases o : w i <;>
        simp only [o,factor,width,Bool.false_eq_true,if_false,if_true] at edge ⊢ <;> omega
    rw [Mul,Den,Nat.mul_comm (Mul w i),Nat.mul_assoc,Nat.mul_assoc]
    have t := Nat.mul_le_mul_left (factor (w i)) prev
    rw [Nat.mul_left_comm (factor (w i)) (Den w i)] at t
    exact t.trans (Nat.mul_le_mul_left _ bound)

/-- The row at i+1 is read from the ordinary state at date i. -/
def Realizes (w : ℕ → Bool) (y n : ℕ) :=
  ∀ i<n, Allowed (nextU^[i] y) ∧ w (i+1)=decide (nextU^[i] y%2=1)

theorem Dense.recover (h : Dense T H r (n+1)) (a : Consistent w T r (n+1))
    (room : Room T H (n+1)) (first : w 0=false)
    (cap : H*Den w (n+1) ≤ B*Mul w (n+1)) :
    ∃ y : ℕ, 3≤y ∧ y≤2*(B+1) ∧ 3 ∣ y ∧ Realizes w y n := by
  obtain ⟨z,m,fit,_⟩ := h.extract a room first
  have start := m 0 (by omega)
  simp only [first,Bool.false_eq_true,if_false,zero_add] at start
  have low := (fit 0 (by omega)).1
  have high : (z 0).toNat-3 ≤ 3*B := by
    have h₁ := model_growth m (n+1) le_rfl
    have h₂ := fit (n+1) le_rfl
    apply Nat.le_of_mul_le_mul_left _ (Mul_pos w (n+1))
    calc
      _ ≤ Den w (n+1) * (3*H) := h₁.trans (Nat.mul_le_mul_left _ (by omega))
      _ = 3*(H*Den w (n+1)) := by ring
      _ ≤ 3*(B*Mul w (n+1)) := Nat.mul_le_mul_left _ cap
      _ = _ := by ring
  let x (i : ℕ) := (z (i+1)).toNat/3
  have eq (i : ℕ) (le : i≤n) : z (i+1)=3*(x i:ℤ) := by
    have step := m i (by omega)
    have := fit (i+1) (by omega)
    unfold x
    split at step <;> omega
  have good (i : ℕ) (l : i<n) :
      Allowed (x i) ∧ w (i+1)=decide (x i%2=1) ∧ nextU (x i)=x (i+1) := by
    have step := m (i+1) (by omega)
    rw [eq i (by omega),eq (i+1) (by omega)] at step
    cases o : w (i+1) <;> simp only [o,Bool.false_eq_true,if_false,if_true] at step
    · have z' : x i%2≠1 := by omega
      exact ⟨Or.inr (by omega),(decide_eq_false z').symm,by rw [nextU,if_neg z'];omega⟩
    · have z' : x i%2=1 := by omega
      exact ⟨Or.inl z',(decide_eq_true z').symm,by rw [nextU,if_pos z'];omega⟩
  have iter (i : ℕ) (l : i≤n) : nextU^[i] (x 0)=x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),(good i (by omega)).2.2]
  have eq0 := eq 0 (by omega)
  simp only [zero_add] at eq0
  refine ⟨x 0,by omega,by omega,by omega,?_⟩
  intro i l
  rw [iter i (by omega)]
  exact ⟨(good i l).1,(good i l).2.1⟩

/-- The choices of words, precisions and residues can all vary with depth. -/
def Passes (B n : ℕ) :=
  ∃ (w : ℕ → Bool) (T : ℤ) (H : ℕ) (r : ℕ → ℤ),
    w 0=false ∧ Room T H (n+1) ∧ H*Den w (n+1) ≤ B*Mul w (n+1) ∧
    Consistent w T r (n+1) ∧ Dense T H r (n+1)

theorem unbounded_passes {B : ℕ} (ok : ∀ N, ∃ n≥N, Passes B n) :
    ∃ y : ℕ, 3≤y ∧ y≤2*(B+1) ∧ 3 ∣ y ∧ Survives y := by
  by_contra! bad
  have stop (j : ℕ) : ∃ N, ∀ y≤j, 3≤y → y≤2*(B+1) → 3 ∣ y →
      ∃ i<N, ¬Allowed (nextU^[i] y) := by
    induction j with
    | zero => exact ⟨0,by intro y a b;omega⟩
    | succ j ih =>
      obtain ⟨N,h⟩ := ih
      by_cases b : 3≤j+1 ∧ j+1≤2*(B+1) ∧ 3 ∣ j+1
      · have f := bad _ b.1 b.2.1 b.2.2
        unfold Survives at f
        push Not at f
        obtain ⟨i,g⟩ := f
        refine ⟨N+i+1,fun y l p v w => ?_⟩
        rcases eq_or_lt_of_le l with e|e
        · subst y;exact ⟨i,by omega,g⟩
        obtain ⟨u,t,r⟩ := h y (by omega) p v w
        exact ⟨u,by omega,r⟩
      · exact ⟨N,fun y l p v w => h y (by omega) p v w⟩
  obtain ⟨N,h⟩ := stop (2*(B+1))
  obtain ⟨n,l,w,T,H,r,first,room,cap,a,d⟩ := ok N
  obtain ⟨y,p,v,f,t⟩ := d.recover a room first cap
  obtain ⟨i,u,r'⟩ := h y v p v f
  exact r' (t i (by omega)).1

end Collatz.RestartStudy.Packet
