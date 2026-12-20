import Relaunch.LargeJumps
import Relaunch.Restart

/-! Effective finite horizon for the normalized jump criterion. -/
namespace Collatz.RestartStudy

def mark (p : Path) (i : ℕ) := center (p.kind i) (p.digit i)

def Calm (p : Path) (N M : ℕ) : Prop :=
  ∀ j, N≤j → j≤M → Gentle (p.node j) (p.node (j+1)) (p.kind j)

private theorem large (p : Path) {j : ℕ} (l : 3≤j) : 270≤(p.node j).scale := by
  have := (p.scale_bound j).1
  have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) l
  omega

theorem Path.alternating_length (p : Path) (k d f n : ℕ)
    (a : (d=0 ∧ f=1) ∨ (d=1 ∧ f=6))
    (q : ∀ i<n, Edge (p.node (k+2*i)) (p.node (k+2*i+1)) true d ∧
         Edge (p.node (k+2*i+1)) (p.node (k+2*i+2)) false f) :
    n < k+4 := by
  let z := offset (p.node k) (22+121*d)
  have climb (i : ℕ) (l : i≤n) :
      16^i*offset (p.node (k+2*i)) (22+121*d)=27^i*z := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have r := q i (by omega)
      have e := alternating_step r.1 r.2 a
      rw [show k+2*(i+1)=k+2*i+2 by omega,pow_succ 16,Nat.mul_assoc,e,
        Nat.mul_left_comm,ih (by omega),pow_succ' 27,Nat.mul_assoc]
  have dv : 16^n∣z :=
    ((show Nat.Coprime 16 27 by decide).pow n n).dvd_of_dvd_mul_left
      ⟨_,(climb n le_rfl).symm⟩
  have le := Nat.le_of_dvd (offset_pos _ d) dv
  have zlt : z < 16^(k+4) := by
    have s := p.scale_bound k
    have r := (p.good k).2.1
    have := Nat.pow_le_pow_right (by decide : 0<(16:ℕ)) (show 0≤k by omega)
    rw [pow_zero] at this
    unfold z offset
    rw [pow_add]
    rcases a with ⟨u,_⟩|⟨u,_⟩ <;> rw [u] <;> omega
  by_contra! bad
  exact zlt.not_ge ((Nat.pow_le_pow_right (by decide) bad).trans le)

theorem Calm.locks {p : Path} {N M : ℕ} (t : Calm p N M)
    (l : 3≤N) (m : 3*N+11≤M) :
    ∃ k, N≤k ∧ k≤3*N+10 ∧ ∀ j, k≤j → j≤M → mark p j=mark p k := by
  have eq : ∃ k, N≤k ∧ k≤3*N+10 ∧ mark p k=mark p (k+1) := by
    by_contra! allNe
    have sw (j : ℕ) (u : N≤j) (v : j≤3*N+10) :=
      (p.move j).pair_rule (p.move (j+1)) (t j u (by omega))
        (t _ (by omega) (by omega)) (large p (by omega)) (large p (by omega)) (allNe j u v)
    obtain ⟨k,L,K,k0⟩ : ∃ k, N≤k ∧ k≤N+1 ∧ p.kind k=true := by
      rcases sw N le_rfl (by omega) with h|h
      · exact ⟨N,le_rfl,by omega,h.1⟩
      · exact ⟨N+1,by omega,le_rfl,h.2.1⟩
    have kd : (p.digit k=0 ∧ p.digit (k+1)=1) ∨
              (p.digit k=1 ∧ p.digit (k+1)=6) := by
      rcases sw k L (by omega) with h|h
      · exact h.2.2
      · simp [k0] at h
    have rep (i : ℕ) (z : i<k+4) :
        p.kind (k+2*i)=true ∧ p.digit (k+2*i)=p.digit k := by
      induction i with
      | zero => simp [k0]
      | succ i ih =>
        obtain ⟨u,v⟩ := ih (by omega)
        rw [show k+2*(i+1)=k+2*i+1+1 by omega]
        rcases sw (k+2*i) (by omega) (by omega) with h|h
        · rcases sw (k+2*i+1) (by omega) (by omega) with f|f
          · have := h.2.1; simp [this] at f
          · exact ⟨f.2.1,by have := h.2.2;have := f.2.2;omega⟩
        · simp [u] at h
    apply (lt_irrefl (k+4))
    apply p.alternating_length k _ _ _ kd
    intro i z
    rcases sw (k+2*i) (by omega) (by omega) with h|h
    · have e := p.move (k+2*i)
      have f := p.move (k+2*i+1)
      rw [h.1,(rep i z).2] at e
      rw [h.2.1,show p.digit (k+2*i+1)=p.digit (k+1) by
        have := h.2.2;have := (rep i z).2;omega] at f
      exact ⟨e,f⟩
    · simp [(rep i z).1] at h
  obtain ⟨k,L,K,h⟩ := eq
  refine ⟨k,L,K,?_⟩
  have stay (j : ℕ) (a : k≤j) (b : j<M) :
      mark p j=mark p k ∧ mark p j=mark p (j+1) := by
    induction j, a using Nat.le_induction with
    | base => exact ⟨rfl,h⟩
    | succ j a ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      refine ⟨v.symm.trans u,?_⟩
      exact (p.move j).triple_rule (p.move (j+1)) (p.move (j+2))
        (t _ (by omega) (by omega)) (t _ (by omega) (by omega)) (t _ (by omega) (by omega))
        (large p (by omega)) (large p (by omega)) (large p (by omega)) v
  intro j u v
  rcases lt_or_eq_of_le u with a|a
  · obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    obtain ⟨f,g⟩ := stay i (by omega) (by omega)
    exact g.symm.trans f
  · rw [a]

private def gap (x : Node) (d : ℕ) :=
  (7*x.base-d*x.scale)+(d*x.scale-7*x.base)

private theorem gap_step {x y : Node} {d : ℕ} (e : Edge x y false d) :
    8*gap y d=9*gap x d := by
  simp only [Edge,val,Bool.false_eq_true,if_false] at e
  unfold gap
  rw [e.2.1,Nat.mul_left_comm d 9,Nat.mul_comm d x.scale]
  omega

theorem Path.even_length (p : Path) (k d n : ℕ)
    (q : ∀ i<n, Edge (p.node (k+i)) (p.node (k+i+1)) false d) :
    3*n<4*k+8 := by
  by_cases nz : n=0
  · omega
  have hd : d<8 := (q 0 (by omega)).1
  let z := gap (p.node k) d
  have climb (i : ℕ) (l : i≤n) : 8^i*gap (p.node (k+i)) d=9^i*z := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have e := gap_step (q i (by omega))
      rw [←Nat.add_assoc,pow_succ 8,Nat.mul_assoc,e,Nat.mul_left_comm,ih (by omega),
        pow_succ' 9,Nat.mul_assoc]
  have dv : 8^n∣z :=
    ((show Nat.Coprime 8 9 by decide).pow n n).dvd_of_dvd_mul_left ⟨_,(climb n le_rfl).symm⟩
  have zg : 0<z := by
    by_contra! zero
    unfold z gap at zero
    have same : d*(p.node k).scale = 7*(p.node k).base := by omega
    have dv7 := (p.scale k).2.dvd_of_dvd_mul_right (show 7 ∣ d*(p.node k).scale from ⟨_,same⟩)
    have g := p.good k
    unfold Good at g
    have l : d<7 := Nat.lt_of_mul_lt_mul_right
      (show d*(p.node k).scale < 7*(p.node k).scale by rw [same];omega)
    rw [show d=0 by omega,Nat.zero_mul] at same
    omega
  have le := Nat.le_of_dvd zg dv
  have bound : z<2^(4*k+8) := by
    have e := (p.scale_bound k).2
    have g := (p.good k).2.1
    have r := Nat.mul_le_mul_right (p.node k).scale (show d≤7 by omega)
    rw [pow_add,pow_mul]
    unfold z gap
    change _ < 16^k*256
    omega
  by_contra! bad
  have cmp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
  rw [pow_mul 2 3 n] at cmp
  exact bound.not_ge (cmp.trans le)

theorem Calm.ends {p : Path} {N M : ℕ} (t : Calm p N M)
    (l : 3≤N) (m : 7*N+26≤M) :
    (∀ j, 3*N+10≤j → j≤M → p.digit j=0) ∨
    (∀ j, 3*N+10≤j → j≤M → p.digit j+1=width (p.kind j)) := by
  obtain ⟨k,L,K,h⟩ := t.locks l (by omega)
  have ends : mark p k=0 ∨ mark p k=7 := by
    by_contra! bad
    have q : ∀ i<M+1-k, Edge (p.node (k+i)) (p.node (k+i+1)) false (mark p k) := by
      intro i u
      have e := p.move (k+i)
      have r := h (k+i) (by omega) (by omega)
      unfold mark at r
      cases a : p.kind (k+i) with
      | false =>
        rw [a] at e r
        change p.digit (k+i)=mark p k at r
        rwa [r] at e
      | true =>
        rw [a] at e r
        have d : p.digit (k+i)<2 := e.1
        change 7*p.digit (k+i)=mark p k at r
        omega
    have := p.even_length k _ _ q
    omega
  rcases ends with a|a
  · left
    intro j u v
    have e := (h j (by omega) v).trans a
    unfold mark center at e
    split at e <;> omega
  · right
    intro j u v
    have e := (h j (by omega) v).trans a
    unfold mark center at e
    unfold width
    cases z : p.kind j <;> rw [z] at e <;>
      simp only [Bool.false_eq_true,if_false,if_true] at e ⊢ <;> omega

private theorem first_two (p : Path) :
    p.node 2=⟨28,243⟩ ∨ p.node 2=⟨477,729⟩ ∨
    p.node 2=⟨67,729⟩ ∨ p.node 2=⟨324,2187⟩ := by
  have h : p.node 1=⟨19,81⟩ ∨ p.node 1=⟨45,243⟩ := by
    have e := p.move 0
    rw [p.start] at e
    generalize p.node 1=y at *
    cases y
    simp only [Edge,val,width,root,Node.mk.injEq] at e ⊢
    split at e <;> omega
  have e := p.move 1
  rcases h with u|u <;> rw [u] at e <;>
    generalize p.node 2=y at * <;> cases y <;>
    simp only [Edge,val,width,Node.mk.injEq] at e ⊢ <;> split at e <;> omega

set_option maxRecDepth 8192 in
theorem Path.early (p : Path) :
    ¬(Gentle (p.node 2) (p.node 3) (p.kind 2) ∧
      Gentle (p.node 3) (p.node 4) (p.kind 3)) := by
  rintro ⟨t,u⟩
  have h : p.node 3=⟨100,2187⟩ := by
    have e := p.move 2
    rcases first_two p with z|z|z|z <;> rw [z] at e t <;>
      generalize p.node 3=y at * <;> cases y <;>
      simp only [Edge,val,width,Gentle,Node.mk.injEq] at e t ⊢ <;>
      split at e <;> simp_all <;> omega
  have e := p.move 3
  rw [h] at e u
  simp only [Edge,val,width,Gentle] at e u
  split at e <;> simp_all <;> omega

theorem Path.blank (p : Path) {N T : ℕ} (m : 7*N+30≤T)
    (t : ∀ j, N≤j → j<T → Gentle (p.node j) (p.node (j+1)) (p.kind j)) :
    (∀ j, 7*N+30≤j → j<T → p.digit j=0) ∨
    (∀ j, 7*N+30≤j → j<T → p.digit j+1=width (p.kind j)) := by
  have l : 3≤N := by
    by_contra! bad
    exact p.early ⟨t 2 (by omega) (by omega), t 3 (by omega) (by omega)⟩
  have r : Calm p N (T-1) := fun j u v => t j u (by omega)
  rcases r.ends l (by omega) with h|h
  · exact Or.inl fun j a b => h j (by omega) (by omega)
  · exact Or.inr fun j a b => h j (by omega) (by omega)

end Collatz.RestartStudy
