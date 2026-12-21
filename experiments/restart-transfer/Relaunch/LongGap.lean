import Relaunch.JumpCount

/-! A quantitative jump guarantee from one long inter-return gap. -/
namespace Collatz.RestartStudy

open private deviation deviation_step from Relaunch.DigitLift

def InitialRun (p : Path) (a : ℕ) := ∀ j<a, p.kind j=true

def EvenRun (p : Path) (a b : ℕ) := ∀ j<b, p.kind (a+j)=false

private theorem a_form {p : Path} {a : ℕ} (h : InitialRun p a) :
    (p.node a).scale=27*3^a ∧ 3^(a+1) ∣ (p.node a).base-1 := by
  induction a with
  | zero => rw [p.start];decide
  | succ a ih =>
    obtain ⟨e,f⟩ := ih (fun i k => h i (by omega))
    have t := p.move a
    rw [h a (by omega)] at t
    simp only [Edge,if_true,val] at t
    have u := (p.good a).1
    have v := (p.good (a+1)).1
    rw [e] at t
    refine ⟨by rw [t.2.1,pow_succ];ring,?_⟩
    apply ((show Nat.Coprime 3 2 by decide).pow_left _).dvd_of_dvd_mul_left
    have d : 3^(a+1) ∣ (p.node a).base-1+27*3^a*p.digit a := by
      apply Nat.dvd_add f
      rw [pow_succ]
      exact dvd_mul_of_dvd_left (by exact ⟨9,by ring⟩) _
    rw [pow_succ' 3 (a+1),show 2*((p.node (a+1)).base-1)=
      3*((p.node a).base-1+27*3^a*p.digit a) by omega]
    exact Nat.mul_dvd_mul_left 3 d

theorem initial_jumps {p : Path} {a : ℕ} (h : InitialRun p a) : Jumps p a a := by
  induction a with
  | zero => trivial
  | succ a ih =>
    have pre : InitialRun p a := fun i k => h i (by omega)
    refine ⟨a,(by omega),ih pre,?_⟩
    have t := p.move a
    rw [h a (by omega)] at t ⊢
    simp only [Edge,val,width,Gentle,if_true] at t ⊢
    have g := p.good a
    unfold Good at g
    obtain ⟨eq,dv⟩ := a_form pre
    have q : 0<3^a := by positivity
    have odd : 3^a%2=1 := by rw [Nat.pow_mod];simp
    have oddq : 3^(a+1)%2=1 := by rw [Nat.pow_mod];simp
    rcases (show p.digit a=0 ∨ p.digit a=1 by omega) with e|e
    · rw [e,mul_zero] at t
      have d := (show Nat.Coprime (3^(a+1)) 2 from
        (show Nat.Coprime 3 2 by decide).pow_left _).mul_dvd_of_dvd_of_dvd dv
          (show 2 ∣ (p.node a).base-1 by omega)
      have b := Nat.le_of_dvd (by omega : 0 < (p.node a).base-1) d
      rw [pow_succ] at b
      omega
    · rw [e,mul_one] at t
      have ds : 3^(a+1) ∣ (p.node a).scale := by
        rw [eq,pow_succ];exact ⟨9,by ring⟩
      have d := ((show Nat.Coprime 3 2 by decide).pow_left (a+1)).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_sub ds dv) (show 2 ∣ (p.node a).scale-((p.node a).base-1) by omega)
      have b := Nat.le_of_dvd (by omega : 0 < (p.node a).scale-((p.node a).base-1)) d
      rw [pow_succ] at b
      omega

private theorem b_factor {p : Path} {a b : ℕ} (h : EvenRun p a b) :
    (p.node (a+b)).scale=9^b*(p.node a).scale ∧ 9^b ∣ (p.node (a+b)).base := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨s,u⟩ := ih (fun i k => h i (by omega))
    have t := p.move (a+b)
    rw [h b (by omega)] at t
    simp only [Edge,Bool.false_eq_true,if_false,val] at t
    rw [←Nat.add_assoc]
    refine ⟨by rw [t.2.1,s,pow_succ'];ring,?_⟩
    apply ((show Nat.Coprime 9 8 by decide).pow_left _).dvd_of_dvd_mul_left
    rw [t.2.2,s,pow_succ']
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_add u (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))

private theorem b_same {p : Path} {j : ℕ}
    (x : p.kind j=false) (y : p.kind (j+1)=false)
    (f : Gentle (p.node j) (p.node (j+1)) (p.kind j))
    (g : Gentle (p.node (j+1)) (p.node (j+2)) (p.kind (j+1))) :
    p.digit j=p.digit (j+1) := by
  have s := p.move j
  have t := p.move (j+1)
  simp only [Edge,Gentle,val,x,y,Bool.false_eq_true,if_false] at s t f g
  rw [show j+2=j+1+1 by omega,t.2.1] at g
  rw [s.2.1,Nat.mul_right_comm 9 (p.node j).scale] at t
  have b := (p.good j).2.1
  rcases lt_trichotomy (p.digit j) (p.digit (j+1)) with h|h|h
  · have u := Nat.mul_le_mul_left (p.node j).scale (show p.digit j+1≤p.digit (j+1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at u
    rw [Nat.mul_assoc 9 (p.digit (j+1)),Nat.mul_comm (p.digit (j+1))] at t
    omega
  · exact h
  · have u := Nat.mul_le_mul_left (p.node j).scale (show p.digit (j+1)+1≤p.digit j by omega)
    rw [Nat.mul_add,Nat.mul_one] at u
    rw [Nat.mul_assoc 9 (p.digit (j+1)),Nat.mul_comm (p.digit (j+1))] at t
    omega

theorem b_jump {p : Path} {a b : ℕ} (s : InitialRun p a) (h : EvenRun p a b)
    (i : ℕ) (room : i+(a+3)≤b) :
    ∃ j, a+i ≤ j ∧ j < a+i+(a+3) ∧
      ¬Gentle (p.node j) (p.node (j+1)) (p.kind j) := by
  by_contra! calm
  let N := a+i
  let m := a+3
  let d := p.digit N
  have row (j : ℕ) (lo : N≤j) (hi : j<N+m) : p.kind j=false := by
    obtain ⟨k,rfl⟩ : ∃ k, j=a+k := ⟨j-a,by unfold N at lo;omega⟩
    exact h k (by unfold N m at hi;omega)
  have fix (j : ℕ) (lo : N≤j) (hi : j<N+m) : p.digit j=d := by
    induction j,lo using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have u := b_same (row j hj (by omega)) (row (j+1) (by omega) hi)
        (calm j hj (by change j<N+m;omega)) (calm (j+1) (by change N≤j+1;omega) hi)
      exact u.symm.trans (ih (by omega))
  have edge (j : ℕ) (lo : N≤j) (hi : j<N+m) : Edge (p.node j) (p.node (j+1)) false d := by
    have t := p.move j
    rwa [row j lo hi,fix j lo hi] at t
  let z := deviation (p.node N) d
  have climb (n : ℕ) (le : n≤m) : 8^n*deviation (p.node (N+n)) d=9^n*z := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have e := deviation_step (edge (N+n) (by omega) (by omega))
      rw [←Nat.add_assoc,pow_succ 8,Nat.mul_assoc,e,Nat.mul_left_comm,ih (by omega),
        pow_succ' 9,Nat.mul_assoc]
  have dv : 8^m ∣ z :=
    ((show Nat.Coprime 8 9 by decide).pow m m).dvd_of_dvd_mul_left ⟨_,(climb m le_rfl).symm⟩
  have E := (edge N le_rfl (by unfold m;omega)).1
  change d < 8 at E
  have g := p.good N
  unfold Good at g
  have pos : 0<z := by
    by_contra! bad
    unfold z deviation at bad
    have t : d*(p.node N).scale = 7*(p.node N).base := by omega
    have k := (p.scale N).2.dvd_of_dvd_mul_right (show 7 ∣ d*(p.node N).scale from ⟨_,t⟩)
    have l : d<7 := Nat.lt_of_mul_lt_mul_right
      (show d*(p.node N).scale < 7*(p.node N).scale by rw [t];omega)
    rw [show d=0 by omega,Nat.zero_mul] at t
    omega
  have data := b_factor (p:=p) (a:=a) (b:=i) (fun j t => h j (by omega))
  have scale : (p.node N).scale=9^i*(27*3^a) := data.1.trans (by rw [(a_form s).1])
  have dz : 9^i ∣ z := by
    have e : 9^i ∣ 7*(p.node N).base := dvd_mul_of_dvd_right data.2 _
    have f : 9^i ∣ d*(p.node N).scale := dvd_mul_of_dvd_right ⟨_,scale⟩ _
    exact Nat.dvd_add (Nat.dvd_sub e f) (Nat.dvd_sub f e)
  have le := Nat.le_of_dvd pos
    (((show Nat.Coprime 9 8 by decide).pow i m).mul_dvd_of_dvd_of_dvd dz dv)
  have bound : z ≤ 7*(p.node N).scale := by
    have e := Nat.mul_le_mul_right (p.node N).scale (show d≤7 by omega)
    unfold z deviation;omega
  rw [scale,mul_left_comm 7] at bound
  have e := Nat.le_of_mul_le_mul_left (le.trans bound) (by positivity : 0<9^i)
  unfold m at e
  rw [pow_add] at e
  have y := Nat.pow_le_pow_left (by decide : 3≤8) a
  have l : 0<3^a := by positivity
  omega

theorem prefix_jumps {p : Path} {a b : ℕ} (s : InitialRun p a) (h : EvenRun p a b)
    (n : ℕ) (room : n*(a+3)≤b) :
    Jumps p (a+n) (a+n*(a+3)) := by
  induction n with
  | zero => simpa using initial_jumps s
  | succ n ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨j,lo,hi,jump⟩ := b_jump s h (n*(a+3)) room
    rw [Nat.succ_mul]
    exact ⟨j,by omega,(ih (by omega)).widen lo,jump⟩

theorem quadratic_jumps {p : Path} {a b : ℕ} (s : InitialRun p a) (h : EvenRun p a b)
    (k : ℕ) (long : k^2+8*k+4 < 4*(a+b+1)) :
    Jumps p k ((k^2+8*k+4)/4) := by
  by_cases l : k≤a
  · have pre : InitialRun p k := fun j t => s j (by omega)
    exact (initial_jumps pre).widen (by omega)
  obtain ⟨n,rfl⟩ : ∃ n, k=a+n := ⟨k-a,by omega⟩
  have q : 4*(a+n*(a+3)) ≤ (a+n)^2+8*(a+n)+4 := by
    have sq : (0:ℤ) ≤ ((a:ℤ)-(n:ℤ)+2)^2 := sq_nonneg _
    zify
    linarith
  exact (prefix_jumps s h n (by omega)).widen (by omega)

end Collatz.RestartStudy
