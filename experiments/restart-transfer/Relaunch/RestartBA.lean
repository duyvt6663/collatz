import Relaunch.DigitLift

/-! A finite return to BA on either extreme kind of digit interval. -/
namespace Collatz.RestartStudy

private def distanceBA (a high : Bool) (x : Node) : ℕ :=
  if high then x.scale-x.base+(if a then 1 else 0)
  else x.base-(if a then 1 else 0)

private theorem dist_ok {x : Node} (g : Good x) (a high : Bool) :
    0<distanceBA a high x ∧ distanceBA a high x≤x.scale := by
  unfold distanceBA
  unfold Good at g
  split_ifs <;> omega

private theorem dist_step {x y : Node} {a high : Bool} {d : ℕ}
    (g : Good x) (s : Edge x y a d)
    (e : if high then d+1=width a else d=0) :
    width a*distanceBA a high y=(if a then 3 else 9)*distanceBA a high x := by
  have gy := s.good g
  unfold Good at g gy
  unfold Edge val at s
  cases a <;> cases high <;>
    simp only [width,distanceBA,Bool.false_eq_true,if_false,if_true] at e s ⊢
  all_goals
    first
    | rw [show d=7 by omega] at s
    | rw [show d=1 by omega] at s
    | rw [show d=0 by omega] at s
    omega

private theorem scale_ceiling (p : Path) (i : ℕ) :
    (p.node i).scale<2^(4*i+5) := by
  induction i with
  | zero => rw [p.start];decide
  | succ i ih =>
    have e := p.move i
    rw [show 4*(i+1)+5=4*i+5+4 by omega,pow_add,show (2:ℕ)^4=16 by decide]
    unfold Edge at e
    split at e <;> omega

private theorem constant_short (p : Path) {N n : ℕ} (a high : Bool)
    (e : ∀ i<n, if high then p.digit (N+i)+1=width (p.kind (N+i)) else p.digit (N+i)=0)
    (s : ∀ i<n, p.kind (N+i)=a) : n<4*N+5 := by
  let v := fun i => distanceBA a high (p.node (N+i))
  let c : ℕ := if a then 3 else 9
  have step (i : ℕ) (hi : i<n) : width a*v (i+1)=c*v i := by
    have m := p.move (N+i)
    have w := e i hi
    rw [s i hi] at m w
    unfold v
    rw [←Nat.add_assoc]
    exact dist_step (p.good _) m w
  have all (j : ℕ) (l : j≤n) : width a^j*v j=c^j*v 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,mul_assoc,step j l,mul_left_comm,ih (by omega),pow_succ' c,mul_assoc]
  have cop : Nat.Coprime (width a) c := by cases a <;> decide
  have d : width a^n ∣ v 0 := (cop.pow n n).dvd_of_dvd_mul_left ⟨_, (all n le_rfl).symm⟩
  have k : 0<v 0 ∧ v 0≤(p.node N).scale := dist_ok (p.good N) a high
  have b : 2^n<2^(4*N+5) :=
    lt_of_le_of_lt ((Nat.pow_le_pow_left (show 2≤width a by cases a <;> decide) n).trans
      ((Nat.le_of_dvd k.1 d).trans k.2)) (scale_ceiling p N)
  by_contra! bad
  exact b.not_ge (Nat.pow_le_pow_right (by decide) bad)

theorem Path.return_window_30 (p : Path) {N T : ℕ} (m : 30*(N+1)≤T)
    (t : (∀ j, N ≤ j → j < T → p.digit j=0) ∨
      (∀ j, N ≤ j → j < T → p.digit j+1=width (p.kind j))) :
    ∃ j, N ≤ j ∧ j+2≤T ∧ p.kind j=false ∧ p.kind (j+1)=true := by
  obtain ⟨high,e⟩ : ∃ h : Bool, ∀ j, N ≤ j → j < T →
      if h then p.digit j+1=width (p.kind j) else p.digit j=0 := by
    rcases t with u|u
    · exact ⟨false,u⟩
    · exact ⟨true,u⟩
  have first : ∃ i<4*N+5, p.kind (N+i)=false := by
    by_contra! bad
    have all (i : ℕ) (hi : i<4*N+5) : p.kind (N+i)=true := by
      specialize bad i hi
      cases u : p.kind (N+i) <;> simp_all
    exact (Nat.lt_irrefl _) (constant_short p true high (fun i hi => e (N+i) (by omega)
      (by omega)) all)
  obtain ⟨i,hi,k⟩ := first
  by_contra! no
  have tail (j : ℕ) (hj : j<4*(N+i)+5) : p.kind (N+i+j)=false := by
    induction j with
    | zero => exact k
    | succ j ih =>
      have h := no (N+i+j) (by omega) (by omega) (ih (by omega))
      rw [←Nat.add_assoc]
      cases w : p.kind (N+i+j+1) <;> simp_all
  exact (Nat.lt_irrefl _) (constant_short p false high (fun j hj =>
    e (N+i+j) (by omega) (by omega)) tail)

theorem Path.return_window (p : Path) {N T : ℕ} (m : 100*(N+1)≤T)
    (t : (∀ j, N ≤ j → j < T → p.digit j=0) ∨
      (∀ j, N ≤ j → j < T → p.digit j+1=width (p.kind j))) :
    ∃ j, N ≤ j ∧ j+2≤T ∧ p.kind j=false ∧ p.kind (j+1)=true :=
  p.return_window_30 (by omega) t

end Collatz.RestartStudy
