import Relaunch.SelectA

namespace Collatz.RestartStudy

def HasVal (p : Path) (i x : ℕ) := ∃ k, val (p.node i) k=x

theorem HasVal.advance {p : Path} {i x : ℕ} (v : HasVal p i x) (l : Allowed x)
    (h : p.kind i=decide (x%2=1)) : HasVal p (i+1) (nextU x) := by
  obtain ⟨k,rfl⟩ := v
  have t := (p.move i).low_digit (p.good i) l h
  have e := ((p.move i).step (k/width (p.kind i))).2
  rw [←t,Nat.mod_add_div] at e
  exact ⟨_,e.symm⟩

theorem HasVal.climb {p : Path} {i A t : ℕ} (v : HasVal p i (1+t*2^A))
    (w : ∀ j<A, p.kind (i+j)=true) : HasVal p (i+A) (1+t*3^A) := by
  induction A generalizing i t with
  | zero => exact v
  | succ A ih =>
    have h : 1+t*2^(A+1)=1+t*2^A*2 := by ring
    have e : nextU (1+t*2^(A+1))=1+t*3*2^A := by
      rw [h,nextU,if_pos (by omega),show t*3*2^A=t*2^A*3 by ring];omega
    have a := v.advance (.inl (by rw [h];omega)) (by
      rw [show p.kind i=true from w 0 (by omega),h]
      symm; apply decide_eq_true; omega)
    rw [e] at a
    rw [show i+(A+1)=i+1+A by omega,pow_succ' 3,←mul_assoc]
    apply ih a
    intro j u
    rw [show i+1+j=i+(j+1) by omega]
    exact w _ (by omega)

theorem HasVal.scaleB {p : Path} {i b t : ℕ} (v : HasVal p i (8^b*t))
    (w : ∀ j<b, p.kind (i+j)=false) : HasVal p (i+b) (9^b*t) := by
  induction b generalizing i t with
  | zero => exact v
  | succ b ih =>
    have h : 8^(b+1)*t=8*(8^b*t) := by ring
    have e : nextU (8^(b+1)*t)=8^b*(9*t) := by
      rw [h,nextU,if_neg (by omega),show 8^b*(9*t)=9*(8^b*t) by ring];omega
    have a := v.advance (.inr (by rw [h];omega)) (by
      rw [show p.kind i=false from w 0 (by omega),h]
      symm; apply decide_eq_false; omega)
    rw [e] at a
    rw [show i+(b+1)=i+1+b by omega,pow_succ 9,mul_assoc]
    apply ih a
    intro j u
    rw [show i+1+j=i+(j+1) by omega]
    exact w _ (by omega)

private theorem low_size (a b y : ℕ)
    (e : 9^b*(1+13*3^a)=8^b*y) : 2^b*nextU y < 27*3^(a+b) := by
  have h : 2*nextU y ≤ 3*y := by rw [nextU];split <;> omega
  have f : 1+13*3^a≤14*3^a := by
    have : 0<3^a := by positivity
    omega
  have q : 2^b*9^b≤8^b*3^b := by
    rw [←mul_pow,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_mul_lt_mul_left (a:=2*8^b)
  calc
    2*8^b*(2^b*nextU y)= 8^b*2^b*(2*nextU y) := by ring
    _ ≤ 8^b*2^b*(3*y) := Nat.mul_le_mul_left _ h
    _ = 3*2^b*(8^b*y) := by ring
    _ = 3*(2^b*9^b)*(1+13*3^a) := by rw [← e];ring
    _ ≤ 3*(8^b*3^b)*(14*3^a) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ q) f
    _ = 42*(8^b*3^(a+b)) := by ring
    _ < 54*(8^b*3^(a+b)) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2*8^b*(27*3^(a+b)) := by ring

private theorem root_case (p : Path) (m : ℕ) : HasVal p 0 (1+39*2^(6*m)) := by
  have b : (2:ℕ)^(6*m)%9=1 := by
    rw [pow_mul,Nat.pow_mod]
    simp
  refine ⟨(1+39*2^(6*m))/27,?_⟩
  rw [p.start];unfold val root;simp only;omega

theorem Path.incoming (p : Path) (m b y : ℕ)
    (e : 9^b*(1+13*3^(1+6*m))=8^b*y) (o : y%2=1)
    (a : ∀ j<6*m, p.kind j=true)
    (r : ∀ j<b, p.kind (6*m+j)=false)
    (f : p.kind (6*m+b)=true) :
    (p.node (6*m+b+1)).base=nextU y ∧
    2^b*nextU y < (p.node (6*m+b+1)).scale := by
  have cp := (show Nat.Coprime 8 9 by decide).pow b b
  have dv : 8^b ∣ 1+13*3^(1+6*m) := cp.dvd_of_dvd_mul_left ⟨y,e⟩
  obtain ⟨t,eq⟩ := dv
  have h : 9^b*t=y := by
    rw [eq,mul_left_comm] at e
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<8^b) e
  have v := (root_case p m).climb (fun j u => by simpa using a j u)
  rw [Nat.zero_add,show 1+39*3^(6*m)=8^b*t by rw [←eq];ring] at v
  have w := v.scaleB r
  rw [h] at w
  have v' := w.advance (.inl o) (by simp [f,o])
  have bound := (p.scale_bound (6*m+b+1)).1
  have z := low_size _ _ _ e
  rw [show 1+6*m+b=6*m+b+1 by omega] at z
  have lt := lt_of_lt_of_le z bound
  refine ⟨?_,lt⟩
  obtain ⟨k,e'⟩ := v'
  unfold val at e'
  rcases Nat.eq_zero_or_pos k with q|q
  · simpa [q] using e'
  · have := Nat.le_mul_of_pos_right (p.node (6*m+b+1)).scale q
    have := Nat.le_mul_of_pos_left (nextU y) (by positivity : 0<2^b)
    omega

end Collatz.RestartStudy
