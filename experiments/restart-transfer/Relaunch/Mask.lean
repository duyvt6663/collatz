import Relaunch.Conceal

namespace Collatz.RestartStudy

private theorem same_scale (p : Path) (i x L : ℕ)
    (ok : ∀ j<L, Allowed (nextU^[j] x))
    (kind : ∀ j<L, p.kind (i+j)=decide (nextU^[j] x%2=1))
    (z M : ℕ) (small : M*(p.node i).base < (p.node i).scale)
    (e : (p.node i).base=x+8^L*z) :
    (∀ j≤L, M*(p.node (i+j)).base < (p.node (i+j)).scale) ∧
    ∀ j<L, p.digit (i+j)=0 := by
  induction L generalizing i x z with
  | zero =>
    simp [small]
  | succ L ih =>
    have rep : (p.node i).base=x+8*(8^L*z) := by rw [e,pow_succ',mul_assoc]
    have k : p.kind i=decide (x%2=1) := kind 0 (by omega)
    have a : x%2=1 ∨ x%8=0 := ok 0 (by omega)
    have low : p.digit i=0 := by
      have t : Allowed (val (p.node i) 0) := by unfold val Allowed;omega
      have u : p.kind i=decide (val (p.node i) 0%2=1) := by
        simp only [val,Nat.mul_zero,add_zero]
        rw [k, show (p.node i).base%2=x%2 by omega]
      have g := (p.move i).low_digit (p.good i) t u
      rw [Nat.zero_mod] at g
      exact g.symm
    have next := ((p.move i).step 0).2
    rw [low] at next
    simp only [val,mul_zero,add_zero] at next
    have step : ∃ t, (p.node (i+1)).base=nextU x + 8^L*t := by
      rw [←next,rep]
      by_cases h : x%2=1
      · refine ⟨12*z,?_⟩
        rw [nextU,nextU,if_pos h,if_pos (by omega),mul_left_comm (8^L) 12]
        omega
      · refine ⟨9*z,?_⟩
        rw [nextU,nextU,if_neg h,if_neg (by omega),mul_left_comm (8^L) 9]
        omega
    have q : M*(p.node (i+1)).base < (p.node (i+1)).scale := by
      have f := p.move i
      rw [low] at f
      let b := (p.node i).base
      let c := (p.node (i+1)).base
      let P := (p.node i).scale
      let Q := (p.node (i+1)).scale
      have h : 2*c*P ≤ b*Q := f.shrink
      have gt : 0<Q := by
        have := (p.good (i+1)).2.1
        unfold Q; omega
      have r : M*b*Q < P*Q := Nat.mul_lt_mul_of_pos_right small gt
      have cmp : M*c*P < Q*P := calc
        _ ≤ M*(2*c*P) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ (by rw [mul_assoc];omega)
        _ ≤ M*(b*Q) := Nat.mul_le_mul_left _ h
        _ < Q*P := by rw [←mul_assoc,mul_comm Q];exact r
      exact Nat.lt_of_mul_lt_mul_right cmp
    obtain ⟨t,st⟩ := step
    obtain ⟨m,n⟩ := ih (i+1) (nextU x) (by
      intro j h
      rw [←Function.iterate_succ_apply]
      exact ok _ (by omega)) (by
      intro j h
      rw [←Function.iterate_succ_apply,show i+1+j=i+(j+1) by omega]
      exact kind _ (by omega)) t q st
    constructor
    · rintro (_|j) l
      · exact small
      · rw [show i+j.succ=i+1+j by omega]
        exact m _ (by omega)
    · rintro (_|j) l
      · exact low
      · rw [show i+j.succ=i+1+j by omega]
        exact n _ (by omega)

/-- A restart with no preceding internal BA on the original lift. -/
def NextLaunch (p q : Path) (d : ℕ) : Prop :=
  Restart p q d ∧ 0<d ∧ ∀ i, i+2<d → ¬(p.kind i=false ∧ p.kind (i+1)=true)

/-- Every finite window of any restart, including its given row order, can
    be masked by the original normalized ratios at any requested scale. -/
theorem Path.mask (q : Path) (b L : ℕ) (l : 1≤b) :
    ∃ p d, NextLaunch p q d ∧
      (∀ j≤L, 2^b*(p.node (d+j)).base < (p.node (d+j)).scale) ∧
      ∀ j<L, p.digit (d+j)=0 := by
  obtain ⟨u,h,_,ok,word⟩ := q.through L 0
  obtain ⟨m,z,e⟩ := select_return b (3*L+1) u l
  let y := u+2^(3*L+1)*z
  let d := 6*m+b+1
  have h' : y=u+2*(8^L*z) := by
    unfold y
    rw [pow_succ',pow_mul,show (2:ℕ)^3=8 by decide,mul_assoc]
  have o : y%2=1 := by omega
  obtain ⟨p,f⟩ := every_branch (fun j =>
    if j < 6*m then true else if j < 6*m+b then false else
      if j < d then true else q.kind (j-d))
  have a (j : ℕ) (lt : j<6*m) : p.kind j=true := by rw [f];simp [lt]
  have w (j : ℕ) (lt : j<b) : p.kind (6*m+j)=false := by
    rw [f];simp only;rw [if_neg (by omega),if_pos (by omega)]
  have r : p.kind (6*m+b)=true := by
    rw [f];simp only;rw [if_neg (by omega),if_neg (by omega),if_pos (by unfold d;omega)]
  have follow : Follows p q d := by
    intro j
    rw [f];simp only;unfold d
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  have anchor : NextLaunch p q d := by
    unfold NextLaunch Restart
    refine ⟨⟨follow,.inr ⟨6*m+b-1,by unfold d;omega,?_,?_⟩⟩,by unfold d;omega,?_⟩
    · rw [show 6*m+b-1=6*m+(b-1) by omega]; exact w _ (by omega)
    · rw [Nat.sub_add_cancel (by omega)];exact r
    · rintro i lt ⟨even,odd⟩
      unfold d at lt
      by_cases v : i < 6*m
      · rw [a i v] at even;contradiction
      · rw [show i+1=6*m+(i+1-6*m) by omega,w _ (by omega)] at odd;contradiction
  obtain ⟨base,bd⟩ := p.incoming m b y e o a w r
  refine ⟨p,d,anchor,?_⟩
  have first : (p.node d).base=nextU u+8^L*(3*z) := by
    unfold d
    rw [base,h',nextU,nextU,if_pos (by omega),if_pos (by omega),mul_left_comm (8^L) 3];omega
  apply same_scale p d (nextU u) L _ _ (3*z) _ _ first
  · intro j jL
    rw [←Function.iterate_succ_apply];exact ok _ (by omega)
  · intro j jL
    rw [follow,←Function.iterate_succ_apply];exact word _ jL
  · unfold d; rw [base]; exact bd

end Collatz.RestartStudy
