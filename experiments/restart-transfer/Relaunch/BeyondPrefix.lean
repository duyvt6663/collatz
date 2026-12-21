import Relaunch.TailChoice
import Relaunch.Trits

/-! Long but finite prefixes of the original integer map. -/
namespace Collatz.RestartStudy

def ReadsTo (p : Path) (u d : ℕ) : Prop :=
  u%18=9 ∧ (∀ i≤d, Allowed (nextU^[i] u)) ∧
    ∀ i<d, p.kind i = decide (nextU^[i+1] u%2=1)

private theorem finite_increase {u d : ℕ} (h : ∀ i≤d, Allowed (nextU^[i] u))
    (l : 2≤u) : 2≤nextU^[d+1] u := by
  induction d with
  | zero => rw [Function.iterate_one,nextU];split <;> omega
  | succ d ih =>
    have high := ih (fun i b => h i (by omega))
    rw [Function.iterate_succ_apply',nextU]
    split <;> omega

/-- The two scale estimates up to a given date require only a finite orbit. -/
theorem ReadsTo.bounds {p : Path} {u d : ℕ} (a : ReadsTo p u d) :
    let W := 27*blockWidth p 0 d
    let P := (p.node d).scale
    let x := nextU^[d+1] u
    P*(nextU u-1) ≤ W*(x-1) ∧ W*x ≤ P*nextU u := by
  dsimp only
  induction d with
  | zero => simp [blockWidth,p.start,root]
  | succ t ih =>
    have pre : ReadsTo p u t :=
      ⟨a.1,fun i hi => a.2.1 i (by omega),fun i hi => a.2.2 i (by omega)⟩
    specialize ih pre
    let x := nextU^[t+1] u
    let f := factor (p.kind t)
    let w := width (p.kind t)
    have g : 2≤x := finite_increase pre.2.1 (by have := a.1;omega)
    have v : Allowed x := a.2.1 _ le_rfl
    have e : p.kind t=decide (x%2=1) := a.2.2 t (by omega)
    have step : f*(x-1) ≤ w*(nextU x-1) ∧ w*nextU x ≤ f*x := by
      unfold f w
      unfold Allowed at v
      unfold factor width nextU
      rw [e]
      by_cases o : x%2=1 <;> simp only [o,decide_true,decide_false,if_true,if_false,
        Bool.false_eq_true] <;> omega
    have sc : (p.node (t+1)).scale=f*(p.node t).scale := by
      have ed := p.move t
      unfold Edge at ed
      unfold f factor
      split at ed <;> split <;> first | contradiction | exact ed.2.1
    rw [blockWidth,zero_add,sc,Function.iterate_succ_apply' nextU (t+1)]
    let W := 27*blockWidth p 0 t
    rw [←Nat.mul_assoc 27]
    change (f*(p.node t).scale)*(nextU u-1) ≤ W*w*(nextU x-1) ∧
      W*w*nextU x ≤ (f*(p.node t).scale)*nextU u
    rw [Nat.mul_assoc f,Nat.mul_assoc f,Nat.mul_assoc W,Nat.mul_assoc W]
    constructor
    · have u1 := Nat.mul_le_mul_left f ih.1
      rw [Nat.mul_left_comm f (27*_)] at u1
      exact u1.trans (Nat.mul_le_mul_left W step.1)
    · have u1 := Nat.mul_le_mul_left f ih.2
      rw [Nat.mul_left_comm f (27*_)] at u1
      exact (Nat.le_trans (Nat.mul_le_mul_left W step.2) u1)

theorem exactA (L k : ℕ) :
    nextU^[L] (1+k*2^L)=1+k*3^L ∧ ∀ j<L, nextU^[j] (1+k*2^L)%2=1 := by
  induction L generalizing k with
  | zero => simp
  | succ L ih =>
    have h : 1+k*2^(L+1)=1+k*2^L*2 := by ring
    have e : nextU (1+k*2^(L+1))=1+k*3*2^L := by
      rw [h,nextU,if_pos (by omega),show k*3*2^L=k*2^L*3 by ring];omega
    constructor
    · rw [Function.iterate_succ_apply,e,(ih (k*3)).1];ring
    · rintro (_|j) l
      · rw [Function.iterate_zero_apply,h];omega
      · rw [Function.iterate_succ_apply,e]
        exact (ih (k*3)).2 j (by omega)

theorem exactB (s k : ℕ) :
    nextU^[s] (8^s*k)=9^s*k ∧ ∀ j<s, nextU^[j] (8^s*k)%8=0 := by
  induction s generalizing k with
  | zero => simp
  | succ s ih =>
    have h : 8^(s+1)*k=8*(8^s*k) := by ring
    have e : nextU (8^(s+1)*k)=8^s*(9*k) := by
      rw [h,nextU,if_neg (by omega),show 8^s*(9*k)=9*(8^s*k) by ring];omega
    constructor
    · rw [Function.iterate_succ_apply,e,(ih (9*k)).1];ring
    · rintro (_|j) l
      · rw [Function.iterate_zero_apply,h];omega
      · rw [Function.iterate_succ_apply,e]
        exact (ih (9*k)).2 j (by omega)

def EndRuns (u d L s : ℕ) : Prop :=
  (∀ i≤d+L+s, Allowed (nextU^[i] u)) ∧
  (∀ i<L, nextU^[d+1+i] u%2=1) ∧
  (∀ i<s, nextU^[d+1+L+i] u%8=0) ∧
  nextU^[d+1+L+s] u%4=2

theorem end_runs {u d L s k : ℕ} (p : ∀ i≤d, Allowed (nextU^[i] u))
    (g : nextU^[d+1] u=1+39*2^L) (e : 1+39*3^L=8^s*(2+4*k)) :
    EndRuns u d L s := by
  have a := exactA L 39
  have b := exactB s (2+4*k)
  have ag : ∀ i<L, nextU^[d+1+i] u%2=1 := by
    intro i l
    rw [Nat.add_comm (d+1),Function.iterate_add_apply,g]
    exact a.2 i l
  have h : nextU^[d+1+L] u=8^s*(2+4*k) := by
    rw [Nat.add_comm (d+1),Function.iterate_add_apply,g,a.1,e]
  have bg : ∀ i<s, nextU^[d+1+L+i] u%8=0 := by
    intro i l
    rw [Nat.add_comm (d+1+L),Function.iterate_add_apply,h]
    exact b.2 i l
  refine ⟨?_,ag,bg,?_⟩
  · intro i le
    by_cases e₁ : i≤d
    · exact p i e₁
    by_cases e₂ : i≤d+L
    · left
      convert ag (i-(d+1)) (by omega) using 3
      omega
    · right
      convert bg (i-(d+1+L)) (by omega) using 3
      omega
  · rw [Nat.add_comm (d+1+L),Function.iterate_add_apply,h,b.1]
    have l : (9:ℕ)^s%4=1 := by rw [Nat.pow_mod];simp
    rw [Nat.mul_mod,l];omega

/-- Any prescribed prefix ending just after BA can be followed by arbitrarily
    many As and exactly s Bs, with the next state forbidden. -/
theorem Restart.terminate {p q : Path} {d : ℕ} (r : Restart p q d)
    (B s : ℕ) (pos : 0<s) :
    ∃ u L, B≤L ∧ ReadsTo p u d ∧ nextU^[d+1] u=1+39*2^L ∧ EndRuns u d L s := by
  obtain ⟨m,c,h⟩ := r.link
  have root_res : (p.node d).base%27=13 := by
    have a := h.base 0
    rw [q.start,add_zero] at a
    change (p.node d).base=13+27*c 0 at a
    omega
  obtain ⟨L,z,k,hL,pre,t⟩ := tail_choice (ternaryTime p d) _ B s root_res pos
  obtain ⟨u,e,w,y,b⟩ := p.through d z
  unfold val at w
  rw [trit_scale,←pre] at w
  exact ⟨u,L,hL,⟨e,y,b⟩,w,end_runs y w t⟩

end Collatz.RestartStudy
