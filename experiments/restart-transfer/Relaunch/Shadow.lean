import Relaunch.Half

/-! Nested intervals give a real starting point for every survivor.
    The universal one-depth condition is equivalent to absence of
    infinite walks, including walks on the closed boundaries. -/
namespace Collatz.RestartStudy.Half

noncomputable def grow (w : ℕ → Bool) : ℕ → ℝ
  | 0 => 1
  | i+1 => grow w i * (if w i then 3/2 else 9/8)

theorem grow_pos (w : ℕ → Bool) (i : ℕ) : 0 < grow w i := by
  induction i with
  | zero => simp [grow]
  | succ i ih => rw [grow]; exact mul_pos ih (by split <;> norm_num)

theorem nested {x : ℕ → ℕ} {w : ℕ → Bool}
    (o : ∀ i, Row (w i) (x i)) (a : ∀ i, nextU (x i) = x (i+1)) :
    ∃ L : ℝ, ∀ i, (x i:ℝ)-1 ≤ L*grow w i ∧ L*grow w i ≤ x i := by
  let lo (i : ℕ) := ((x i:ℝ)-1)/grow w i
  let hi (i : ℕ) := (x i:ℝ)/grow w i
  have both (i : ℕ) : lo i ≤ lo (i+1) ∧ hi (i+1) ≤ hi i := by
    have b := a i
    have c := o i
    have p := grow_pos w i
    unfold lo hi
    rw [div_le_div_iff₀ p (grow_pos w _),div_le_div_iff₀ (grow_pos w _) p,grow]
    cases v : w i <;> simp only [Row,v,Bool.false_eq_true,if_true,if_false] at c ⊢
    · rw [nextU,if_neg (by omega)] at b
      have r : 9*x i=8*x (i+1) := by omega
      have t : 9*(x i:ℝ)=8*x (i+1) := by exact_mod_cast r
      have m := congrArg (fun z : ℝ => z * grow w i) t
      constructor <;> linarith
    · rw [nextU,if_pos c] at b
      have r : 3*x i=2*x (i+1)+1 := by omega
      have t : 3*(x i:ℝ)=2*x (i+1)+1 := by exact_mod_cast r
      have m := congrArg (fun z : ℝ => z * grow w i) t
      constructor <;> linarith
  have inc : Monotone lo := monotone_nat_of_le_succ (fun i => (both i).1)
  have dec : Antitone hi := antitone_nat_of_succ_le (fun i => (both i).2)
  have same (i : ℕ) : lo i ≤ hi i :=
    div_le_div_of_nonneg_right (by linarith) (grow_pos w i).le
  have cross (i j : ℕ) : lo i ≤ hi j := by
    rcases le_total i j with f|f
    · exact (inc f).trans (same _)
    · exact (same _).trans (dec f)
  have upper (j : ℕ) : hi j ∈ upperBounds (Set.range lo) := by
    rintro _ ⟨i,rfl⟩
    exact cross i j
  refine ⟨sSup (Set.range lo),fun i => ⟨(div_le_iff₀ (grow_pos w i)).mp ?_,
    (le_div_iff₀ (grow_pos w i)).mp ?_⟩⟩
  · exact le_csSup ⟨hi 0,upper 0⟩ (Set.mem_range_self i)
  · exact csSup_le (Set.range_nonempty _) (upper i)

theorem shadows {u : ℕ} (h : Survives u) (p : 3≤u) :
    ∃ z x w, Walk z x w ∧ x 0=u := by
  let x (i : ℕ) := nextU^[i] u
  let w (i : ℕ) := decide (x i%2=1)
  have a (i : ℕ) : nextU (x i)=x (i+1) := (Function.iterate_succ_apply' _ _ _).symm
  have r (i : ℕ) : Row (w i) (x i) := by
    have e : Allowed (x i) := h i
    unfold Allowed at e
    simp only [Row,w,decide_eq_true_eq]
    split <;> omega
  obtain ⟨L,b⟩ := nested r a
  refine ⟨fun i => L*grow w i,x,w,⟨?_,?_,r,?_,?_⟩,rfl⟩
  · have c : (3:ℝ)≤x 0 := by exact_mod_cast (show 3≤x 0 from p)
    linarith [(b 0).1]
  · intro i
    apply abs_le.mpr
    constructor <;> linarith [(b i).1,(b i).2]
  · intro i
    have e := r i
    rw [←a,nextU]
    simp only [Colour,Row,w,decide_eq_true_eq] at e ⊢
    split <;> split at e <;> omega
  · intro i
    rw [grow]
    unfold Scale
    split <;> ring

theorem universal_iff_half :
    (∀ B, ∃ n, ¬Packet.Passes B n) ↔
    ¬∃ z x w, Walk z x w ∧ x 0%3=0 := by
  rw [←Packet.one_depth]
  constructor
  · rintro g ⟨z,x,w,h,_⟩
    obtain ⟨j,_,e⟩ := h.survivor.returns (h.label_high 0) 0
    obtain ⟨B,c⟩ := Packet.survivor_iff_packets.mp
      ⟨_,e,h.survivor.later j⟩
    obtain ⟨N,f⟩ := g B
    obtain ⟨n,l,ok⟩ := c N
    exact f n l ok
  · intro g
    by_contra! c
    obtain ⟨u,e,h⟩ := Packet.survivor_iff_packets.mpr c
    obtain ⟨z,x,w,a,b⟩ := shadows h (by omega)
    exact g ⟨z,x,w,a,by omega⟩

end Collatz.RestartStudy.Half
