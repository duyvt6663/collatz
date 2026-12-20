import Relaunch.Low
import Relaunch.Trits

/-! Multiple restarted jumps at a single physical date. -/
namespace Collatz.RestartStudy
open Finset
open scoped Classical

def HitAt (p : Path) (r D t : ℕ) :=
  r ≤ t ∧ t < r+D ∧
  ¬Gentle (p.node (t-r)) (p.node (t-r+1)) (p.kind (t-r))

theorem Jumps.hits {p : Path} {k D : ℕ} (h : Jumps p k D) {l r u : ℕ}
    (a : l≤r) (b : r+D≤u) : k ≤ ((Ico l u).filter (HitAt p r D)).card := by
  induction k generalizing D with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨i,x,y,z⟩ := h
    have e := ih y (by omega)
    have lt : (Ico l u).filter (HitAt p r i) ⊂ (Ico l u).filter (HitAt p r D) := by
      constructor
      · intro t ht
        obtain ⟨c,d,f,g⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨c,d,by omega,g⟩
      · intro rev
        have hit : r+i ∈ (Ico l u).filter (HitAt p r D) := by
          refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),by omega,by omega,?_⟩
          rwa [Nat.add_sub_cancel_left]
        have := (mem_filter.mp (rev hit)).2.2.1
        omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt e (card_lt_card lt))

private theorem common_date {S T : Finset ℕ} {f : ℕ → ℕ → Prop} {k n : ℕ}
    (total : T.card*k < S.card*n)
    (freq : ∀ i∈S, n ≤ (T.filter (f i)).card) :
    ∃ t∈T, k < (S.filter (fun i => f i t)).card := by
  by_contra! bound
  have lo : S.card*n ≤ ∑ i∈S, ∑ t∈T, if f i t then 1 else 0 := by
    rw [←sum_const_nat (s:=S) (f:=fun _ => n) (fun _ _ => rfl)]
    apply sum_le_sum
    intro i hi
    rw [←card_filter]
    exact freq i hi
  rw [sum_comm] at lo
  apply total.not_ge
  apply le_trans lo
  rw [←sum_const_nat (s:=T) (f:=fun _ => k) (fun _ _ => rfl)]
  apply sum_le_sum
  intro t ht
  rw [←card_filter]
  exact bound t ht

theorem Frequent.simultaneous {f : ℕ → Path} {r : ℕ → ℕ} (h : Frequent f)
    (mono : StrictMono r) (L k : ℕ) :
    ∃ D B : ℕ, 0<D ∧ 0<B ∧ ∀ a n : ℕ, B≤n → r (a+n) ≤ r a+L*n →
      ∃ t∈Ico (r a) (r (a+n)+D),
        k < ((Ico a (a+n)).filter (fun i => HitAt (f i) (r i) D t)).card := by
  let W := 2*((L+1)*k+1)
  obtain ⟨D,B,p,q,g⟩ := h W 2 (by decide)
  refine ⟨D,B+D,p,by omega,?_⟩
  intro a n bn dense
  let S := (Ico a (a+n)).filter (fun i => Jumps (f i) W D)
  let T := Ico (r a) (r (a+n)+D)
  have num : n ≤ 2*S.card := by
    have y := card_filter_add_card_filter_not (s:=Ico a (a+n)) (fun i => Jumps (f i) W D)
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at y
    have z := g a n (by omega)
    unfold S;omega
  have den : T.card ≤ n*(L+1) := by
    unfold T;rw [Nat.card_Ico,Nat.mul_add,Nat.mul_one,Nat.mul_comm n L];omega
  have total : T.card*k < S.card*W := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right k den)
    rw [Nat.mul_assoc]
    have t := Nat.mul_le_mul_right ((L+1)*k) num
    apply lt_of_le_of_lt t
    unfold W
    rw [Nat.mul_comm 2 S.card,Nat.mul_assoc S.card 2, Nat.mul_add 2, Nat.mul_add S.card]
    have y : 0<S.card := by omega
    omega
  have each (i : ℕ) (hi : i∈S) : W ≤ (T.filter (HitAt (f i) (r i) D)).card := by
    obtain ⟨c,e⟩ := mem_filter.mp hi
    have v := mem_Ico.mp c
    exact e.hits (mono.monotone v.1) (Nat.add_le_add_right (mono.monotone v.2.le) _)
  obtain ⟨t,u,v⟩ := common_date (f:=fun i => HitAt (f i) (r i) D) total each
  refine ⟨t,u,lt_of_lt_of_le v (card_le_card ?_)⟩
  intro i hi
  obtain ⟨x,y⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_filter.mp x).1,y⟩

end Collatz.RestartStudy
