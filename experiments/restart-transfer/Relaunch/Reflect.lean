import Relaunch.Seeds

/-! For nonintegral initial sites the entire one-fifth count reduces
    to finding a single tail sum in a symmetric closed interval. -/
namespace Collatz.RestartStudy.Packet
open Finset

variable {n k H : ℕ}

def total (k n : ℕ) : ℕ := ∑ i : Fin (n+1), state k i.val
def weight (k : ℕ) (c : Choices n) : ℕ := ∑ i, (c i).val * state k i.val

def mirror (c : Choices n) : Choices n := fun i => ⟨4-(c i).val, by omega⟩

theorem mirror_twice (c : Choices n) : mirror (mirror c)=c := by
  funext i
  apply Fin.ext
  simp only [mirror]
  omega

theorem weight_pair (k : ℕ) (c : Choices n) :
    weight k c + weight k (mirror c) = 4*total k n := by
  unfold weight total
  rw [←sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←Nat.add_mul]
  congr 1
  simp only [mirror]
  omega

def prepend (a : Fin 5) (c : Choices n) : Choices (n+1) :=
  Fin.cons (α:=fun _ => Fin 5) a c

theorem prepend_inj (a : Fin 5) :
    Function.Injective (fun c : Choices n => prepend a c) := by
  intro c d e
  funext i
  simpa only [prepend,Fin.cons_succ] using congrFun e i.succ

theorem prepend_score (k : ℕ) (a : Fin 5) (c : Choices n) :
    score (states k) (prepend a c) = (a.val:ℤ)*(8*k)+3*(weight k c:ℤ) := by
  rw [score,Fin.sum_univ_succ]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,states,weight,
    Nat.cast_sum,Nat.cast_mul]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem initial_zero (k : ℕ) (c : Choices n) :
    score (states k) (prepend 0 c)=3*(weight k c:ℤ) := by
  simp [prepend_score]

private theorem initial_three (k : ℕ) (c : Choices n) :
    score (states k) (prepend 3 c)=3*(8*(k:ℤ)+(weight k c:ℤ)) := by
  rw [prepend_score]
  norm_num
  ring

def paired (H k n : ℕ) :=
  (univ.filter (fun c : Choices n => weight k c ≤ H)).image (prepend 0) ∪
  (univ.filter (fun c : Choices n => 8*k+weight k (mirror c) ≤ H)).image
    (fun c => prepend 3 (mirror c))

theorem paired_card (H k n : ℕ) :
    (paired H k n).card =
      (univ.filter (fun c : Choices n => weight k c ≤ H)).card +
      (univ.filter (fun c : Choices n => 8*k+weight k (mirror c) ≤ H)).card := by
  have inj : Function.Injective (fun c : Choices n => prepend 3 (mirror c)) :=
    (prepend_inj 3).comp (show Function.Injective (@mirror n) from
      Function.LeftInverse.injective mirror_twice)
  unfold paired
  rw [card_union_of_disjoint,card_image_of_injective _ (prepend_inj 0),
    card_image_of_injective _ inj]
  apply disjoint_left.mpr
  intro c h t
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,e⟩ := mem_image.mp t
  have := congrFun e 0
  simp [prepend] at this

theorem paired_criterion (H k n : ℕ) :
    5^(n+1) < (paired H k n).card ↔
    ∃ c : Choices n, weight k c ≤ H ∧ 8*k+4*total k n ≤ H+weight k c := by
  let A := univ.filter (fun c : Choices n => weight k c ≤ H)
  let D := univ.filter (fun c : Choices n => 8*k+weight k (mirror c) ≤ H)
  have card : (univ : Finset (Choices n)).card=5^(n+1) := by
    simp [Choices]
  have e : (A ∪ D).card+(A ∩ D).card=(paired H k n).card :=
    (card_union_add_card_inter A D).trans (paired_card H k n).symm
  have both (c : Choices n) : c ∈ A ∩ D ↔
      weight k c ≤ H ∧ 8*k+4*total k n ≤ H+weight k c := by
    have := weight_pair k c
    simp only [A,D,mem_inter,mem_filter,mem_univ,true_and]
    omega
  constructor
  · intro h
    have u : (A ∪ D).card ≤ 5^(n+1) := card ▸ card_le_univ _
    obtain ⟨c,b⟩ := card_pos.mp (by omega : 0 < (A ∩ D).card)
    exact ⟨c,(both c).mp b⟩
  · rintro ⟨c,u,v⟩
    have pos : 0 < (A ∩ D).card := card_pos.mpr ⟨c,(both c).mpr ⟨u,v⟩⟩
    have cover : A ∪ D = univ := by
      apply eq_univ_of_forall
      intro d
      have := weight_pair k d
      simp only [A,D,mem_union,mem_filter,mem_univ,true_and]
      omega
    rw [cover,card] at e
    omega

end Collatz.RestartStudy.Packet
