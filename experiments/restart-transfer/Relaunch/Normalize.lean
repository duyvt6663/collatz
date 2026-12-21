import Relaunch.Irregular

/-! At the one-fifth threshold the modulus can be removed completely.
    Preserve the same row word, score budget and depth in both directions. -/
namespace Collatz.RestartStudy.Packet
open Finset
open private score_close short_eq from Relaunch.Extract

variable {w : ℕ → Bool} {T : ℤ} {r z : ℕ → ℤ} {H n : ℕ}

/-- Scores are tripled. The divisibility check matters at site zero. -/
def exactHits (H : ℕ) (z : ℕ → ℤ) (n : ℕ) : Finset (Choices n) :=
  univ.filter fun c => 0 < score z c ∧ score z c ≤ 3*(H:ℤ) ∧ 3 ∣ score z c

theorem hit_exact {c : Choices n} (mem : c ∈ small T H r n)
    (room : Room T H n)
    (fit : ∀ i≤n, 0<z i ∧ z i≤3*(H:ℤ))
    (res : ∀ i≤n, 3*r i ≡ z i [ZMOD T]) :
    score z c = 3*(score r c % (4*T)) := by
  have h := (mem_filter.mp mem).2
  obtain ⟨e,b⟩ := score_close (r:=r) (z:=z) (T:=T) (H:=H) c
    (fun i l => ⟨by have := fit i l; omega,(fit i l).2,res i l⟩)
  have g : score r c ≡ score r c % (4*T) [ZMOD 4*T] := by
    unfold Int.ModEq;rw [Int.emod_emod]
  have t := e.symm.trans ((g.of_dvd (show T ∣ 4*T from dvd_mul_left _ _)).mul_left 3)
  have u := room.bound
  rw [abs_le] at b
  rw [mul_assoc 15] at u
  rw [mul_assoc 12] at b
  have : 0 ≤ ((n:ℤ)+1)*H := by positivity
  exact short_eq t (by omega) (by omega)

theorem Dense.toExact (h : Dense T H r n) (a : Consistent w T r n)
    (room : Room T H n) (first : w 0=false) :
    ∃ z, Model w z n ∧ (∀ i≤n, 0<z i ∧ z i≤3*(H:ℤ)) ∧
      small T H r n ⊆ exactHits H z n ∧ 5^n ≤ (exactHits H z n).card := by
  obtain ⟨z,m,fit,res⟩ := h.extract a room first
  have sub : small T H r n ⊆ exactHits H z n := by
    intro c mem
    have := (mem_filter.mp mem).2
    apply mem_filter.mpr
    rw [hit_exact mem room fit res]
    exact ⟨mem_univ _,by omega,by omega,dvd_mul_right _ _⟩
  exact ⟨z,m,fit,sub,le_trans h (card_le_card sub)⟩

/-- Given any admissible size, choose one modulus with an inverse for three. -/
def scale (n H : ℕ) : ℤ := 3*((15*((n:ℤ)+1)+54)*H)+1
def third (n H : ℕ) : ℤ := -(4*((15*((n:ℤ)+1)+54)*H)+1)

theorem room_scale (n H : ℕ) : Room (scale n H) H n := by
  have : 0 ≤ (15*((n:ℤ)+1)+54)*H := by positivity
  unfold Room scale
  omega

theorem third_inv (n H : ℕ) : third n H * 3 ≡ 1 [ZMOD 4*scale n H] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨1,by unfold scale third; ring⟩

theorem Model.consistent (m : Model w z n) (H : ℕ) :
    Consistent w (scale n H) (fun i => third n H * z i) n := by
  intro i l
  have e := m i l
  cases o : w i <;> simp only [o,Bool.false_eq_true,if_false,if_true] at e ⊢
  · rw [mul_left_comm 9,e,mul_left_comm 8]
  · rw [mul_left_comm 3,e,mul_add,mul_left_comm 2]
    exact (third_inv n H).add_left _

theorem exact_subset (H n : ℕ) (z : ℕ → ℤ) :
    exactHits H z n ⊆ small (scale n H) H (fun i => third n H * z i) n := by
  intro c mem
  obtain ⟨pos,hi,y,eq⟩ := (mem_filter.mp mem).2
  have sy : score (fun i => third n H * z i) c ≡ y [ZMOD 4*scale n H] := by
    have e : score (fun i => third n H * z i) c = third n H * score z c := by
      rw [score,score,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e,eq,←mul_assoc]
    simpa only [one_mul] using (third_inv n H).mul_right y
  have h := (room_scale n H).bound
  have : 0 ≤ 15*((n:ℤ)+1)*H := by positivity
  unfold Int.ModEq at sy
  rw [Int.emod_eq_of_lt (by omega : 0≤y) (by omega)] at sy
  apply mem_filter.mpr
  rw [sy]
  exact ⟨mem_univ _,by omega,by omega⟩

theorem exact_iff (w : ℕ → Bool) (n H : ℕ) (first : w 0=false) :
    (∃ T r, Room T H n ∧ Consistent w T r n ∧ Dense T H r n) ↔
    ∃ z, Model w z n ∧ (∀ i≤n, 0<z i ∧ z i≤3*(H:ℤ)) ∧
      5^n ≤ (exactHits H z n).card := by
  constructor
  · rintro ⟨T,r,room,a,h⟩
    obtain ⟨z,m,fit,_,d⟩ := h.toExact a room first
    exact ⟨z,m,fit,d⟩
  · rintro ⟨z,m,_,d⟩
    exact ⟨_,_,room_scale n H,m.consistent H,d.trans (card_le_card (exact_subset _ _ _))⟩

end Collatz.RestartStudy.Packet
