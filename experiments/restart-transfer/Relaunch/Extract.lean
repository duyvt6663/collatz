import Relaunch.Packet
import Relaunch.Growth

/-! Dense weighted sums force genuine steps on the entire tested word,
    with at most the initial factor of three to remove. -/
namespace Collatz.RestartStudy.Packet
open Finset

def Model (w : ℕ → Bool) (z : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i<n, if w i then 3*z i = 2*z (i+1)+3 else 9*z i = 8*z (i+1)

variable {w : ℕ → Bool} {T : ℤ} {r z : ℕ → ℤ} {H n : ℕ}

private theorem short_eq {a b : ℤ} (m : a ≡ b [ZMOD T])
    (l : -T < b-a) (u : b-a<T) : a=b := by
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp m) (by omega)
  omega

theorem Room.bound (h : Room T H n) : 15*((n:ℤ)+1)*H+54*(H:ℤ)<T := by
  unfold Room at h
  rwa [add_mul] at h

theorem Room.large (h : Room T H n) (p : 0<H) : 51*(H:ℤ)+3<T := by
  have := h.bound
  have a : 0 ≤ 15*((n:ℤ)+1)*H := by positivity
  omega

private theorem exact_steps (a : Consistent w T r n) (h : Room T H n) (p : 0<H)
    (fit : ∀ i≤n, -3*(H:ℤ) ≤ z i ∧ z i ≤ 3*(H:ℤ) ∧ 3*r i ≡ z i [ZMOD T]) :
    Model w z n := by
  intro i l
  obtain ⟨li,hi,e⟩ := fit i l.le
  obtain ⟨lj,hj,f⟩ := fit (i+1) l
  have t := a i l
  have d : T ∣ 4*T := dvd_mul_left _ _
  have := h.large p
  cases o : w i <;> simp only [o,Bool.false_eq_true,if_false,if_true] at t ⊢
  · have g : 9*(3*r i) ≡ 8*(3*r (i+1)) [ZMOD T] := by
      rw [mul_left_comm 9,mul_left_comm 8]
      exact (t.of_dvd d).mul_left 3
    exact short_eq ((e.mul_left 9).symm.trans (g.trans (f.mul_left 8))) (by omega) (by omega)
  · have g : 3*(3*r i) ≡ 2*(3*r (i+1))+3 [ZMOD T] := by
      rw [mul_left_comm 2,show 3*(2*r (i+1))+3=3*(2*r (i+1)+1) by ring]
      exact (t.of_dvd d).mul_left 3
    exact short_eq ((e.mul_left 3).symm.trans (g.trans ((f.mul_left 2).add_right 3)))
      (by omega) (by omega)

private theorem score_close (c : Choices n)
    (fit : ∀ i≤n, -3*(H:ℤ) ≤ z i ∧ z i ≤ 3*(H:ℤ) ∧ 3*r i ≡ z i [ZMOD T]) :
    3*score r c ≡ score z c [ZMOD T] ∧
    |score z c| ≤ 12*((n:ℤ)+1)*H := by
  constructor
  · rw [score,score,mul_sum]
    apply Int.modEq_iff_dvd.mpr
    rw [←sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [mul_left_comm 3]
    exact Int.modEq_iff_dvd.mp ((fit i.val (Nat.le_of_lt_succ i.isLt)).2.2.mul_left _)
  · unfold score
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (g:=fun _ => 12*(H:ℤ)) ?_).trans
    · simp;ring_nf;exact le_rfl
    · intro i _
      obtain ⟨lo,hi,_⟩ := fit i.val (Nat.le_of_lt_succ i.isLt)
      rw [abs_mul]
      calc
        _ ≤ (4:ℤ)*(3*H) := mul_le_mul (by rw [abs_le];omega)
          (by rw [abs_le];omega) (abs_nonneg _) (by decide)
        _ = _ := by ring

theorem Dense.extract (dense : Dense T H r n) (a : Consistent w T r n)
    (room : Room T H n) (first : w 0=false) :
    ∃ z, Model w z n ∧ (∀ i≤n, 0<z i ∧ z i≤3*(H:ℤ)) ∧
      ∀ i≤n, 3*r i ≡ z i [ZMOD T] := by
  obtain ⟨c,mem⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) (show 5^n ≤ _ from dense))
  obtain ⟨lo,hi⟩ := (mem_filter.mp mem).2
  have pos : 0<H := by omega
  have pick (i : ℕ) : ∃ x : ℤ, i≤n → -3*(H:ℤ) ≤ x ∧ x ≤ 3*(H:ℤ) ∧
      3*r i ≡ x [ZMOD T] := by
    by_cases l : i≤n
    · obtain ⟨x,b⟩ := dense.coordinate ⟨i,by omega⟩
      exact ⟨x,fun _ => b⟩
    · exact ⟨0,by omega⟩
  choose z fit using pick
  have exactness := exact_steps a room pos fit
  have hit : 0 < score z c := by
    obtain ⟨e,b⟩ := score_close c fit
    have g : score r c ≡ score r c % (4*T) [ZMOD 4*T] := by
      unfold Int.ModEq;rw [Int.emod_emod]
    have t := e.symm.trans ((g.of_dvd (show T ∣ 4*T from dvd_mul_left _ _)).mul_left 3)
    have u := room.bound
    rw [abs_le] at b
    rw [mul_assoc 15] at u
    rw [mul_assoc 12] at b
    have : 0 ≤ ((n:ℤ)+1)*H := by positivity
    have := short_eq t (by omega) (by omega)
    omega
  have start : 0<z 0 := by
    by_contra! l
    have neg (i : ℕ) (le : i≤n) : z i≤0 := by
      induction i with
      | zero => exact l
      | succ i ih =>
        have := ih (by omega)
        have t := exactness i le
        split at t <;> omega
    apply hit.not_ge
    apply sum_nonpos
    exact fun i _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg i.val (by omega))
  have p (i : ℕ) (le : i≤n) : 0<z i ∧ (i=0 ∨ 9≤z i) := by
    induction i with
    | zero => exact ⟨start,.inl rfl⟩
    | succ i ih =>
      have prev := ih (by omega)
      have t := exactness i le
      by_cases o : i=0
      · subst i
        rw [first] at t
        simp only [Bool.false_eq_true,if_false] at t
        omega
      · split at t <;> omega
  exact ⟨z,exactness,fun i l => ⟨(p i l).1,(fit i l).2.1⟩,fun i l => (fit i l).2.2⟩

end Collatz.RestartStudy.Packet
