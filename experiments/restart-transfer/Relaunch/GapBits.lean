import Relaunch.LongGap
import Relaunch.Low

/-! One launch with a distant next return forces many low input bits. -/
namespace Collatz.RestartStudy

private theorem split_prefix (p : Path) (n : ℕ)
    (h : ∀ j, j+1<n → p.kind j=false → p.kind (j+1)=false) :
    ∃ a b, n=a+b ∧ InitialRun p a ∧ EvenRun p a b := by
  induction n with
  | zero => exact ⟨0,0,rfl,fun _ z => by omega,fun _ z => by omega⟩
  | succ n ih =>
    obtain ⟨a,b,e,s,u⟩ := ih (fun j z => h j (by omega))
    cases z : p.kind n with
    | false =>
      refine ⟨a,b+1,by omega,s,?_⟩
      intro j l
      rcases lt_or_eq_of_le (show j≤b by omega) with t|t
      · exact u j t
      rwa [show a+j=n by omega]
    | true =>
      have empty : b=0 := by
        by_contra! bad
        have w := u (b-1) (by omega)
        have t := h (a+(b-1)) (by omega) w
        rw [show a+(b-1)+1=n by omega,z] at t
        contradiction
      refine ⟨a+1,0,by omega,?_,fun _ zz => by omega⟩
      intro j l
      rcases lt_or_eq_of_le (show j≤a by omega) with t|t
      · exact s j t
      rwa [show j=n by omega]

theorem Tracks.gap {r : ℕ → ℕ} {f : ℕ → Path} {u : ℕ}
    (w : Tracks u r f) (s : Survives u) (v : Consecutive u r) (i k : ℕ)
    (long : 4*r i+(k^2+8*k+4)<4*r (i+1)) :
    Jumps (f i) k ((k^2+8*k+4)/4) := by
  let n := r (i+1)-r i-1
  have h (j : ℕ) (l : j+1<n) (x : (f i).kind j=false) : (f i).kind (j+1)=false := by
    by_contra! bad
    have z : (f i).kind (j+1)=true := Bool.eq_true_of_not_eq_false bad
    rw [w i j,← Function.iterate_add_apply] at x
    rw [w i (j+1),← Function.iterate_add_apply,show j+1+1+r i=j+1+r i+1 by omega] at z
    have a := of_decide_eq_false x
    have b := (visit_iff s (j+1+r i)).mpr ⟨by omega,of_decide_eq_true z⟩
    have c := v.2.2.2 i _ (by omega) b
    unfold n at l;omega
  obtain ⟨a,b,e,g,z⟩ := split_prefix (f i) n h
  apply quadratic_jumps g z
  unfold n at e; omega

theorem Tracks.gap_bits {r : ℕ → ℕ} {f : ℕ → Path} {u : ℕ}
    (w : Tracks u r f) (s : Survives u) (v : Consecutive u r) (i h : ℕ)
    (long : r i+(4*h^2+8*h+1)<r (i+1)) :
    h ≤ pop ((nextU^[r i] u/18)%2^(12*h^2+24*h+3)) := by
  have t : (4*h)^2+8*(4*h)+4=4*(4*h^2+8*h+1) := by ring
  have k := w.gap s v i (4*h) (by rw [t];omega)
  rw [t,Nat.mul_div_cancel_left _ (by decide : 0<4)] at k
  have bad := (f i).pop_low (v.2.2.1 i) (s.later (r i)) (w i) (4*h^2+8*h+1)
  rw [show 3*(4*h^2+8*h+1)=12*h^2+24*h+3 by ring] at bad
  by_contra! l
  exact bad (k.reduce (by omega))

theorem gap_bits {u : ℕ} (s : Survives u) (hu : u%18=9) :
    ∃ r, Consecutive u r ∧ ∀ i h, r i+(4*h^2+8*h+1)<r (i+1) →
      h ≤ pop ((nextU^[r i] u/18)%2^(12*h^2+24*h+3)) := by
  obtain ⟨r,f,v,w,_,_,_⟩ := actual_series s hu
  exact ⟨r,v,w.gap_bits s v⟩

end Collatz.RestartStudy
