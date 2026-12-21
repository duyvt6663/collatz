import Relaunch.Blocks

/-! Uniform bounds on actual return chains above a moving floor. -/
namespace Collatz.RestartStudy.Packet

theorem step_lower {x : ℕ} (a : Allowed x) :
    9*(x-1) ≤ 8*(nextU x-1) := by
  unfold Allowed at a
  unfold nextU
  split <;> omega

theorem Plays.mono {n x y : ℕ} (h : Plays n x y) : x-1≤y-1 := by
  induction n generalizing x with
  | zero =>
    have e : x=y := h.2
    omega
  | succ n ih =>
    rcases (lasts_succ _ _).mp h.1 with ⟨a,p⟩
    have e := h.2
    rw [Function.iterate_succ_apply] at e
    have t := ih (x:=nextU x) ⟨p,e⟩
    have := step_lower a
    omega

theorem return_gap {n x y : ℕ} (h : Plays n x y)
    (p : x<y) (left : x%18=9) (right : y%18=9) :
    27*(x-1) ≤ 16*(y-1) := by
  have a : 2*nextU x+1=3*x := by rw [nextU,if_pos (by omega)];omega
  have e := h.2
  cases n with
  | zero => simp at e;omega
  | succ n =>
    rw [Function.iterate_succ_apply] at e
    cases n with
    | zero => simp at e;omega
    | succ n =>
      rw [Function.iterate_succ_apply] at e
      obtain ⟨ok,r⟩ := (lasts_succ _ _).mp ((lasts_succ _ _).mp h.1).2
      have v : Plays n (nextU (nextU x)) y := ⟨r,e⟩
      have := v.mono
      have := step_lower ok
      omega

/-- n gaps, hence n+1 selected return-class entries. The
    selection need not include all intermediate returns. -/
theorem chain_cap {K : ℕ} (z : ℕ → ℕ) (n : ℕ) (first : K<z 0)
    (tags : ∀ i≤n, z i%18=9)
    (links : ∀ i<n, z i<z (i+1) ∧ ∃ t, Plays t (z i) (z (i+1))) :
    27^n*K ≤ 16^n*(z n-1) := by
  induction n with
  | zero => simp;omega
  | succ n ih =>
    obtain ⟨p,t,h⟩ := links n (by omega)
    have g := return_gap h p (tags _ (by omega)) (tags _ (by omega))
    have r := ih (fun i l => tags i (by omega)) (fun i l => links i (by omega))
    calc
      _ = 27*(27^n*K) := by ring
      _ ≤ 27*(16^n*(z n-1)) := Nat.mul_le_mul_left _ r
      _ = 16^n*(27*(z n-1)) := by ring
      _ ≤ 16^n*(16*(z (n+1)-1)) := Nat.mul_le_mul_left _ g
      _ = _ := by ring

/-- The combined partial map has a unique legal predecessor. -/
theorem step_injective {x y : ℕ} (a : Allowed x) (b : Allowed y)
    (e : nextU x=nextU y) : x=y := by
  unfold Allowed at a b
  unfold nextU at e
  split_ifs at e <;> omega

theorem Plays.unique {n x y z : ℕ} (a : Plays n x z) (b : Plays n y z) :
    x=y := by
  induction n generalizing x y with
  | zero => exact (show x=z from a.2).trans (show y=z from b.2).symm
  | succ n ih =>
    obtain ⟨l,h⟩ := (lasts_succ _ _).mp a.1
    obtain ⟨r,k⟩ := (lasts_succ _ _).mp b.1
    apply step_injective l r
    apply ih
    · exact ⟨h,by rw [←Function.iterate_succ_apply];exact a.2⟩
    · exact ⟨k,by rw [←Function.iterate_succ_apply];exact b.2⟩

end Collatz.RestartStudy.Packet
