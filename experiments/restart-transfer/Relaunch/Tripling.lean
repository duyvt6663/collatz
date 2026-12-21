import Relaunch.Arrival

/-! Reading odd counts of positive integers via their small negative residues.
No nonpositive iteration is needed in the statement about the two starts. -/
namespace Collatz.RestartStudy.Packet

def backResidue (e : ℕ) : ℕ := if e%2=0 then e/2 else (3*e-1)/2

def backCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, e => e%2 + backCount n (backResidue e)

/-- One step preserves a zero sum modulo the next smaller power. -/
theorem back_step {x e m : ℕ} (h : x+e = 2*m) :
    x%2 = e%2 ∧ shortStep x + backResidue e = (if e%2=0 then m else 3*m) := by
  unfold shortStep backResidue
  split_ifs <;> omega

theorem back_read (n : ℕ) {x e : ℕ} (h : 2^n ∣ x+e) :
    oddInputs n x = backCount n e := by
  induction n generalizing x e with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m,hm⟩ := h
    rw [pow_succ',mul_assoc] at hm
    have a := back_step hm
    rw [oddInputs,backCount,a.1]
    congr 1
    apply ih
    rw [a.2]
    split
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem back_five (k : ℕ) : backCount (3*k) 5 = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    change 1+(1+(0+backCount (3*k) 5)) = _
    rw [ih]
    omega

theorem back_one (n : ℕ) : backCount n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + backCount n 1 = _
    omega

theorem back_fifteen (n : ℕ) : backCount (n+7) 15 + 5 = n+7 := by
  change (1+(0+(1+(0+(0+(0+(0+backCount n 1))))))) + 5 = _
  rw [back_one]
  omega

/-- The two counts on the prescribed class, including the slope of tripling. -/
theorem tripling_counts {u k : ℕ} (res : 2^(3*k) ∣ u+5) (len : 7 ≤ 3*k) :
    oddInputs (3*k) u = 2*k ∧ 1+oddInputs (3*k) (3*u)+4 = 3*k := by
  have h : 2^(3*k) ∣ 3*u+15 := by
    rw [show 3*u+15 = 3*(u+5) by ring]
    exact dvd_mul_of_dvd_right res 3
  rw [back_read _ res,back_five,back_read _ h]
  have a := back_fifteen (3*k-7)
  rw [Nat.sub_add_cancel len] at a
  omega

end Collatz.RestartStudy.Packet

namespace Collatz.RestartStudy.Packet

variable (c : ℕ → Bool) (stable : ∀ v, c (shortStep v) = c v)
include stable

theorem tripling_even (n : ℕ) : c (2*n) = c n := by
  simpa [shortStep] using (stable (2*n)).symm

theorem tripling_odd {x y : ℕ} (hx : x%2 = 1) (hy : 3*x+1=2*y) :
    c x = c y := by
  have q : shortStep x = y := by rw [shortStep,if_neg (by omega)]; omega
  exact (stable x).symm.trans (congrArg c q)

theorem tripling_run {n : ℕ} (hn : 0 < n) :
    c (2*n-1) = c (3*n-1) :=
  tripling_odd c stable (by omega) (by omega)

theorem tripling_join {a : ℕ} (ha : a%4 = 3) :
    c (a-1) = c (3*a-1) := by
  let u := (a-1)/2
  let v := (3*u+1)/2
  have hh : c u = c v := tripling_odd c stable (by unfold u; omega)
    (by unfold v u; omega)
  rw [show a-1 = 2*u by unfold u; omega, tripling_even c stable, hh,
      show 3*a-1 = 2*(2*v) by unfold v u; omega, tripling_even c stable,
      tripling_even c stable]

/-- For a positive odd start above one, the orbit has the label of the
preceding half or the next longer odd run. -/
theorem tripling_fork {x : ℕ} (hx : 1 < x) (ho : x%2 = 1) :
    c x = c ((x-1)/2) ∨ c x = c (2*x+1) := by
  have aux (m : ℕ) (hm : 0 < m) (a : ℕ) (ha : a%2=1) :
      c (3*(a*m)-1) = c (a*m-1) ∨ c (3*(a*m)-1) = c (3*(3*(a*m))-1) := by
    induction m using Nat.strong_induction_on generalizing a with
    | h m ih =>
      by_cases odd : m%2 = 1
      · have ha' : (a*m)%2 = 1 := by rw [Nat.mul_mod,ha,odd]
        by_cases hq : (a*m)%4=3
        · exact Or.inl (tripling_join c stable hq).symm
        · exact Or.inr (tripling_join c stable (by omega))
      · let t := m/2
        have ht : 0 < t := by unfold t; omega
        have h1 : 0 < a*t := Nat.mul_pos (by omega) ht
        have sub := ih t (by unfold t; omega) ht (3*a) (by omega)
        rw [show a*m=2*(a*t) by rw [show m=2*t from (by unfold t; omega)] ; ring,
          show 3*(2*(a*t))=2*(3*(a*t)) by ring,
          show 3*(2*(3*(a*t)))=2*(3*(3*(a*t))) by ring,
          tripling_run c stable h1,tripling_run c stable (show 0<3*(a*t) by omega),
          tripling_run c stable (show 0<3*(3*(a*t)) by omega)]
        rw [mul_assoc] at sub
        exact sub
  let m := (x+1)/2
  have hm : 0 < m := by unfold m; omega
  have h := aux m hm 1 (by decide)
  rw [one_mul] at h
  have h1 : c x = c (3*m-1) := by
    rw [show x = 2*m-1 by unfold m; omega]
    exact tripling_run c stable hm
  have h2 : c (2*x+1) = c (3*(3*m)-1) := by
    rw [show 2*x+1=2*(2*m)-1 by unfold m; omega,
        tripling_run c stable (by omega),show 3*(2*m)=2*(3*m) by ring,
        tripling_run c stable (by omega)]
  rw [h1,h2,show (x-1)/2 = m-1 by unfold m; omega]
  exact h

end Collatz.RestartStudy.Packet

namespace Collatz.RestartStudy.Packet

/-- No density inputs. From one failure descend to an odd success whose
triple fails, with an explicit upper bound on the successful index. -/
theorem tripling_witness (c : ℕ → Bool) (stable : ∀ v, c (shortStep v) = c v)
    (one : c 1 = false) (x : ℕ) (pos : 0 < x) (fail : c x = true) :
    ∃ u, u%4=1 ∧ 3*u ≤ 2*x+1 ∧ c u = false ∧ c (3*u) = true := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have big : 1 < x := by
      by_contra h
      rw [show x=1 by omega, one] at fail
      contradiction
    have drop (y : ℕ) (hy : 0 < y) (lt : y < x) (eq : c y = true) :
        ∃ u, u%4=1 ∧ 3*u ≤ 2*x+1 ∧ c u = false ∧ c (3*u) = true := by
      obtain ⟨u,h1,h2,h3,h4⟩ := ih y lt hy eq
      exact ⟨u,h1,by omega,h3,h4⟩
    by_cases e : x%2=0
    · exact drop (x/2) (by omega) (by omega)
        ((tripling_even c stable (x/2)).symm.trans (by rwa [Nat.mul_div_cancel' (by omega : 2 ∣ x)]))
    by_cases q : x%4=1
    · let y := (3*x+1)/4
      have a : c x = c (2*y) := tripling_odd c stable (by omega) (by unfold y; omega)
      rw [a,tripling_even c stable] at fail
      exact drop y (by unfold y; omega) (by unfold y; omega) fail
    obtain h|h := tripling_fork c stable big (by omega)
    · exact drop ((x-1)/2) (by omega) (by omega) (h.symm.trans fail)
    by_cases t : x%3=2
    · let y := (2*x-1)/3
      have a : c y = c x := tripling_odd c stable (by unfold y; omega) (by unfold y; omega)
      exact drop y (by unfold y; omega) (by unfold y; omega) (a.trans fail)
    let y := if x%3=0 then x/3 else (2*x+1)/3
    have hy : y%4=1 ∧ 3*y ≤ 2*x+1 := by unfold y; split <;> omega
    have a : c (3*y) = true := by
      unfold y
      split
      · rwa [show 3*(x/3)=x by omega]
      · rw [show 3*((2*x+1)/3)=2*x+1 by omega, ← h, fail]
    cases b : c y with
    | false => exact ⟨y,hy.1,hy.2,b,a⟩
    | true => exact drop y (by omega) (by omega) b

theorem tripling_floor (c : ℕ → Bool) (stable : ∀ v, c (shortStep v) = c v)
    (one : c 1 = false) {N : ℕ}
    (first : ∀ u, u%4=1 → c u = false → c (3*u) = true → N ≤ u)
    {x : ℕ} (pos : 0 < x) (fail : c x = true) : 3*N ≤ 2*x+1 := by
  obtain ⟨u,a,b,d,e⟩ := tripling_witness c stable one x pos fail
  have h := first u a d e
  omega

end Collatz.RestartStudy.Packet

namespace Collatz.RestartStudy.Packet

def reachesUnit (v : ℕ) : Prop := ∃ t : ℕ, shortStep^[t] v = 1

theorem reachesUnit_step (v : ℕ) : reachesUnit (shortStep v) ↔ reachesUnit v := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t+1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨t,ht⟩
    cases t with
    | zero =>
      have e : v = 1 := ht
      exact ⟨1, by rw [e]; rfl⟩
    | succ t =>
      rw [Function.iterate_succ_apply] at ht
      exact ⟨t,ht⟩

theorem tripling_actual {x : ℕ} (pos : 0 < x) (bad : ¬ reachesUnit x) :
    ∃ u, u%4=1 ∧ 3*u ≤ 2*x+1 ∧ reachesUnit u ∧ ¬ reachesUnit (3*u) := by
  classical
  let c := fun v => decide (¬ reachesUnit v)
  have stable : ∀ v, c (shortStep v) = c v := by
    intro v
    simp only [c, reachesUnit_step]
  have one : reachesUnit 1 := ⟨0,rfl⟩
  obtain ⟨u,a,b,d,e⟩ := tripling_witness c stable (by simp [c,one]) x pos (by simp [c,bad])
  exact ⟨u,a,b,by simpa [c] using d,by simpa [c] using e⟩

theorem tripling_criterion :
    (∀ x, 0 < x → reachesUnit x) ↔
        (∀ u, u%4=1 → reachesUnit u → reachesUnit (3*u)) := by
  constructor
  · intro all u h _
    exact all (3*u) (by omega)
  · intro h x pos
    by_contra bad
    obtain ⟨u,hu,_,a,b⟩ := tripling_actual pos bad
    exact b (h u hu a)

end Collatz.RestartStudy.Packet
