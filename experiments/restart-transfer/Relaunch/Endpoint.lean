import Relaunch.Tripling

/-! The two arms of the tripling test and the least possible failed integer. -/
namespace Collatz.RestartStudy.Packet

/-- A full run of odd steps, including its exact length in the odd count. -/
theorem endpoint_run (g X : ℕ) (pos : 0 < X) :
    shortStep^[g] (2^g*X - 1) = 3^g*X - 1 ∧
    oddInputs g (2^g*X - 1) = g := by
  induction g generalizing X with
  | zero => simp [oddInputs]
  | succ g ih =>
    have ht : 0 < 2^g*X := by positivity
    have ho : (2^(g+1)*X-1)%2 = 1 := by rw [pow_succ',mul_assoc]; omega
    have step : shortStep (2^(g+1)*X-1) = 2^g*(3*X)-1 := by
      rw [shortStep, if_neg (by omega), pow_succ',mul_assoc,
        show 2^g*(3*X)=3*(2^g*X) by ring]
      omega
    obtain ⟨endval,count⟩ := ih (3*X) (by omega)
    rw [Function.iterate_succ_apply, oddInputs, step, ho, endval, count, pow_succ,mul_assoc]
    exact ⟨rfl, by omega⟩

/-- Adding an unexposed binary digit string has an odd affine slope. -/
theorem endpoint_lift (t z a : ℕ) :
    shortStep^[t] (z + 2^t*a) = shortStep^[t] z + 3^(oddInputs t z)*a ∧
    oddInputs t (z + 2^t*a) = oddInputs t z := by
  induction t generalizing z a with
  | zero => simp [oddInputs]
  | succ t ih =>
    have par : (z+2^(t+1)*a)%2 = z%2 := by rw [pow_succ',mul_assoc]; omega
    have st : shortStep (z + 2^(t+1)*a) = shortStep z + 2^t*(3^(z%2)*a) := by
      unfold shortStep
      rw [par,pow_succ',mul_assoc]
      split
      · simp only [*,pow_zero,one_mul]
        omega
      · rw [show z%2=1 by omega,pow_one,show 2^t*(3*a)=3*(2^t*a) by ring]
        omega
    obtain ⟨v,n⟩ := ih (shortStep z) (3^(z%2)*a)
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,oddInputs,oddInputs,par,st,v,n]
    rw [pow_add]
    constructor
    · ring
    · rfl

theorem endpoint_base (n : ℕ) (hn : 3 ≤ n) :
    shortStep^[2*n] 1 = 1 ∧ shortStep^[2*n] 3 = 2 ∧
    oddInputs (2*n) 1 = n ∧ oddInputs (2*n) 3 = n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    obtain ⟨a,b,d,e⟩ := ih
    rw [show 2*(n+1)=2+2*n by omega,Function.iterate_add_apply,
      Function.iterate_add_apply, a,b,
      show 2+2*n=2*n+2 by omega,oddInputs_add,oddInputs_add,a,b,d,e]
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- Both endpoint values and both counts in N4953 for all lengths and lifts. -/
theorem endpoint_pair {n p a X : ℕ} (hn : 3 ≤ n) (eq : 1+3^n*a = 2^p*X) :
    let u := 1 + 2^(2*n)*a
    shortStep^[2*n+p] u = X ∧ shortStep^[2*n+p] (3*u) = 3^(p+1)*X-1 ∧
    oddInputs (2*n+p) u = n ∧ oddInputs (2*n+p) (3*u) = n+p := by
  dsimp only
  obtain ⟨a1,b1,c1,d1⟩ := endpoint_base n hn
  obtain ⟨v,k⟩ := endpoint_lift (2*n) 1 a
  obtain ⟨w,l⟩ := endpoint_lift (2*n) 3 (3*a)
  rw [a1,c1,eq] at v
  rw [c1] at k
  rw [b1,d1,show 3^n*(3*a)=3*(3^n*a) by ring] at w
  rw [d1] at l
  have pos : 0 < X := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at eq; omega)
  have w' : shortStep^[2*n] (3*(1+2^(2*n)*a)) = 2^p*(3*X)-1 := by
    rw [show 3*(1+2^(2*n)*a)=3+2^(2*n)*(3*a) by ring,w,
        show 2^p*(3*X)=3*(2^p*X) by ring]
    omega
  obtain ⟨out,nodd⟩ := endpoint_run p (3*X) (by omega)
  rw [show 2*n+p=p+2*n by omega,Function.iterate_add_apply,Function.iterate_add_apply,
    v,w',peel_twos,out,pow_succ,mul_assoc,show p+2*n=2*n+p by omega,
    oddInputs_add,oddInputs_add,v,w',k,oddInputs_twos,nodd,
    show 3*(1+2^(2*n)*a)=3+2^(2*n)*(3*a) by ring,l]
  simp

theorem endpoint_reach (t x : ℕ) : reachesUnit (shortStep^[t] x) ↔ reachesUnit x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',reachesUnit_step,ih]

theorem endpoint_transfer (g X : ℕ) (pos : 0 < X) :
    reachesUnit (3^g*X - 1) ↔ reachesUnit (2^g*X - 1) := by
  rw [← (endpoint_run g X pos).1,endpoint_reach]

end Collatz.RestartStudy.Packet

namespace Collatz.RestartStudy.Packet

theorem endpoint_lift_status {n p a X : ℕ} (hn : 3 ≤ n) (eq : 1+3^n*a = 2^p*X) :
    let u := 1 + 2^(2*n)*a
    (reachesUnit u ∧ ¬ reachesUnit (3*u)) ↔
      (reachesUnit X ∧ ¬ reachesUnit (3^(p+1)*X-1)) := by
  obtain ⟨v,w,_,_⟩ := endpoint_pair hn eq
  dsimp only
  rw [← w,← v,endpoint_reach,endpoint_reach]

theorem endpoint_one : reachesUnit 1 := ⟨0,rfl⟩

theorem endpoint_two_halves (n : ℕ) : reachesUnit (2*n) ↔ reachesUnit n := by
  rw [← reachesUnit_step (2*n)]
  simp [shortStep]

theorem endpoint_odd {x y : ℕ} (odd : x%2=1) (v : 3*x+1=2*y) :
    reachesUnit x ↔ reachesUnit y := by
  rw [← reachesUnit_step x,show shortStep x = y by
      rw [shortStep,if_neg (by omega)]; omega]

/-- Every failed positive integer is at least m. -/
def firstFailed (m : ℕ) : Prop :=
  0 < m ∧ ¬ reachesUnit m ∧ ∀ v, 0 < v → v < m → reachesUnit v

theorem firstFailed_exists {x : ℕ} (h : 0 < x) (hx : ¬ reachesUnit x) :
    ∃ m, firstFailed m ∧ m ≤ x := by
  classical
  have ex : ∃ w, 0 < w ∧ ¬ reachesUnit w := ⟨x,h,hx⟩
  have hm := Nat.find_spec ex
  refine ⟨Nat.find ex,⟨hm.1,hm.2,?_⟩,Nat.find_min' ex ⟨h,hx⟩⟩
  intro v hv lt
  by_contra bad
  exact (Nat.not_le_of_lt lt) (Nat.find_min' ex ⟨hv,bad⟩)

theorem firstFailed_residue {m : ℕ} (h : firstFailed m) : m%4=3 ∧ m%3≠2 := by
  obtain ⟨pos,bad,sm⟩ := h
  have gt : 1 < m := by
    by_contra ng
    exact bad ((show m=1 by omega).symm ▸ endpoint_one)
  have odd : m%2=1 := by
    by_contra ng
    have low := (endpoint_two_halves (m/2)).mpr (sm (m/2) (by omega) (by omega))
    exact bad (by rwa [show 2*(m/2)=m by omega] at low)
  constructor
  · by_contra ng
    let z := (3*m+1)/4
    have eq : 3*m+1=2*(2*z) := by unfold z; omega
    exact bad ((endpoint_odd odd eq).mpr
      ((endpoint_two_halves z).mpr (sm z (by unfold z; omega) (by unfold z; omega))))
  · intro rem
    let z := (2*m-1)/3
    have eq : 3*z+1=2*m := by unfold z; omega
    exact bad ((endpoint_odd (by omega) eq).mp (sm z (by omega) (by omega)))

theorem firstFailed_next {m : ℕ} (h : firstFailed m) : ¬ reachesUnit (2*m+1) := by
  classical
  have a := (firstFailed_residue h).1
  obtain ⟨pos,bad,sm⟩ := h
  let c := fun v => decide (¬ reachesUnit v)
  have stable : ∀ v, c (shortStep v) = c v := by
    intro v
    simp only [c,reachesUnit_step]
  have b : c m = true := by simp [c,bad]
  have e : c ((m-1)/2) = false := by
    have small := sm ((m-1)/2) (by omega) (by omega)
    simp [c,small]
  rcases tripling_fork c stable (show 1<m by omega) (by omega) with q | q
  · simp [b,e] at q
  · rw [b] at q
    simpa [c] using q.symm

/-- Excluding a single pair at X controls every integer through 4X−1
provided all earlier pairs have also been excluded. -/
def endpointSwitch (g X : ℕ) : Prop :=
  reachesUnit X ∧ ¬ reachesUnit (3^g*X-1)

theorem firstFailed_endpoints {m : ℕ} (h : firstFailed m) :
    ∃ X, 1 < X ∧ X%3≠0 ∧ m=4*X-1 ∧
      reachesUnit (X-1) ∧ reachesUnit (3*X-1) ∧
      endpointSwitch 2 X ∧ endpointSwitch 3 X := by
  obtain ⟨r,s⟩ := firstFailed_residue h
  have n := firstFailed_next h
  obtain ⟨pos,bad,sm⟩ := h
  have gt : m>3 := by
    by_contra ng
    rw [show m=3 by omega] at bad
    exact bad ⟨5,rfl⟩
  let X := (m+1)/4
  have e : m=4*X-1 := by unfold X; omega
  have p : 0<X := by omega
  have ok := sm X p (by omega)
  refine ⟨X,by omega,by omega,e,sm _ (by omega) (by omega),sm _ (by omega) (by omega),
    ⟨ok,?_⟩,ok,?_⟩
  · rw [endpoint_transfer 2 X p, show 2^2*X-1=m by norm_num; omega]
    exact bad
  · rw [endpoint_transfer 3 X p, show 2^3*X-1=2*m+1 by norm_num; omega]
    exact n

end Collatz.RestartStudy.Packet

namespace Collatz.RestartStudy.Packet

theorem firstFailed_octave {X : ℕ} (gt : 1 < X) (m : firstFailed (4*X-1)) :
    X%2=0 ∨ X%8=7 := by
  have b : ¬ reachesUnit (9*X-1) := by
    change ¬ reachesUnit (3^2*X-1)
    rw [endpoint_transfer _ _ (by omega)]
    exact m.2.1
  have sm := m.2.2
  by_contra n
  by_cases rem : X%4=1
  · let v := (9*X-1)/4
    have e : 9*X-1=2*(2*v) := by unfold v; omega
    rw [e,endpoint_two_halves,endpoint_two_halves] at b
    exact b (sm v (by omega) (by omega))
  · let y := (9*X-1)/2
    let z := (27*X-1)/8
    have e : 9*X-1=2*y := by unfold y; omega
    have f : 3*y+1=2*(2*z) := by unfold z; omega
    rw [e,endpoint_two_halves,endpoint_odd (by omega) f,endpoint_two_halves] at b
    exact b (sm z (by omega) (by omega))

theorem endpoint_first_iff {X : ℕ} (pos : 0 < X) :
    firstFailed (4*X-1) ↔
      endpointSwitch 2 X ∧ ∀ y, 0 < y → y < X → ¬ endpointSwitch 2 y := by
  constructor
  · intro m
    obtain ⟨Y,_,_,e,_,_,sw,_⟩ := firstFailed_endpoints m
    rw [show Y=X by omega] at sw
    refine ⟨sw,?_⟩
    intro y hy lt bad
    exact bad.2 ((endpoint_transfer 2 y hy).mpr (m.2.2 _ (by norm_num; omega)
        (by norm_num; omega)))
  · rintro ⟨sw,first⟩
    refine ⟨by omega,fun h => sw.2 ((endpoint_transfer 2 X pos).mpr h),?_⟩
    intro v hv lt
    by_contra bad
    obtain ⟨m,hm,le⟩ := firstFailed_exists hv bad
    obtain ⟨y,gt,_,e,_,_,switch,_⟩ := firstFailed_endpoints hm
    exact first y (by omega) (by omega) switch

/-- Finite cutoffs in both directions; H=0 is allowed. -/
theorem endpoint_cutoff (H : ℕ) :
    (∀ v, 0 < v → v ≤ 4*H+2 → reachesUnit v) ↔
      (∀ X, 0 < X → X ≤ H → X%3≠0 → (X%2=0 ∨ X%8=7) →
        reachesUnit (X-1) → reachesUnit (3*X-1) → reachesUnit X →
        reachesUnit (9*X-1) ∨ reachesUnit (27*X-1)) := by
  constructor
  · intro all X pos le _ _ _ _ _
    exact Or.inl ((endpoint_transfer 2 X pos).mpr
      (all _ (by norm_num; omega) (by norm_num; omega)))
  · intro test v hv bound
    by_contra bad
    obtain ⟨m,hm,le⟩ := firstFailed_exists hv bad
    obtain ⟨X,gt,r,e,a,b,d,f⟩ := firstFailed_endpoints hm
    have hh := firstFailed_octave gt (show firstFailed (4*X-1) from e ▸ hm)
    rcases test X (by omega) (by omega) r hh a b d.1 with ans | ans
    · exact d.2 ans
    · exact f.2 ans

theorem endpoint_universal :
    (∀ v, 0 < v → reachesUnit v) ↔
    (∀ X, 0 < X → reachesUnit X → reachesUnit (9*X-1) ∨ reachesUnit (27*X-1)) := by
  constructor
  · exact fun all X pos _ => Or.inl (all _ (by omega))
  · intro test v hv
    apply (endpoint_cutoff v).mpr _ v hv (by omega)
    exact fun X pos _ _ _ _ _ h => test X pos h

end Collatz.RestartStudy.Packet
