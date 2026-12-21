import Relaunch.Endpoint

/-! A synchronized contact in every long interval at a specified exponent gap. -/
namespace Collatz.RestartStudy.Packet

/-- A unit modulo three has a unit predecessor four shortcut steps away
with exactly one odd step. The affine error costs at most eight. -/
theorem interval_back_four (w : ℕ) (hu : w%3 ≠ 0) :
    ∃ v : ℕ, v%3 ≠ 0 ∧ shortStep^[4] v = w ∧ oddInputs 4 v = 1 ∧
      3*v < 16*w ∧ 16*w ≤ 3*v+8 := by
  have aux (d p y : ℕ) (eq : p+(1+d)=4) (res : 3*y+1=2^(1+d)*w)
      (unit : (2^p*y)%3 ≠ 0) (lo : 3*(2^p*y)<16*w) (hi : 16*w≤3*(2^p*y)+8) :
      ∃ v : ℕ, v%3 ≠ 0 ∧ shortStep^[4] v = w ∧ oddInputs 4 v = 1 ∧
        3*v < 16*w ∧ 16*w ≤ 3*v+8 := by
    refine ⟨2^p*y,unit,?_,?_,lo,hi⟩
    · rw [← eq, Nat.add_comm, Function.iterate_add_apply, peel_twos]
      exact (oddInputs_edge res).1
    · rw [← eq,oddInputs_add,oddInputs_twos,peel_twos,(oddInputs_edge res).2]
  have cs : w%9=2 ∨ w%9=8 ∨ w%9=1 ∨ w%9=4 ∨ w%9=5 ∨ w%9=7 := by omega
  rcases cs with h|h|h|h|h|h
  · apply aux 0 3 ((2*w-1)/3) <;> norm_num <;> omega
  · apply aux 0 3 ((2*w-1)/3) <;> norm_num <;> omega
  · apply aux 1 2 ((4*w-1)/3) <;> norm_num <;> omega
  · apply aux 1 2 ((4*w-1)/3) <;> norm_num <;> omega
  · apply aux 2 1 ((8*w-1)/3) <;> norm_num <;> omega
  · apply aux 3 0 ((16*w-1)/3) <;> norm_num <;> omega

theorem interval_back (g w : ℕ) (hu : w%3 ≠ 0) :
    ∃ v : ℕ, v%3 ≠ 0 ∧ shortStep^[4*g] v = w ∧ oddInputs (4*g) v = g ∧
      3^g*v ≤ 16^g*w ∧ 16^g*w < 3^g*v+16^g := by
  induction g generalizing w with
  | zero => exact ⟨w, hu, rfl, rfl, by simp, by simp⟩
  | succ g ih =>
    obtain ⟨z,hz,step,cnt,lo,hi⟩ := interval_back_four w hu
    obtain ⟨v,hv,endv,odd,left,right⟩ := ih z hz
    refine ⟨v,hv,?_,?_,?_⟩
    · rw [show 4*(g+1)=4+4*g by omega,Function.iterate_add_apply,endv,step]
    · rw [show 4*(g+1)=4*g+4 by omega,oddInputs_add,endv,odd,cnt]
    · have a := Nat.mul_le_mul_left (16^g) (Nat.le_of_lt lo)
      have b := Nat.mul_le_mul_left (16^g) hi
      rw [show 16^g*(3*z)=3*(16^g*z) by ring,show 16^g*(16*w)=16*(16^g*w) by ring] at a
      rw [show 16^g*(16*w)=16*(16^g*w) by ring,show 16^g*(3*z+8)=3*(16^g*z)+8*16^g by ring] at b
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      omega

theorem interval_inverse (g t : ℕ) :
    ∃ r w : ℕ, 0 < r ∧ r ≤ 2^t ∧ 3^g*r=2^t*w+1 := by
  induction t with
  | zero =>
    have h : 0 < 3^g := by positivity
    exact ⟨1,3^g-1,by decide,by simp,by simp;omega⟩
  | succ t ih =>
    obtain ⟨r,w,hr,hb,e⟩ := ih
    have odd : 3^g%2=1 := by
      clear e
      induction g with
      | zero => rfl
      | succ g ih => rw [pow_succ',Nat.mul_mod,ih]
    by_cases p : w%2=0
    · refine ⟨r,w/2,hr,by rw [pow_succ'];omega,?_⟩
      calc
        _ = 2^t*(2*(w/2))+1 := by rw [show 2*(w/2)=w by omega,e]
        _ = _ := by ring
    · refine ⟨r+2^t,(w+3^g)/2,by omega,by rw [pow_succ'];omega,?_⟩
      rw [mul_add,e,pow_succ, mul_assoc]
      rw [show 2*((w+3^g)/2)=w+3^g by omega]
      ring

/-- Every dyadic block admits the same translated pair of indices. -/
theorem interval_contact (g : ℕ) (hg : 0 < g) :
    ∃ v r : ℕ, 0<v ∧ v<r ∧ r≤16^g ∧ r≤v+6^g ∧
      ∀ a : ℕ, shortStep^[4*g] (v+16^g*a) = shortStep^[4*g] (3^g*(r+16^g*a)-1) := by
  obtain ⟨r,w,hr,hb,e⟩ := interval_inverse g (4*g)
  have pow : 2^(4*g)=16^g := by rw [pow_mul];rfl
  rw [pow] at hb e
  have hu : w%3 ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    rw [hk,pow_succ',mul_assoc] at e
    have hc : (16^(k+1)*w)%3=0 := by rw [Nat.mul_mod,h];simp
    have ha := congrArg (fun z : ℕ => z%3) e
    change (3*(3^k*r))%3=(16^(k+1)*w+1)%3 at ha
    rw [Nat.mul_mod_right,Nat.add_mod,hc] at ha
    contradiction
  obtain ⟨v,hv,endv,odd,l,u⟩ := interval_back g w hu
  have p : 0<3^g := by positivity
  refine ⟨v,r,by omega,by
    by_contra h
    have le := Nat.mul_le_mul_left (3^g) (Nat.le_of_not_lt h)
    omega,hb,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ p
    have b : 16^g ≤ 3^g*6^g := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    rw [mul_add];omega
  · intro a
    have f := (endpoint_lift (4*g) v a).1
    rw [pow,endv,odd] at f
    rw [f,show 3^g*(r+16^g*a)-1=2^(4*g)*(w+3^g*a) by
      rw [mul_add,e,pow,show 3^g*(16^g*a)=16^g*(3^g*a) by ring,mul_add]
      omega,peel_twos]

end Collatz.RestartStudy.Packet

namespace Collatz.RestartStudy.Packet

theorem interval_shift {v m : ℕ} (hv : 0<v) (le : v≤m) (b : ℕ) :
    ∃ q : ℕ, b < v+m*q ∧ v+m*q ≤ b+m := by
  let z := b+m-v
  have p : 0<m := by omega
  have id := Nat.mod_add_div z m
  have rem := Nat.mod_lt z p
  have defn : z+v=b+m := by unfold z; omega
  exact ⟨z/m,by omega,by omega⟩

/-- Same date, exact common value, two indices in the specified interval. -/
theorem interval_meet (g b : ℕ) (hg : 0<g) :
    ∃ v x : ℕ, b<v ∧ v<x ∧ x≤b+16^g+6^g ∧
      shortStep^[4*g] v = shortStep^[4*g] (3^g*x-1) := by
  obtain ⟨u,r,hu,lt,le,d,contact⟩ := interval_contact g hg
  obtain ⟨q,a,h⟩ := interval_shift hu (lt.le.trans le) b
  exact ⟨u+16^g*q,r+16^g*q,a,by omega,by omega,contact q⟩

/-- In any interval of successes of length 16^g+6^g, at least one partner
also reaches one. This needs no distributional estimates. -/
theorem interval_partner (g b : ℕ) (hg : 0<g)
    (all : ∀ v, b<v → v≤b+16^g+6^g → reachesUnit v) :
    ∃ x : ℕ, b<x ∧ x≤b+16^g+6^g ∧ reachesUnit (3^g*x-1) := by
  obtain ⟨v,x,h,lt,hx,meet⟩ := interval_meet g b hg
  have a := (endpoint_reach (4*g) v).mpr (all v h (by omega))
  rw [meet,endpoint_reach] at a
  exact ⟨x,by omega,hx,a⟩

theorem interval_length (g b L : ℕ) (hg : 0<g)
    (bad : ∀ v, b<v → v≤b+L → endpointSwitch g v) : L < 16^g+6^g := by
  by_contra ne
  obtain ⟨x,hx,le,ok⟩ := interval_partner g b hg
    (fun v a c => (bad v a (by omega)).1)
  exact (bad x hx (by omega)).2 ok

/-- Two offsets in a box suffice to force an exact meeting. -/
theorem interval_corner (i k z : ℕ) (hz : 0<z) :
    shortStep^[k] (3^i*(2^k*z)-1) =
      shortStep^[k] (3^(i+k)*(2^k*z)-2^k) := by
  have a : 0<3^i*z := by positivity
  have b : 0<3^k*(3^i*z) := by positivity
  rw [show 3^i*(2^k*z)=2^k*(3^i*z) by ring,
    show 3^(i+k)*(2^k*z)-2^k=2^k*(3^k*(3^i*z)-1) by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_add]; congr 1;ring,
    (endpoint_run k (3^i*z) a).1,peel_twos]

/-- We only use the positive shifts of X and negative shifts of its images. -/
theorem interval_box (g r X : ℕ)
    (good : ∀ i e, i≤r → e≤2^r → reachesUnit (3^i*(X+e)-1))
    (bad : ∀ e b, e≤2^r → b≤2^r → ¬ reachesUnit (3^g*(X+e)-b)) :
    2*r<g := by
  by_contra h
  let i := min g r
  let k := g-i
  have le : i≤r := by unfold i; omega
  have h1 : i+k=g := by unfold k i; omega
  have h2 : k≤r := by unfold k i; omega
  have pow := Nat.pow_le_pow_right (by decide : 0<2) h2
  have p : 0<2^k := by positivity
  obtain ⟨q,lo,hi⟩ := interval_shift p (le_refl _) X
  let e := 2^k+2^k*q-X
  have eq : X+e=2^k*(q+1) := by unfold e; rw [Nat.mul_add, mul_one]; omega
  have el : e≤2^r := by unfold e;omega
  have ok := (endpoint_reach k _).mpr (good i e le el)
  rw [eq,interval_corner i k (q+1) (by omega),h1,←eq,endpoint_reach] at ok
  exact bad e (2^k) el pow ok

end Collatz.RestartStudy.Packet
