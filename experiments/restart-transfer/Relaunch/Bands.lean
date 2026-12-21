import Relaunch.Budget

/-! A moving interval can exclude all fixed starts. We only count
    inputs congruent to 9 modulo 18 inside the interval. -/
namespace Collatz.RestartStudy.Packet

private theorem stretch {x y a b p q t : ℕ}
    (pos : 0<a) (le : a^t≤x) (endpt : a^t*y ≤ b^t*x)
    (price : b^p≤a^(p+q)) : y^p≤x^(p+q) := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos pos t) p)
  calc
    _ = (a^t*y)^p := by rw [mul_pow]
    _ ≤ (b^t*x)^p := Nat.pow_le_pow_left endpt _
    _ = (b^p)^t*x^p := by rw [mul_pow,pow_right_comm b]
    _ ≤ (a^(p+q))^t*x^p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left price _)
    _ = (a^t)^p*((a^t)^q*x^p) := by rw [pow_right_comm a, pow_add, mul_assoc]
    _ ≤ (a^t)^p*(x^q*x^p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left le _))
    _ = _ := by rw [←pow_add, Nat.add_comm q p]

theorem next_band {x : ℕ} (s : Survives x) (p : 2≤x) :
    ∃ z, x<z ∧ z^5≤x^9 ∧ z%18=9 ∧ Survives z := by
  have ev : ∃ i, nextU^[i] x%2=0 := by
    by_contra! bad
    have d := odd_run_dvd (t:=x-1) p (fun i _ => by have := bad i; omega)
    exact (Nat.lt_two_pow_self (n:=x-1)).not_ge (Nat.le_of_dvd (by omega) d)
  let i := Nat.find ev
  let y := nextU^[i] x
  have ei : y%2=0 := Nat.find_spec ev
  have prev (j : ℕ) (l : j < i) : nextU^[j] x%2=1 := by
    have := Nat.find_min ev l
    omega
  have a (j : ℕ) (l : j ≤ i) : 2^j*nextU^[j] x ≤ 3^j*x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : 2*nextU (nextU^[j] x) ≤ 3*nextU^[j] x := by
        rw [nextU,if_pos (prev j l)]
        omega
      rw [Function.iterate_succ_apply',pow_succ 2,mul_assoc,pow_succ' 3,mul_assoc]
      exact (Nat.mul_le_mul_left _ e).trans (by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (ih (by omega)))
  have low : 2^i ≤ x := (Nat.le_of_dvd (by omega : 0<x-1)
      (odd_run_dvd p prev)).trans (Nat.sub_le _ _)
  have ay : y^5 ≤ x^8 := stretch (q:=3) (by decide) low (a i le_rfl) (by decide)
  have sy : Survives y := s.later i
  have py : x≤y := (Nat.le_add_right _ _).trans (s.increase p i)
  have ex : ∃ k, nextU^[k] y%2=1 := by
    by_contra! bad
    have d := even_run_dvd (t:=y) sy (fun k _ => by have := bad k; omega)
    exact (Nat.lt_two_pow_self (n:=y)).not_ge
      ((Nat.pow_le_pow_left (by decide : 2≤8) y).trans (Nat.le_of_dvd (by omega) d))
  let k := Nat.find ex
  let z := nextU^[k] y
  have ok : z%2=1 := Nat.find_spec ex
  have kp : 0<k := by
    by_contra! bad
    have e : z=y := by unfold z;rw [show k=0 by omega];rfl
    omega
  have even (j : ℕ) (l : j<k) : nextU^[j] y%2=0 := by
    have := Nat.find_min ex l
    omega
  have step (j : ℕ) (l : j<k) : 8*nextU (nextU^[j] y)=9*nextU^[j] y := by
    have h := even j l
    have u := sy j
    unfold Allowed at u
    rw [nextU,if_neg (by omega)]
    omega
  have b (j : ℕ) (l : j≤k) : 8^j*nextU^[j] y = 9^j*y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ 8,mul_assoc,step j l,mul_left_comm,
        ih (by omega),pow_succ' 9,mul_assoc]
  have ly := Nat.le_of_dvd (by omega : 0<y) (even_run_dvd sy even)
  have bz : z^8 ≤ y^9 := stretch (q:=1) (by decide) ly (b k le_rfl).le (by decide)
  have hi : (z^5)^8 ≤ (x^9)^8 := by
    rw [pow_right_comm z,pow_right_comm x]
    exact (Nat.pow_le_pow_left bz _).trans (by
      rw [pow_right_comm y]; exact Nat.pow_le_pow_left ay _)
  have last := step (k-1) (by omega)
  have iz : y+k≤z := sy.increase (by omega) k
  have f : z=nextU (nextU^[k-1] y) := by
    rw [←Function.iterate_succ_apply' nextU,show (k-1).succ=k by omega]
  exact ⟨z,by omega,le_of_pow_le_pow_left₀ (n:=8) (by decide) (Nat.zero_le _) hi,
    by omega,sy.later k⟩

theorem in_band {u K : ℕ} (s : Survives u) (p : 2≤u) (l : u<K) (m : 40≤K) :
    ∃ z, K<z ∧ z≤K^2 ∧ z%18=9 ∧ Survives z := by
  have hit : ∃ i, K≤nextU^[i] u := ⟨K,by have := s.increase p K;omega⟩
  let i := Nat.find hit
  let x := nextU^[i] u
  have a : K≤x := Nat.find_spec hit
  have ip : 0 < i := by
    by_contra! b
    have : x=u := by unfold x; rw [show i=0 by omega];rfl
    omega
  have v := Nat.find_min hit (show i-1 < i from by omega)
  have eq : x=nextU (nextU^[i-1] u) := by
    rw [←Function.iterate_succ_apply' nextU,show (i-1).succ=i by omega]
  have h : 2*x ≤ 3*K := by rw [eq,nextU];split <;> omega
  obtain ⟨z,lz,b,c,g⟩ := next_band (s.later i) (show 2≤x by omega)
  refine ⟨z,by omega,?_,c,g⟩
  have ub : (2:ℕ)^9*z^5 ≤ 2^9*(K^2)^5 := by
    calc
      _ ≤ 2^9*x^9 := Nat.mul_le_mul_left _ b
      _ ≤ 3^9*K^9 := by rw [←mul_pow,←mul_pow];exact Nat.pow_le_pow_left h _
      _ ≤ (2^9*K)*K^9 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (n:=5) (by decide) (Nat.zero_le _)
    (Nat.le_of_mul_le_mul_left ub (by decide))

def BandEmpty (K n : ℕ) := ∀ z, K<z → z≤K^2 → z%18=9 →
  ¬∀ j<n, Allowed (nextU^[j] z)

/-- It suffices to find arbitrarily far out one vacant band at
    one depth, even without checking any smaller starts. -/
theorem universal_iff_bands :
    (∀ B, ∃ n, ¬Passes B n) ↔ ∀ L, ∃ K>L, ∃ n, BandEmpty K n := by
  constructor
  · intro h L
    let K := L+1
    obtain ⟨n,f⟩ := h (48*(K^2))
    refine ⟨K,by unfold K;omega,n,?_⟩
    intro z l b e ok
    have a : live (z/3) n := by
      intro j lj
      unfold state
      rw [show 3*(z/3)=z by omega]
      exact ok j lj
    exact f (a.passes (by omega) (by omega))
  · intro h
    rw [←one_depth]
    by_contra! bad
    obtain ⟨u,e,s⟩ := survivor_iff_packets.mpr bad
    obtain ⟨K,l,n,r⟩ := h (u+40)
    obtain ⟨z,a,b,c,g⟩ := in_band s (by omega) (by omega : u<K) (by omega)
    exact r z a b c (fun j _ => g j)

end Collatz.RestartStudy.Packet
