import DResult
import Batteries.Tactic.OpenPrivate

/-! Take the last odd input of the initial climb from a suffix minimum.
    It descends at step two. The accumulated odd surplus bounds the dates
    of all subsequent low scores, if this minimum never drops. -/
namespace Descent
open Collatz Cycles
open private some_even from DUpgrade

def TopStart (z : ℕ) : Prop := 54000 ≤ z ∧ (z%36 = 17 ∨ z%36 = 29)

theorem first_two {z : ℕ} (hz : TopStart z) :
    z < T₁ z ∧ T₁^[2] z < z ∧ oddCount z 2 = 1 := by
  unfold TopStart at hz
  have h : z%2 = 1 := by omega
  have e : T₁ z % 2 = 0 := by rw [T₁_odd h]; omega
  have lt : z < T₁ z := by rw [T₁_odd h]; omega
  refine ⟨lt,?_,?_⟩
  · change T₁ (T₁ z) < z
    rw [T₁_even e,T₁_odd h]
    omega
  · rw [show 2 = 1+1 from rfl,oddCount_succ,Function.iterate_one,e]
    simp [oddCount,h]

private theorem climb_info {m : ℕ} (r : ℕ)
    (odd : ∀ j < r, T₁^[j] m % 2 = 1) :
    oddCount m r = r ∧ 2^r * (T₁^[r] m + 1) = 3^r*(m+1) := by
  induction r with
  | zero => simp [oddCount]
  | succ r ih =>
    obtain ⟨count,eq⟩ := ih (fun j hj => odd j (by omega))
    have ho := odd r (by omega)
    have step : 2*(T₁ (T₁^[r] m)+1) = 3*(T₁^[r] m+1) := by rw [T₁_odd ho]; omega
    constructor
    · rw [oddCount_succ,count,ho]
    · rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc,step,Nat.mul_left_comm,
        eq,pow_succ' 3,Nat.mul_assoc]

/-- The length r counts odd inputs before z. The condition on n is exact
    integer arithmetic, with K counting odd inputs from z itself. -/
theorem deficit_descent {m r n : ℕ} (hm : 36000 ≤ m) (hr : 0 < r)
    (ho : oddCount m r = r)
    (hk : 401*oddCount (T₁^[r] m) n + 148*r ≤ 253*n) :
    ∃ i ≤ r+n, T₁^[i] m < m := by
  apply drop_by_count hm (by omega : 0 < r+n)
  rw [odd_add,ho]
  omega

theorem late_descent {m r n : ℕ} (hm : 36000 ≤ m) (hr : 0 < r)
    (ho : oddCount m r = r) (hn : 12*r ≤ n)
    (hk : 5*oddCount (T₁^[r] m) n ≤ 3*n) :
    ∃ i ≤ r+n, T₁^[i] m < m :=
  deficit_descent hm hr ho (by omega)

theorem single_descent {m n : ℕ} (hm : Eligible m) (hn : 0 < n)
    (hk : 5*oddCount (T₁ m) n ≤ 3*n) (he : n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 10) :
    ∃ i ≤ 1+n, T₁^[i] m < m := by
  have odd : m%2 = 1 := by have := hm.2.1; omega
  apply deficit_descent hm.1 (by decide : 0 < 1) (by simp [oddCount,odd])
  rw [Function.iterate_one]
  by_contra! hb
  have : n ≤ 11 := by omega
  rcases (show n=1 ∨ n=3 ∨ n=4 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=11 by omega) with
    h|h|h|h|h|h|h|h <;> omega

theorem last_odd {m : ℕ} (h : Eligible m) :
    ∃ r : ℕ, 0 < r ∧ oddCount m r = r ∧ TopStart (T₁^[r] m) ∧ 3^r ∣ T₁^[r] m+1 := by
  classical
  have hit := some_even m
  let e := Nat.find hit
  have he : T₁^[e] m % 2 = 0 := Nat.find_spec hit
  have h₀ : m%2 = 1 := by have := h.2.1; omega
  have h₁ : T₁ m % 2 = 1 := by rw [T₁_odd h₀]; have := h.2.1; omega
  have hl : 2 ≤ e := by
    by_contra! hb
    rcases (show e=0 ∨ e=1 by omega) with v|v
    · rw [v,Function.iterate_zero_apply] at he; omega
    · rw [v,Function.iterate_one] at he; omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hl
  have hodd (j : ℕ) (hj : j < e) : T₁^[j] m % 2 = 1 := by
    have hn : T₁^[j] m % 2 ≠ 0 := Nat.find_min hit hj
    omega
  have hr : e = i+1+1 := by omega
  have hu := unit_forward h.2.2 i
  have hb : m ≤ T₁^[i] m := by
    suffices ∀ j < e, m ≤ T₁^[j] m from this i (by omega)
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ k ih =>
      have := ih (by omega)
      rw [Function.iterate_succ_apply',T₁_odd (hodd k (by omega))]
      omega
  obtain ⟨c,eq⟩ := climb_info (m:=m) (i+1) (fun j hj => hodd j (by omega))
  refine ⟨i+1,by omega,c,?_,?_⟩
  · have ht := hodd (i+1) (by omega)
    rw [hr,Function.iterate_succ_apply',T₁_odd ht] at he
    have := h.1
    have hp := hodd i (by omega)
    unfold TopStart
    rw [Function.iterate_succ_apply',T₁_odd hp] at ht he ⊢
    have hl₁ : 2*((3*T₁^[i] m+1)/2) = 3*T₁^[i] m+1 := by omega
    have hl₂ : ((3*T₁^[i] m+1)/2)%4 = 1 := by omega
    have hex : ((3*T₁^[i] m+1)/2)%18 = 11 ∨ ((3*T₁^[i] m+1)/2)%18 = 17 := by omega
    omega
  · apply ((show Nat.Coprime 3 2 by decide).pow (i+1) (i+1)).dvd_of_dvd_mul_left
    exact ⟨_,eq⟩

/-- A permanent exception forces examples arbitrarily late on that very
    trajectory. Each has a witnessed drop at step two and all its nonpositive
    scores must occur before the stated bound. -/
theorem early_only {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x) (N : ℕ) :
    ∃ i ≥ N, ∃ r : ℕ, 0 < r ∧ TopStart (T₁^[i] x) ∧ 3^r ∣ T₁^[i] x+1 ∧
      ∀ n : ℕ, 5*oddCount (T₁^[i] x) n ≤ 3*n → n < 12*r := by
  obtain ⟨j,hj,y,w⟩ := upgrade_obstruction hx miss N
  obtain ⟨r,hr,c,hz,hd⟩ := last_odd w.base
  refine ⟨r+j,by omega,r,hr,?_⟩
  rw [Function.iterate_add_apply]
  refine ⟨hz,hd,?_⟩
  intro n hlow
  by_contra! h
  obtain ⟨k,_,hk⟩ := late_descent w.base.1 hr c h hlow
  exact (w.lasting k).not_gt hk

/-- The divisibility test is equivalent to n ≥ 12 times the number of
    factors of 3 in z+1. A positive answer remains open. -/
theorem top_iff :
    Conjecture ↔ ∀ z : ℕ, TopStart z →
      ∃ n : ℕ, ¬ 3^(n/12+1) ∣ z+1 ∧ 5*oddCount z n ≤ 3*n := by
  constructor
  · intro h z hz
    obtain ⟨i,hi⟩ := (hit_iff z).mp (h z (by have := hz.1; omega))
    let n := 12*(z+i+2)
    have stop : z+1 < 3^(n/12+1) := by
      have h₁ : z+1 < n/12+1 := by unfold n; omega
      exact h₁.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))
    have cnt := count_after_hit hi n (by unfold n; omega)
    exact ⟨n,fun hd => (not_le_of_gt stop) (Nat.le_of_dvd (by omega) hd),by unfold n at *; omega⟩
  · intro h x hx
    by_contra miss
    obtain ⟨i,_,r,_,hz,hd,hbound⟩ := early_only hx miss 0
    obtain ⟨n,hn,hc⟩ := h _ hz
    have := hbound n hc
    exact hn (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) hd)


/-- The required later dip can be arbitrarily late even with exactly one
    factor of three in z+1. The constructed examples do eventually pass. -/
theorem top_delay (B : ℕ) :
    ∃ z, TopStart z ∧ z%36 = 29 ∧ 3 ∣ z+1 ∧ ¬ 9 ∣ z+1 ∧
      (∀ n : ℕ, 12 ≤ n → n ≤ B → 3*n < 5*oddCount z n) ∧
      ∃ n : ℕ, B < n ∧ 12 ≤ n ∧ 5*oddCount z n ≤ 3*n := by
  let a := max 16 B
  have hb : B ≤ a := le_max_right _ _
  have ha : 16 ≤ a := le_max_left _ _
  obtain ⟨p,z,y,_,hz,_,_,_,_,hres,_,_,_,early,_,late⟩ := exact_delay a ha
  dsimp only at late
  refine ⟨z,⟨hz.1,Or.inr hres⟩,hres,by omega,by omega,?_,?_⟩
  · intro n hn h
    exact early n (by omega) (by omega)
  · exact ⟨a+3+2*a/3,by omega,by omega,by have := late.1; omega⟩

end Descent
