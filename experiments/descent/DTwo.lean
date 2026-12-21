import DUpgrade
import DLate

/-! A two-unit parity test. Give an odd input two points and an even input
    minus three. A nonpositive score at a positive date proves an actual drop
    above our small range. The remaining question asks for two points more. -/
namespace Descent
open Collatz Cycles

def Dip (z d : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ 5*oddCount z n + d ≤ 3*n

theorem down_by_score {x n : ℕ} (hx : 36000 ≤ x) (hn : 0 < n)
    (hk : 5*oddCount x n ≤ 3*n) : ∃ j ≤ n, T₁^[j] x < x :=
  drop_by_count hx hn (by omega)

theorem dip_drop {x : ℕ} (hx : 36000 ≤ x) (h : Dip x 0) : Falls x := by
  obtain ⟨n,hn,hk⟩ := h
  obtain ⟨j,_,hj⟩ := down_by_score hx hn hk
  refine ⟨j,?_,hj⟩
  exact Nat.pos_of_ne_zero (by rintro rfl; exact (Nat.lt_irrefl x) hj)

private theorem prepend_odd {p : ℕ} (hp : p%2 = 1) (n : ℕ) :
    oddCount p (1+n) = 1 + oddCount (T₁ p) n := by
  rw [odd_add,Function.iterate_one,show oddCount p 1 = 1 by simp [oddCount,hp]]

theorem two_more {p n : ℕ} (hp : Eligible p)
    (h : 5*oddCount (T₁ p) n + 2 ≤ 3*n) :
    ∃ j ≤ n, 3*T₁^[j] (T₁ p) + 1 < 2*T₁ p := by
  have ho : p%2 = 1 := by have := hp.2.1; omega
  have hb : 5*oddCount p (1+n) ≤ 3*(1+n) := by rw [prepend_odd ho]; omega
  obtain ⟨j,hj,drop⟩ := down_by_score hp.1 (by omega) hb
  cases j with
  | zero => exact (Nat.lt_irrefl p drop).elim
  | succ j =>
    rw [Function.iterate_succ_apply] at drop
    refine ⟨j,by omega,?_⟩
    have he : 2*T₁ p = 3*p+1 := by rw [T₁_odd ho]; omega
    omega

private theorem one_two {p : ℕ} (h : ¬ Dip p 0) :
    p%2 = 1 ∧ T₁ p % 2 = 1 := by
  have first : p%2 = 1 := by
    by_contra hn
    exact h ⟨1,by decide,by simp [oddCount, show p%2=0 by omega]⟩
  refine ⟨first,?_⟩
  by_contra hn
  have he : T₁ p % 2 = 0 := by omega
  apply h
  refine ⟨2,by decide,?_⟩
  rw [show 2 = 1+1 from rfl,prepend_odd first]
  norm_num [oddCount,he]

private theorem break_at {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x)
    (start : Eligible x) (safe : Lasting x) (hit : ∃ i, Dip (T₁^[i] x) 0) :
    ∃ k : ℕ, UpgradeStart (T₁^[k+1] x) ∧ Dip (T₁^[k+1] x) 0 ∧ ¬ Dip (T₁^[k+1] x) 2 := by
  classical
  have s : ¬ Dip x 0 := by
    intro hd
    obtain ⟨n,_,hn⟩ := dip_drop start.1 hd
    exact (safe n).not_gt hn
  have hv := Nat.find_spec hit
  have hp : 0 < Nat.find hit := by
    by_contra! he
    rw [show Nat.find hit = 0 by omega,Function.iterate_zero_apply] at hv
    exact s hv
  let k := Nat.find hit - 1
  have heq : Nat.find hit = k+1 := by unfold k; omega
  have prev : ¬ Dip (T₁^[k] x) 0 := Nat.find_min hit (by omega)
  obtain ⟨ho,ho'⟩ := one_two prev
  rw [heq,Function.iterate_succ_apply'] at hv
  refine ⟨k,?_⟩
  rw [Function.iterate_succ_apply']
  refine ⟨?_,hv,?_⟩
  · have hu := unit_forward start.2.2 k
    have hl := large hx miss k
    rw [T₁_odd ho] at ho' ⊢
    unfold UpgradeStart
    omega
  · rintro ⟨n,_,hn⟩
    exact prev ⟨1+n,by omega,by rw [prepend_odd ho]; omega⟩

/-- A single exception produces arbitrarily late starts with a certified
    actual descent but no prefix scoring minus two or lower. -/
theorem two_obstruction {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x) (N : ℕ) :
    ∃ i ≥ N, UpgradeStart (T₁^[i] x) ∧ Dip (T₁^[i] x) 0 ∧ ¬ Dip (T₁^[i] x) 2 := by
  obtain ⟨i,hi,y,w⟩ := upgrade_obstruction hx miss N
  obtain ⟨j,hj⟩ := w.before
  have hit : ∃ k, Dip (T₁^[k] (T₁^[i] x)) 0 := by
    refine ⟨j+1,?_⟩
    rw [Function.iterate_succ_apply, w.next, hj]
    exact ⟨1,by decide,by simp [oddCount]⟩
  obtain ⟨k,h⟩ := break_at (iterate_T₁_pos hx i) (miss_next miss i) w.base w.lasting hit
  rw [← Function.iterate_add_apply] at h
  exact ⟨k+1+i,by omega,h⟩

theorem hit_dip {z : ℕ} (hit : ReachesOne z) (d : ℕ) : Dip z d := by
  obtain ⟨i,hi⟩ := (hit_iff z).mp hit
  let n := 5*(i+1)+2*d
  have h := count_after_hit hi n (by unfold n; omega)
  exact ⟨n,by unfold n; omega,by unfold n at *; omega⟩

/-- A fixed two-unit improvement on already observed dips is enough. -/
theorem two_iff :
    Conjecture ↔ ∀ z : ℕ, UpgradeStart z → Dip z 0 → Dip z 2 := by
  constructor
  · intro h z hz _
    exact hit_dip (h z (by have := hz.1; omega)) 2
  · intro h x hx
    by_contra miss
    obtain ⟨i,_,hz,hd,hno⟩ := two_obstruction hx miss 0
    exact hno (h _ hz hd)

end Descent
