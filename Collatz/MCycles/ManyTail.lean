import Collatz.MCycles.ManyPath
import Collatz.MCycles.ManyWindow
import Collatz.MCycles.ManyPrefix
import Collatz.MCycles.FutureValley

/-! Pointwise consequences without any assumption that a trajectory repeats. -/
namespace ManyRise
open Collatz TwoRise

theorem repeat_minima {x i j : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x)
    (hij : i < j) (he : T₁^[i] x = T₁^[j] x) : 14 ≤ window x i j := by
  obtain ⟨m,K,b⟩ := repeat_bounds hx miss hij he
  exact at_least_fourteen b

/-- Equal minima must be at least fourteen complete rises apart. -/
theorem fourteen_distinct {x i j : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x)
    (hij : i < j) (hi : Valley x i) (hj : Valley x j) (hw : window x i j ≤ 13) :
    T₁^[i+1] x ≠ T₁^[j+1] x := by
  intro he
  obtain ⟨m,K,b⟩ := window_bounds hx miss hij hi hj he
  have := at_least_fourteen b
  omega

/-- A possible starting value for a suffix which never goes lower. -/
def Eligible (m : ℕ) : Prop := 36000 ≤ m ∧ m%4 = 3 ∧ m%3 ≠ 0

private theorem large_visit {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x) (i : ℕ) :
    36000 ≤ T₁^[i] x := by
  have hp : 0 < T₁^[i] x := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize T₁^[i] x = v at ih ⊢
      unfold T₁
      split_ifs <;> omega
  by_contra! h
  obtain ⟨k,hk⟩ := small_hit _ hp h
  rw [← Function.iterate_add_apply] at hk
  obtain ⟨j,hj⟩ := lift_date x (k+i)
  exact miss ⟨j,hj.trans hk⟩

private theorem residue {m : ℕ} (hm : 1 < m) (h : ∀ k : ℕ, m ≤ T₁^[k] m) :
    m%4 = 3 := by
  have h1 : m ≤ T₁ m := h 1
  have h2 : m ≤ T₁ (T₁ m) := h 2
  unfold T₁ at h1 h2
  split_ifs at h1 h2 <;> omega

/-- Every tail of one missed orbit contains a value that never drops below
    itself. After the first odd input, no future state is divisible by 3. -/
theorem every_tail {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x) (N : ℕ) :
    ∃ i ≥ N, Eligible (T₁^[i] x) ∧ ∀ k : ℕ, T₁^[i] x ≤ T₁^[k] (T₁^[i] x) := by
  classical
  obtain ⟨a,ha,hv⟩ := ThreeRise.future_valley x hx N
  have nonzero (i : ℕ) (hi : a+2 ≤ i) : T₁^[i] x % 3 ≠ 0 := by
    induction i, hi using Nat.le_induction with
    | base =>
      have ho := ((valley_iff x a).mp hv).2
      rw [Function.iterate_succ_apply']
      generalize T₁^[a+1] x = v at ho ⊢
      unfold T₁
      rw [if_neg (by omega)]
      omega
    | succ i _ ih =>
      rw [Function.iterate_succ_apply']
      generalize T₁^[i] x = v at ih ⊢
      unfold T₁
      split_ifs <;> omega
  have hit : ∃ y, ∃ i ≥ a+2, T₁^[i] x = y := ⟨_,a+2,le_rfl,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec hit
  have h (k : ℕ) : T₁^[i] x ≤ T₁^[k] (T₁^[i] x) := by
    rw [← Function.iterate_add_apply, he]
    exact Nat.find_min' hit ⟨k+i,by omega,rfl⟩
  have big := large_visit hx miss i
  exact ⟨i,by omega,⟨big,residue (by omega) h,nonzero i hi⟩,h⟩

/-- One descent target covers both the cyclic and escaping alternatives. -/
theorem descent_iff :
    Conjecture ↔ ∀ m : ℕ, Eligible m → ∃ k : ℕ, T₁^[k] m < m := by
  constructor
  · intro h m he
    have hm := he.1
    obtain ⟨i,hi⟩ := h m (by omega)
    obtain ⟨j,⟨_,hj⟩|⟨_,hj⟩⟩ := align m i
    · exact ⟨j,by omega⟩
    · omega
  · intro h x hx
    by_contra miss
    obtain ⟨i,_,he,hl⟩ := every_tail hx miss 0
    obtain ⟨k,hk⟩ := h _ he
    exact (not_lt_of_ge (hl k)) hk

/-- No fixed number of initial rising steps, even combined with all
    the numerical bounds and the residue filter, ensures permanent avoidance. -/
theorem prefix_obstruction (B : ℕ) :
    ∃ m K D : ℕ, Eligible m ∧ Constraints m m K D ∧
      (∀ i < B, T₁^[i] m < T₁^[i+1] m) ∧ ∃ j : ℕ, T₁^[j] m < m := by
  let a := max B 16
  obtain ⟨m,_,h3,hc,hr,hd⟩ := long_false_positives a (le_max_right _ _)
  have h1 : m < T₁ m := hr 0 (by unfold a; omega)
  have h2 : T₁ m < T₁ (T₁ m) := hr 1 (by unfold a; omega)
  have h4 : m%4 = 3 := by
    unfold T₁ at h1 h2
    split_ifs at h1 h2 <;> omega
  exact ⟨m,_,_,⟨hc.large,h4,by omega⟩,hc,
    fun i hi => hr i (hi.trans_le (le_max_left _ _)),2*a,hd⟩

end ManyRise

namespace ManyRise
open Collatz

set_option exponentiation.threshold 17000 in
/-- At fourteen minima the arithmetic constraints alone have a solution.
    Its proposed least value first drops below itself after 39 steps. -/
theorem boundary_example :
    Eligible 36007 ∧ Constraints 14 36007 10281 16295 ∧
    (∀ i : Fin 39, 36007 ≤ T₁^[i.val] 36007) ∧ T₁^[39] 36007 = 18500 := by
  have hw := integer_window 16295 10281 3000 2650 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  refine ⟨by unfold Eligible; decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have lo : 0 < (↑(16295:ℕ):ℝ)*Real.log 2 - (10281:ℕ)*Real.log 3 :=
    lt_trans (by positivity) hw.1
  have hi : (↑(16295:ℕ):ℝ)*Real.log 2 - (10281:ℕ)*Real.log 3 <
      (↑(14:ℕ):ℝ)/(36007:ℕ) := hw.2.trans (by norm_num)
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,lo,hi,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end ManyRise
