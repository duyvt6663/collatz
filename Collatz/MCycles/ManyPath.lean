import Collatz.MCycles.ManyFinite
import Collatz.MCycles.ManyThirteen
import Collatz.MCycles.SinglePath

/-! A pointwise version for the original, unshortened Collatz trajectory. -/
namespace ManyRise
open Collatz TwoRise

/-- The skipped intermediate value on an odd step is twice the next
    shortcut value. The inequality on the date is strict in that case. -/
theorem align (x i : ℕ) :
    ∃ j : ℕ, (i ≤ 2*j ∧ T^[i] x = T₁^[j] x) ∨
      (i < 2*j ∧ T^[i] x = 2 * T₁^[j] x) := by
  induction i with
  | zero => exact ⟨0, Or.inl ⟨le_rfl, rfl⟩⟩
  | succ i ih =>
    obtain ⟨j, ⟨hij,hstate⟩ | ⟨hij,hstate⟩⟩ := ih
    · refine ⟨j+1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstate]
      generalize T₁^[j] x = v
      unfold T T₁
      split_ifs <;> omega
    · refine ⟨j, Or.inl ⟨by omega, ?_⟩⟩
      rw [Function.iterate_succ_apply', hstate]
      generalize T₁^[j] x = v
      unfold T
      split_ifs <;> omega

def Escapes (x : ℕ) : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ i ≥ N, B < T^[i] x

def CyclicWitness (x : ℕ) : Prop :=
  ∃ i t K D : ℕ, 14 ≤ t ∧ Constraints t (T^[i] x) K D ∧
    Chain (T^[i] x) t (T^[i] x) (T^[i] x) K D ∧ Period t (T^[i] x) D

theorem permanent (x : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x) :
    Escapes x ∨ CyclicWitness x := by
  have bound : NoMCyclesUpTo 2 := fun t ht => up_to_thirteen t (by omega)
  rcases single_path bound x hx miss with he | ⟨j,t,ht,hc⟩
  · left
    intro B
    obtain ⟨N,hN⟩ := he B
    refine ⟨2*N, fun i hi => ?_⟩
    obtain ⟨j,hij⟩ := align x i
    have h := hN j (by omega)
    omega
  · right
    have hbig : 2 < T₁^[j] x := by
      by_contra! h
      have hp := hc.1
      obtain ⟨u,hu⟩ := lift_date x j
      apply miss
      rcases (show T₁^[j] x = 1 ∨ T₁^[j] x = 2 by omega) with h1|h2
      · exact ⟨u,hu.trans h1⟩
      · exact ⟨u+1, by rw [Function.iterate_succ_apply',hu,h2]; rfl⟩
    obtain ⟨l,K,D,b,c,hr⟩ := cycle_bounds hbig hc
    have hd : 0 < D := b.positive.trans_le ((Nat.le_add_left _ _).trans b.falls)
    obtain ⟨i,hi⟩ := lift_date x (l+j)
    rw [Function.iterate_add_apply] at hi
    refine ⟨i,t,K,D,at_least_fourteen b,?_⟩
    rw [hi]
    exact ⟨b,c,rotate hr hd l⟩

theorem bounded_returns {x B : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x)
    (returns : ∀ N : ℕ, ∃ i ≥ N, T^[i] x ≤ B) : CyclicWitness x := by
  rcases permanent x hx miss with he|hc
  · obtain ⟨N,hN⟩ := he B
    obtain ⟨i,hi,hl⟩ := returns N
    exact (not_lt_of_ge hl (hN i hi)).elim
  · exact hc

theorem periodic_misses {x D : ℕ} (hx : 2 < x) (hd : 0 < D) (hr : T₁^[D] x = x) :
    ¬ ReachesOne x := by
  rintro ⟨i,hi⟩
  obtain ⟨j,⟨_,he⟩|⟨_,he⟩⟩ := align x i
  · exact avoids hx hd hr j (he.symm.trans hi)
  · omega

private theorem future_hits {x : ℕ} (h : ReachesOne x) (j : ℕ) : ReachesOne (T^[j] x) := by
  obtain ⟨n,hn⟩ := h
  have hr : T^[3] 1 = 1 := by decide
  refine ⟨n+3*j-j, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega),
    Nat.add_comm n, Function.iterate_add_apply, hn, Function.iterate_mul,
    Function.iterate_fixed hr]

theorem miss_iff (x : ℕ) (hx : 0 < x) :
    ¬ ReachesOne x ↔ Escapes x ∨ CyclicWitness x := by
  refine ⟨permanent x hx, ?_⟩
  rintro (esc|⟨i,t,K,D,_,b,_,hr⟩) hit
  · obtain ⟨N,hN⟩ := esc 1
    obtain ⟨j,hj⟩ := future_hits hit N
    rw [← Function.iterate_add_apply] at hj
    exact (ne_of_gt (hN (j+N) (by omega))) hj
  · have hbig := b.large
    have hd : 0 < D := b.positive.trans_le ((Nat.le_add_left _ _).trans b.falls)
    exact periodic_misses (by omega) hd hr.1 (future_hits hit i)

/-- The remaining unbounded family of finite tests is equivalent to excluding
    all missed starts that return below a fixed ceiling infinitely often. -/
theorem all_tests_iff :
    (∀ t : ℕ, 14 ≤ t → passes t = true) ↔
    ∀ x : ℕ, 0 < x → ¬ ReachesOne x → Escapes x := by
  constructor
  · intro tested x hx miss
    rcases permanent x hx miss with he|⟨i,t,K,D,ht,b,_,hr⟩
    · exact he
    · have hbig := b.large
      have hd : 0 < D := b.positive.trans_le ((Nat.le_add_left _ _).trans b.falls)
      exact ((passes_iff t).mp (tested t ht) (T^[i] x) (by omega)
        ⟨by omega,D,hd,hr⟩).elim
  · intro he t _
    apply (passes_iff t).mpr
    rintro x hx ⟨hp,D,hd,hr,_⟩
    have miss := periodic_misses hx hd hr
    obtain ⟨N,hN⟩ := he x hp miss x
    obtain ⟨r,hjr⟩ := lift_date (T₁ x) (D-1)
    rw [← Function.iterate_succ_apply, show (D-1).succ = D by omega, hr] at hjr
    have step : ∃ i : ℕ, 0 < i ∧ T^[i] x = T₁ x := by
      by_cases h : x%2 = 0
      · exact ⟨1,by decide,by simp [T,T₁,h]⟩
      · refine ⟨2,by decide,?_⟩
        have h' : (3*x+1)%2 = 0 := by omega
        simp [T,T₁,h,h', Function.iterate_succ_apply']
    obtain ⟨i,hi,heq⟩ := step
    have per : T^[r+i] x = x := by rw [Function.iterate_add_apply,heq,hjr]
    have hv := hN ((r+i)*N) (Nat.le_mul_of_pos_left _ (by omega))
    rw [Function.iterate_mul, Function.iterate_fixed per] at hv
    exact (Nat.lt_irrefl x) hv

theorem conjecture_iff :
    Conjecture ↔ (∀ t : ℕ, 14 ≤ t → passes t = true) ∧
      (∀ x : ℕ, 0 < x → ¬ Escapes x) := by
  rw [all_tests_iff]
  constructor
  · intro h
    exact ⟨fun x hx miss => (miss (h x hx)).elim,
      fun x hx esc => (miss_iff x hx).mpr (Or.inl esc) (h x hx)⟩
  · rintro ⟨tested,noescape⟩ x hx
    by_contra miss
    exact noescape x hx (tested x hx miss)

end ManyRise
