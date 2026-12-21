import DTwo
import DDelay
import DHardSafe

/-! Finite exclusions for the least start in a missed component. A
    separate exact delay shows why the second parity drop is difficult. -/
namespace Descent
open Collatz Cycles

/-- A finite filter. H can depend on the actual input. -/
def Survives (m H : ℕ) : Prop :=
  Eligible m ∧ (m%3 = 2 → m%9 = 5) ∧ (m%9 = 4 → m%27 = 4) ∧
  ∀ i : Fin (H+1), m ≤ T₁^[i.val] m ∧ SafeTest m (T₁^[i.val] m) ∧
    (0 < i.val → 253*i.val < 401*oddCount m i.val)

instance (m H : ℕ) : Decidable (Survives m H) := by
  unfold Survives Eligible
  infer_instance

theorem Least.survives {m : ℕ} (h : Least m) (H : ℕ) : Survives m H :=
  ⟨h.eligible,h.residues.1,h.residues.2.1,fun i =>
    ⟨h.floor i.val,(test_iff (h.floor _)).mpr (h.safe _),h.prefix _⟩⟩

/-- One fixed witness suffices at all horizons, even if there is only
    one component of trajectories that miss 1. -/
theorem residual_iff (H : ℕ → ℕ) :
    Conjecture ↔ ∀ m : ℕ, Survives m (H m) →
      ∃ n : ℕ, H m < n ∧ 401*oddCount m n ≤ 253*n := by
  constructor
  · intro h m hs
    have hm := hs.1.1
    obtain ⟨i,hi⟩ := (hit_iff m).mp (h m (by omega))
    let n := 5*(i+1)+H m
    have := count_after_hit hi n (by unfold n; omega)
    exact ⟨n,by unfold n; omega,by unfold n at *; omega⟩
  · intro h x hx
    by_contra miss
    obtain ⟨m,_,hl⟩ := least_on_path hx miss
    obtain ⟨n,hn,hk⟩ := h m (hl.survives _)
    exact (not_le_of_gt (hl.prefix n (by omega))) hk

private theorem halves_count (j q : ℕ) : oddCount (2^j*q) j = 0 := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.add_comm j 1, odd_add]
    have he : T₁ (2*(2^j*q)) = 2^j*q := by rw [T₁_even (by omega)]; omega
    rw [Function.iterate_one,he,ih]
    simp [oddCount]

/-- An actual shallow dip at date 2 can take arbitrarily long to improve.
    The next dip of depth at least 2 occurs at the exact stated date. -/
theorem exact_delay (a : ℕ) (ha : 16 ≤ a) :
    ∃ p z y, Eligible p ∧ UpgradeStart z ∧ Eligible y ∧ p < y ∧ y < z ∧
      z < 36*4^a ∧ z%36 = 29 ∧ T₁ p = z ∧ T₁^[2] z = y ∧ 5*oddCount z 2 + 1 = 3*2 ∧
      (∀ k, 2 < k → k ≤ a+2 → 3*k < 5*oddCount z k) ∧
      (∀ k < a+3+(2*a)/3, 3*k < 5*oddCount z k + 2) ∧
      (let n := a+3+(2*a)/3
       5*oddCount z n + 2 ≤ 3*n ∧ ∃ j ≤ n, T₁^[j] z < p) := by
  obtain ⟨p,z,y,hp,hz,hy,py,yz,big,link,hp',_,he,hy',stay,_,div,hrise,mod36⟩ := delayed_upgrade a ha
  have ho : z%2 = 1 := by have := hz.2; omega
  have h2 : oddCount z 2 = 1 := by
    rw [show 2 = 1+1 from rfl, oddCount_succ, Function.iterate_one, he]
    simp [oddCount,ho]
  have hstep (k : ℕ) (hk : k ≤ a+2) : 3*k < 5*oddCount z k + 2 := by
    by_contra! h
    rw [← hp'] at h
    obtain ⟨j,hj,hd⟩ := two_more hp h
    rw [hp'] at hd
    have := stay j (by omega)
    omega
  obtain ⟨q,hq⟩ := div
  have count : ∀ n ≤ a, oddCount y n = n := by
    have hodd (i : ℕ) (hi : i < a) : T₁^[i] y % 2 = 1 := by
      by_contra h
      have ev : T₁^[i] y % 2 = 0 := by omega
      have hv := hrise i hi
      rw [Function.iterate_succ_apply',T₁_even ev] at hv
      omega
    intro n hn
    induction n with
    | zero => simp [oddCount]
    | succ n ih => rw [oddCount_succ,ih (by omega),hodd n (by omega)]
  have htail (j : ℕ) (hj : j ≤ a) : oddCount z (a+2+j) = a+1 := by
    rw [show a+2+j=2+(a+j) by omega,odd_add,h2,hy',odd_add,count a le_rfl,hq]
    rw [← Nat.sub_add_cancel hj, Nat.add_comm (a-j), pow_add, Nat.mul_assoc,halves_count]
    omega
  refine ⟨p,z,y,hp,hz,hy,py,yz,big,mod36,hp',hy',by omega,?_,?_,?_⟩
  · intro k hk hmax
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk.le
    rw [hs,odd_add,h2,hy',count s (by omega)]
    omega
  · intro k hk
    by_cases h : k ≤ a+2
    · exact hstep k h
    have hv := htail (k-(a+2)) (by omega)
    rw [Nat.add_sub_cancel' (by omega : a+2 ≤ k)] at hv
    omega
  · dsimp only
    have hn := htail (1+(2*a)/3) (by omega)
    rw [show a+2+(1+2*a/3)=a+3+2*a/3 by omega] at hn
    have hk : 5*oddCount z (a+3+2*a/3)+2 ≤ 3*(a+3+2*a/3) := by omega
    refine ⟨hk,?_⟩
    rw [← hp'] at hk
    obtain ⟨j,hj,hd⟩ := two_more hp hk
    rw [hp'] at hd
    exact ⟨j,hj,by omega⟩

end Descent
