import Collatz.WindowEvaluate
import Collatz.WindowMean

/-!
Join independently checked cells. Apply the resulting mean bound on
successive blocks, each containing one complete turn through the grid.
A block need not be a return, nor must its shortcut length be fixed.
-/
namespace Collatz.Cycles.Window.Packed
open Finset Real

def Cover (C : Scheme) (B z n : ℕ) := ∃ cs, n ≤ C.check B z cs

variable {C : Scheme} {B : ℕ}

lemma finish {z : ℕ} : Cover C B z 0 := ⟨[], Nat.zero_le _⟩

lemma join {z w t cost rest n : ℕ} (e : short C B z w t = cost)
    (h : Cover C B w rest)
    (test : (z < w && w ≤ C.grid.den && fits C.grid z w (C.len+1) && t+C.tip ≤ C.top) = true ∧
      width C.grid B z w + 1 ≤ 128 * 2^(turns C.grid z C.len + 1) ∧
      C.top < 8192 ∧ C.cut ≤ 20 ∧ n ≤ (w-z)*(t+C.tip) - cost + rest) : Cover C B z n := by
  obtain ⟨cs,hc⟩ := h
  obtain ⟨ok,hs,hb,hcut,hn⟩ := test
  have ht := ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have hd := short_correct (C := C) hs hb hcut t ht.2
  rw [e] at hd
  refine ⟨(w,t)::cs,?_⟩
  rw [Scheme.check, if_pos ok]
  exact hn.trans (Nat.add_le_add (Nat.sub_le_sub_left hd _) hc)

lemma corr_le_total {n L : ℕ} (hn : 0 < n) :
    3 * (B : ℝ) * corr n L ≤ total B n L := by
  rw [corr,total,mul_sum]
  apply sum_le_sum
  intro i _
  split_ifs
  · have hx : (0 : ℝ) < T₁^[i] n := by exact_mod_cast iterate_T₁_pos hn i
    refine le_trans (mul_le_mul_of_nonneg_left
      (log_one_add_inv_three_mul_bounds hx le_rfl).2.le (by positivity)) ?_
    exact le_of_eq (by ring)
  · simp

/-- Sum a strict bound over all full blocks of odd inputs. -/
lemma blocks {n q : ℕ} {δ : ℝ} (hq : 0 < q)
    (h : ∀ i k, oddCount (T₁^[i] n) k = q → corr (T₁^[i] n) k < δ)
    {t : ℕ} (ht : 0 < t) (L : ℕ) (hc : oddCount n L = t*q) :
    corr n L < t*δ := by
  induction t, ht using Nat.le_induction generalizing L with
  | base =>
    simpa using h 0 L (by simpa using hc)
  | succ t ht ih =>
    rw [Nat.succ_mul] at hc
    obtain ⟨k,hk,he,_⟩ := locate n L (t*q) (by omega)
    have splitCount : oddCount n L = oddCount n k + oddCount (T₁^[k] n) (L-k) := by
      conv => lhs; rw [← Nat.add_sub_of_le hk.le]
      unfold oddCount
      rw [sum_range_add]
      simp only [add_comm k,Function.iterate_add_apply]
    have splitCorr : corr n L = corr n k + corr (T₁^[k] n) (L-k) := by
      conv => lhs; rw [← Nat.add_sub_of_le hk.le]
      unfold corr
      rw [sum_range_add]
      simp only [add_comm k,Function.iterate_add_apply]
    rw [splitCorr,Nat.cast_succ,add_mul,one_mul]
    exact add_lt_add (ih k he) (h k _ (by omega))

/-- For one block the exact correction is already below a grid slot.
For multiple blocks use the level to bound each correction separately.
Then the checked lower bound on the loss contradicts the cycle identity. -/
lemma exclude {n L t score need : ℕ}
    (hcover : Cover C B 0 score) (hv : C.inputs B)
    (test : 0 < B ∧ C.valid ∧ need + 2*C.len*C.top + (C.grid.den+C.len)*C.tip ≤ score)
    (spacing : t ≠ 1 → (C.grid.den : ℝ) < 3 * B * C.grid.d)
    (gap : (C.slots : ℝ)*C.S*C.grid.den/2 <
      Grid.weight * (C.slots*C.S*(3*B*C.grid.delta) + need) * (69314718 / 10^8))
    (hr : T₁^[L] n = n) (hg : ∀ k, B ≤ T₁^[k] n) (ht : 0 < t)
    (hl : L = t*C.grid.num) (hc : oddCount n L = t*C.grid.den) : False := by
  obtain ⟨cs,hcs⟩ := hcover
  obtain ⟨hb,v,ok⟩ := test
  have hn : 0 < n := hb.trans_le (hg 0)
  have hq := den_pos C.grid
  have hu := noThree n hr (by rw [hc]; exact Nat.mul_pos ht hq)
  have hp : 0 < L := by
    rw [hl]
    exact Nat.mul_pos ht (by cases C.grid <;> decide)
  have ha (hB : 4 < B) (i : ℕ) : ¬ ReachesOne (T₁^[i] n) := by
    intro he
    have hi : T₁^[L] (T₁^[i] n) = T₁^[i] n := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hr]
    have := mem_one_two_of_periodic_reachesOne hp hi he
    have := hg i
    omega
  have he : corr n L = t*C.grid.delta := by
    rw [← cycle_log_identity hn hr,hc,hl,Row.delta]
    push_cast
    ring
  have contradict {x k : ℕ} (hx : 0 < x) (hk : oddCount x k = C.grid.den)
      (hu' : ∀ j, T₁^[j] x % 3 ≠ 0) (ha' : 4 < B → ∀ j, ¬ ReachesOne (T₁^[j] x))
      (hs : corr x k < C.grid.d) (hg' : ∀ j, B ≤ T₁^[j] x) :
      corr x k < C.grid.delta := by
    have upper := mean C cs hb v (ok.trans hcs) hv hk hu' ha' hs hg'
    by_contra! h
    have low := (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 3*B by positivity)).trans
      (corr_le_total hx)
    have hw : 0 ≤ Grid.weight := by norm_num [Grid.weight]
    exact gap.not_ge (le_trans (by gcongr) upper)
  by_cases single : t = 1
  · subst t
    rw [Nat.cast_one, one_mul] at he
    rw [one_mul] at hc
    exact he.not_lt (contradict hn hc hu ha (he.trans_lt (tiny _).2.1) hg)
  specialize spacing single
  apply he.not_lt
  apply blocks hq _ ht L hc
  intro i k hk
  have hg' (j : ℕ) : B ≤ T₁^[j] (T₁^[i] n) := by rw [← Function.iterate_add_apply]; exact hg _
  have hu' (j : ℕ) : T₁^[j] (T₁^[i] n) % 3 ≠ 0 := by rw [← Function.iterate_add_apply]; exact hu _
  have ha' (hB : 4 < B) (j : ℕ) : ¬ ReachesOne (T₁^[j] (T₁^[i] n)) := by
    rw [← Function.iterate_add_apply]; exact ha hB _
  have hs : corr (T₁^[i] n) k < C.grid.d := by
    have hy := (corr_bounds hb hg' (hk.symm ▸ hq : 0 < oddCount (T₁^[i] n) k)).2
    rw [hk] at hy
    exact lt_of_mul_lt_mul_left (hy.trans spacing) (by positivity)
  exact contradict (iterate_T₁_pos hn i) hk hu' ha' hs hg'

end Collatz.Cycles.Window.Packed
