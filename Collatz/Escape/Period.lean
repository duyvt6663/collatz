import Collatz.Escape.BinaryCut

/-!
# A period for the unrestricted set of winning starts

It suffices to compare with rivals having at most K additional odd
inputs, where 3^K ≥ 2^n. A longer list of odd inputs would already
give a defeating suffix. This reduces the translation needed for
all relevant inverse paths to the single period 2^n * 3^K.
-/

namespace Collatz.Escape
open Cycles

theorem block_translate (x m q : ℕ) :
    oddCount (x + 2^m*q) m = oddCount x m ∧
    T₁^[m] (x + 2^m*q) = T₁^[m] x + 3^oddCount x m * q := by
  induction m generalizing x q with
  | zero => simp [oddCount]
  | succ m ih =>
    have ht : T₁ (x + 2^(m+1)*q) = T₁ x + 2^m * (3^(x%2)*q) := by
      rw [pow_succ', mul_assoc,T₁,T₁,Nat.add_mul_mod_self_left]
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · simp only [h,pow_zero,one_mul,if_true]
        omega
      · simp only [h,pow_one,mul_left_comm (2^m) 3, Nat.one_ne_zero,if_false]
        omega
    rw [odd_front,odd_front x,Function.iterate_succ_apply,Function.iterate_succ_apply,ht,
      (ih (T₁ x) (3^(x%2)*q)).1,(ih (T₁ x) (3^(x%2)*q)).2,pow_add 3,mul_assoc]
    rw [pow_succ' 2 m,mul_assoc 2,Nat.add_mul_mod_self_left]
    exact ⟨rfl,rfl⟩

private def preferred (x n y m : ℕ) : Prop :=
  3^oddCount y m * 2^n < 3^oddCount x n * 2^m ∨
    (m = n ∧ oddCount y m = oddCount x n ∧ x ≤ y)

private theorem preferred_iff {x n y m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : T₁^[m] y = T₁^[n] x) :
    preferred x n y m ↔ score y m < score x n ∨
      (m = n ∧ score y m = score x n ∧ x ≤ y) := by
  refine or_congr (rival_lt_iff hx hy he).symm (and_congr_right fun hm => ?_)
  subst m
  refine and_congr_left fun _ => ?_
  have hp : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_eq hy,score_eq hx,he,div_eq_div_iff (by positivity) (by positivity),
    mul_left_inj' (by positivity : (2:ℝ)^n * T₁^[n] x ≠ 0)]
  exact (pow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num)).eq_iff.symm

/-- If a rival has too many odd inputs, dropping its first step still
beats the candidate. Induction on duration then gives a shorter witness. -/
private theorem short_test {x n K : ℕ} (hx : 0 < x) (hk : 2^n ≤ 3^K) :
    competes x n ↔ ∀ y m : ℕ, 0 < y → m ≤ 2*n → T₁^[m] y = T₁^[n] x →
      oddCount y m ≤ oddCount x n + K → preferred x n y m := by
  rw [competes_iff]
  constructor
  · exact fun h y m hy hm he _ => (preferred_iff hx hy he).mpr (h y m hy hm he)
  · intro h y m hy hm he
    apply (preferred_iff hx hy he).mp
    induction m generalizing y with
    | zero => exact h y 0 hy hm he (by simp [oddCount])
    | succ m ih =>
      by_cases hc : oddCount y (m+1) ≤ oddCount x n + K
      · exact h y _ hy hm he hc
      rw [odd_front] at hc
      have hl : oddCount x n + K ≤ oddCount (T₁ y) m := by omega
      have hi := ih (T₁ y) (iterate_T₁_pos hy 1) (by omega) he
      have hle : 3^oddCount (T₁ y) m * 2^n ≤ 3^oddCount x n * 2^m := by
        rcases hi with lt | ⟨eq,eq',_⟩
        · exact lt.le
        · rw [eq',eq]
      have hlt : 3^oddCount x n * 2^m < 3^oddCount (T₁ y) m * 2^n := by
        calc
          _ < 3^oddCount x n * 2^(n+n) := by
            exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega)) (by positivity)
          _ ≤ _ := by
            rw [pow_add,← mul_assoc]
            apply Nat.mul_le_mul_right
            exact (Nat.mul_le_mul_left _ hk).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hl)
      exact False.elim (hlt.not_ge hle)

private theorem preferred_move {x n y m K : ℕ} :
    preferred (x + 2^n*3^K) n
        (y + 2^m*3^(oddCount x n + K - oddCount y m)) m ↔ preferred x n y m := by
  rw [preferred,preferred,(block_translate x n _).1,(block_translate y m _).1]
  refine or_congr Iff.rfl (and_congr_right fun he => and_congr_right fun ho => ?_)
  rw [ho,he,Nat.add_sub_cancel_left]
  exact Nat.add_le_add_iff_right

private theorem transfer (a b K : ℕ) (h : b ≤ a+K) :
    3^b * 3^(a+K-b) = 3^a * 3^K := by
  rw [← pow_add,← pow_add,Nat.add_sub_of_le h]

/-- A period in the starting integer for the full cross-date comparison,
including its canonical least-start tie rule. -/
theorem competes_period {x n K : ℕ} (hx : 0 < x) (hk : 2^n ≤ 3^K) :
    competes (x + 2^n*3^K) n ↔ competes x n := by
  have hp : 0 < x + 2^n*3^K := by omega
  rw [short_test hp hk,short_test hx hk]
  obtain ⟨hc,ht⟩ := block_translate x n (3^K)
  rw [hc,ht]
  constructor
  · intro h y m hy hm he hb
    apply preferred_move.mp
    apply h _ m (by omega) hm
    · rw [(block_translate y m _).2,he,transfer _ _ _ hb]
    · rwa [(block_translate y m _).1]
  · intro h z m hz hm he hb
    let q := 3^(oddCount x n + K - oddCount z m)
    have hbig : 2^m*q < z := by
      by_contra! hle
      have ha := (block_compare z m q).1.mpr hle
      have hy := iterate_T₁_pos hx n
      unfold q at ha
      rw [he, transfer _ _ _ hb] at ha
      omega
    let y := z - 2^m*q
    have hz' : z = y + 2^m*q := by unfold y; omega
    rw [hz'] at he hb ⊢
    obtain ⟨hcnt,hend⟩ := block_translate y m q
    rw [hcnt] at hb
    have hq : q = 3^(oddCount x n + K - oddCount y m) := by
      have hc' : oddCount z m = oddCount y m := (congrArg (fun i => oddCount i m) hz').trans hcnt
      exact congrArg (fun i => 3^(oddCount x n + K - i)) hc'
    rw [hend,hq,transfer _ _ _ hb] at he
    have hy : 0 < y := by omega
    rw [hq,preferred_move]
    exact h y m hy hm (Nat.add_right_cancel he) hb

end Collatz.Escape
