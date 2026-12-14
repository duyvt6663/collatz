import Collatz.CyclesGrid

/-!
Row A of W19, W23 and W27. Index the odd points of one return by their order
of occurrence. The error on *any* interval is less than one grid spacing.
Hence different positions have different values, even without a least-period
assumption. We use only open windows.
-/

namespace Collatz.Cycles.Window

open Finset Real
noncomputable section

abbrev P : ℕ := 114208327604
abbrev Q : ℕ := 72057431991
def d : ℝ := log 2 / Q
def delta : ℝ := P * log 2 - Q * log 3

lemma qd : (Q : ℝ) * d = log 2 := mul_div_cancel₀ _ (by norm_num [Q])
lemma dpos : 0 < d := div_pos (log_pos (by norm_num)) (by norm_num [Q])
lemma tiny : 0 < delta ∧ delta < d ∧ d < 1 / 10^11 := by
  unfold delta d
  norm_num [P, Q]
  constructor
  · linarith only [log_two_gt, log_three_lt]
  constructor <;> linarith only [log_two_lt, log_two_gt, log_three_gt]

lemma monoCount (n : ℕ) : Monotone (oddCount n) :=
  monotone_nat_of_le_succ fun k => by rw [oddCount_succ]; omega

lemma locate (n L i : ℕ) (hi : i < oddCount n L) :
    ∃ k < L, oddCount n k = i ∧ T₁^[k] n % 2 = 1 := by
  induction L with
  | zero => simp [oddCount] at hi
  | succ k ih =>
    rw [oddCount_succ] at hi
    by_cases h : i < oddCount n k
    · obtain ⟨a, ha, e⟩ := ih h
      exact ⟨a, by omega, e⟩
    exact ⟨k, by omega, by omega, by omega⟩

lemma between (n a b : ℕ) (ha : T₁^[a] n % 2 = 1)
    (hb : oddCount n b = oddCount n a + 1) :
    a < b ∧ 2^(b-a) * T₁^[b] n = 3 * T₁^[a] n + 1 := by
  have hab : a < b := by
    by_contra! h
    have := monoCount n h
    omega
  refine ⟨hab, ?_⟩
  induction b with
  | zero => omega
  | succ b ih =>
    rw [oddCount_succ] at hb
    rw [Function.iterate_succ_apply']
    rcases eq_or_lt_of_le (show a ≤ b by omega) with e|e
    · subst b
      rw [T₁_odd ha, show a + 1 - a = 1 by omega, pow_one]
      omega
    have h := monoCount n (show a+1 ≤ b by omega)
    rw [oddCount_succ, ha] at h
    specialize ih (by omega) e
    rw [T₁_even (by omega), show b + 1 - a = b - a + 1 by omega, pow_succ, mul_assoc,
      show 2 * (T₁^[b] n / 2) = T₁^[b] n by omega, ih]

lemma noThree (n : ℕ) (hr : T₁^[P] n = n) (hc : oddCount n P = Q) (i : ℕ) :
    T₁^[i] n % 3 ≠ 0 := by
  have aux (k : ℕ) : T₁^[k] n % 3 = 0 → oddCount n k = 0 ∧ n % 3 = 0 := by
    induction k with
    | zero => simp [oddCount]
    | succ k ih =>
      rw [Function.iterate_succ_apply', oddCount_succ]
      rcases Nat.mod_two_eq_zero_or_one (T₁^[k] n) with h|h
      · rw [T₁_even h, h, add_zero]
        exact fun he => ih (by omega)
      rw [T₁_odd h]
      omega
  intro h
  have h' := (aux i h).2
  have := (aux P (by rwa [hr])).1
  unfold Q at hc
  omega

structure Path (B : ℕ) where
  x : ℕ → ℕ
  h : ℕ → ℕ
  r : ℕ → ℕ
  perm : (range Q).image r = range Q
  inj : Set.InjOn r ↑(range Q)
  distinct : Set.InjOn x ↑(range Q)
  odd : ∀ i, i < Q → x i % 2 = 1
  unit : ∀ i, i < Q → x i % 3 ≠ 0
  step : ∀ i, i+1 < Q → ∃ a : ℕ, 0 < a ∧ 2^a * x (i+1) = 3 * x i + 1 ∧
    r (i+1) + Q * (h (i+1) + a) = r i + P + Q * h i
  band : ∀ i, i < Q →
    log B + h i * log 2 + r i * d - 3*d ≤ log (x i) ∧
    log (x i) ≤ log B + h i * log 2 + r i * d

def total (B n : ℕ) : ℝ := ∑ k ∈ range P,
  if T₁^[k] n % 2 = 1 then (B : ℝ) / T₁^[k] n else 0

lemma makePath {B n : ℕ} (hB : 0 < B) (hr : T₁^[P] n = n) (hc : oddCount n P = Q)
    (hg : ∀ k, B ≤ T₁^[k] n) :
    ∃ A : Path B, total B n = ∑ i ∈ range Q, (B : ℝ) / A.x i := by
  have hn : 0 < n := hB.trans_le (hg 0)
  have H (i : ℕ) : ∃ k, i < Q → k < P ∧ oddCount n k = i ∧ T₁^[k] n % 2 = 1 := by
    by_cases hi : i < Q
    · obtain ⟨k, hk⟩ := locate n P i (hc.symm ▸ hi)
      exact ⟨k, fun _ => hk⟩
    exact ⟨0, fun h => False.elim (hi h)⟩
  choose t ht using H
  let x := fun i => T₁^[t i] n
  have order {i j} (hi : i < Q) (hj : j < Q) (h : i < j) : t i < t j := by
    by_contra! h'
    have := monoCount n h'
    rw [(ht i hi).2.1, (ht j hj).2.1] at this
    omega
  have sumEq : total B n = ∑ i ∈ range Q, (B : ℝ) / x i := by
    rw [total, ← sum_filter]
    symm
    apply sum_bij (fun i _ => t i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (ht i (mem_range.mp hi)).1,
        (ht i (mem_range.mp hi)).2.2⟩
    · intro i hi j hj e
      exact (ht i (mem_range.mp hi)).2.1.symm.trans
        ((congrArg _ e).trans (ht j (mem_range.mp hj)).2.1)
    · intro k hk
      obtain ⟨hk, ho⟩ := mem_filter.mp hk
      have hh := monoCount n (show k+1 ≤ P from mem_range.mp hk)
      rw [oddCount_succ, ho, hc] at hh
      refine ⟨oddCount n k, mem_range.mpr hh, ?_⟩
      obtain ⟨_, he, ha⟩ := ht _ hh
      rcases lt_trichotomy (t (oddCount n k)) k with h|h|h
      · have := monoCount n (Nat.succ_le_of_lt h)
        rw [oddCount_succ, he, ha] at this
        omega
      · exact h
      have := monoCount n (Nat.succ_le_of_lt h)
      rw [oddCount_succ, ho, he] at this
      omega
    · intros; rfl
  have hd := dpos
  obtain ⟨hδ, hdδ, _⟩ := tiny
  have htot : corr n P = delta := by rw [delta, ← cycle_log_identity hn hr, hc]
  let err := fun i : ℕ => corr n (t i) - (i : ℝ) * (delta / Q)
  have dq : (Q : ℝ) * (delta / Q) = delta := mul_div_cancel₀ _ (by norm_num [Q])
  have hpos : 0 < delta / Q := div_pos hδ (by norm_num [Q])
  have bounds (i) (hi : i < Q) : 0 ≤ corr n (t i) ∧ corr n (t i) ≤ delta ∧
      0 ≤ (i : ℝ) * (delta / Q) ∧ (i : ℝ) * (delta / Q) ≤ delta := by
    refine ⟨?_, (Grid.corr_mono hn (ht i hi).1.le).trans_eq htot, mul_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    · simpa [corr] using Grid.corr_mono hn (Nat.zero_le (t i))
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hpos.le).trans_eq dq
  have hlog (i) (hi : i < Q) :
      log (x i) = log n + ((i : ℝ) * P - t i * (Q : ℝ)) * d + err i := by
    have he : log 3 = P * d - delta / Q := by
      apply mul_left_cancel₀ (show (Q : ℝ) ≠ 0 by norm_num [Q])
      rw [mul_sub, dq, mul_left_comm, qd, delta]
      ring
    unfold x err
    rw [log_iterate_T₁ hn, (ht i hi).2.1, he, ← qd]
    ring
  let c := ⌈(log n - log B) / d⌉₊ + 1
  have h0 := sub_nonneg.mpr (log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
    (show (B : ℝ) ≤ n by exact_mod_cast (show B ≤ n from hg 0)))
  have cc : log n - log B + d ≤ (c : ℝ) * d ∧ (c : ℝ) * d ≤ log n - log B + 2*d := by
    have h1 := (div_le_iff₀ hd).mp (Nat.le_ceil ((log n - log B) / d))
    have h2 := (lt_div_iff₀ hd).mp (show (⌈(log n - log B) / d⌉₊ : ℝ) - 1 <
      (log n - log B) / d by linarith [Nat.ceil_lt_add_one (div_nonneg h0 hd.le)])
    unfold c
    push_cast
    constructor <;> linarith
  let r := fun i : ℕ => (c+i*P) % Q
  let h := fun i : ℕ => (c+i*P) / Q - t i
  have nc (i) (hi : i < Q) : t i ≤ (c+i*P) / Q := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < Q)).mpr
    suffices (t i : ℝ) * Q ≤ c + (i : ℝ) * P by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hd
    have hm := log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
      (show (B : ℝ) ≤ x i by exact_mod_cast hg (t i))
    have he := hlog i hi
    unfold err at he
    obtain ⟨_, b, a, _⟩ := bounds i hi
    push_cast at he a ⊢
    linarith only [he, a, b, cc.1, hdδ, hm]
  have de (i) (hi : i < Q) : r i + Q * (h i + t i) = c + i*P := by
    unfold h r
    rw [Nat.sub_add_cancel (nc i hi), Nat.mod_add_div]
  have ri : Set.InjOn r ↑(range Q) := by
    intro i hi j hj e
    have em : c+i*P ≡ c+j*P [MOD Q] := e
    exact (Nat.ModEq.cancel_right_of_coprime (by decide +kernel : Nat.Coprime Q P)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) em)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have neq (i j) (hi : i < Q) (hj : j < Q) (hij : i < j) (eq : x i = x j) : False := by
    have he := hlog i hi
    rw [eq, hlog j hj] at he
    unfold err at he
    have a := Grid.corr_mono hn (order hi hj hij).le
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij.le) hpos.le
    obtain ⟨i1,i2,i3,i4⟩ := bounds i hi
    obtain ⟨j1,j2,j3,j4⟩ := bounds j hj
    push_cast at he b i3 i4 j3 j4
    have eqn : i*P + t j*Q = j*P + t i*Q := by
      rcases lt_trichotomy (i*P + t j*Q) (j*P + t i*Q) with hl|hl|hl
      · have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
          (Nat.succ_le_of_lt hl)) hd.le
        push_cast at k
        linarith only [he, a, b, hdδ, i1,i2,i3,i4,j1,j2,j3,j4, k]
      · exact hl
      have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
        (Nat.succ_le_of_lt hl)) hd.le
      push_cast at k
      linarith only [he, a, b, hdδ, i1,i2,i3,i4,j1,j2,j3,j4, k]
    apply hij.ne (ri (mem_range.mpr hi) (mem_range.mpr hj) _)
    unfold r
    have := congrArg (fun a => (c + a) % Q) eqn
    simpa only [← add_assoc, Nat.add_mul_mod_self_right] using this
  refine ⟨⟨x,h,r,?_,ri,?_,fun i hi => (ht i hi).2.2, fun i _ => noThree n hr hc (t i),
    ?_,?_⟩,sumEq⟩
  · apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < Q))
    rw [card_image_of_injOn ri]
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun e => neq j i (mem_range.mp hj) (mem_range.mp hi) e eq.symm)
      (le_of_not_gt fun e => neq i j (mem_range.mp hi) (mem_range.mp hj) e eq)
  · intro i hi
    have h' : i < Q := by omega
    obtain ⟨lt, st⟩ := between n (t i) (t (i+1)) (ht i h').2.2
      (by rw [(ht i h').2.1, (ht _ hi).2.1])
    refine ⟨_, Nat.sub_pos_of_lt lt, st, ?_⟩
    have e1 := de i h'
    have e2 := de _ hi
    refine Nat.add_right_cancel (m := Q * t i) ?_
    rw [add_assoc, ← mul_add, add_assoc, Nat.sub_add_cancel lt.le, e2]
    rw [add_assoc (r i + P), ← mul_add, add_right_comm (r i), e1]
    ring
  · intro i hi
    have e : (r i : ℝ) + Q * ((h i : ℝ) + t i) = c + (i : ℝ)*P := by exact_mod_cast de i hi
    have e' := congrArg (fun z => z * d) e
    have he := hlog i hi
    unfold err at he
    obtain ⟨a,b,u,v⟩ := bounds i hi
    rw [← qd]
    push_cast at he u v e' ⊢
    constructor <;> linarith only [a,b,u,v,he,e',cc.1,cc.2,hdδ]

end
end Collatz.Cycles.Window
