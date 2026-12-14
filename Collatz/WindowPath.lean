import Collatz.CyclesGrid

/-!
W19 grid for either row. Index the odd points of one block by their order
of occurrence. The error on *any* interval is less than one grid spacing.
Hence different positions have different values, even without a least-period
assumption. We use only open windows.
-/

namespace Collatz.Cycles.Window

open Finset Real
noncomputable section

abbrev P : ℕ := 114208327604
abbrev Q : ℕ := 72057431991
inductive Row where
  | a | b

def Row.num : Row → ℕ
  | .a => P
  | .b => 217976794617

def Row.den : Row → ℕ
  | .a => Q
  | .b => 137528045312

variable (G : Row)

lemma den_pos : 0 < G.den := by cases G <;> decide

def Row.d (g : Row) : ℝ := log 2 / g.den
def Row.delta (g : Row) : ℝ := g.num * log 2 - g.den * log 3

lemma qd : (G.den : ℝ) * G.d = log 2 := mul_div_cancel₀ _ (by cases G <;> norm_num [Row.den,Window.Q])
lemma dpos : 0 < G.d := div_pos (log_pos (by norm_num)) (by cases G <;> norm_num [Row.den,Window.Q])
lemma tiny : 0 < G.delta ∧ G.delta < G.d ∧ G.d < 1 / 10^11 := by
  unfold Row.delta Row.d
  cases G <;> norm_num [Row.num,Row.den,Window.P,Window.Q] <;> constructor
  all_goals first | linarith only [log_two_gt, log_three_lt] |
    (constructor <;> linarith only [log_two_lt, log_two_gt, log_three_gt])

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

lemma noThree {L : ℕ} (n : ℕ) (hr : T₁^[L] n = n) (hc : 0 < oddCount n L) (i : ℕ) :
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
  have := (aux L (by rwa [hr])).1
  omega

structure Path (B : ℕ) where
  x : ℕ → ℕ
  h : ℕ → ℕ
  r : ℕ → ℕ
  perm : (range G.den).image r = range G.den
  inj : Set.InjOn r ↑(range G.den)
  distinct : Set.InjOn x ↑(range G.den)
  odd : ∀ i, i < G.den → x i % 2 = 1
  large : ∀ i, i < G.den → B ≤ x i
  avoids : ∀ i, i < G.den → 4 < B → ¬ ReachesOne (x i)
  unit : ∀ i, i < G.den → x i % 3 ≠ 0
  step : ∀ i, i+1 < G.den → ∃ a : ℕ, 0 < a ∧ 2^a * x (i+1) = 3 * x i + 1 ∧
    r (i+1) + G.den * (h (i+1) + a) = r i + G.num + G.den * h i
  band : ∀ i, i < G.den →
    log B + h i * log 2 + r i * G.d - 3*G.d ≤ log (x i) ∧
    log (x i) ≤ log B + h i * log 2 + r i * G.d

def total (B n L : ℕ) : ℝ := ∑ k ∈ range L,
  if T₁^[k] n % 2 = 1 then (B : ℝ) / T₁^[k] n else 0

lemma makePath {B n L : ℕ} (hB : 0 < B) (hc : oddCount n L = G.den)
    (hu : ∀ k, T₁^[k] n % 3 ≠ 0) (ha : 4 < B → ∀ k, ¬ ReachesOne (T₁^[k] n))
    (hsmall : corr n L < G.d)
    (hg : ∀ k, B ≤ T₁^[k] n) :
    ∃ A : Path G B, total B n L = ∑ i ∈ range G.den, (B : ℝ) / A.x i := by
  have hn : 0 < n := hB.trans_le (hg 0)
  have H (i : ℕ) : ∃ k, i < G.den → k < L ∧ oddCount n k = i ∧ T₁^[k] n % 2 = 1 := by
    by_cases hi : i < G.den
    · obtain ⟨k, hk⟩ := locate n L i (hc.symm ▸ hi)
      exact ⟨k, fun _ => hk⟩
    exact ⟨0, fun h => False.elim (hi h)⟩
  choose t ht using H
  let x := fun i => T₁^[t i] n
  have order {i j} (hi : i < G.den) (hj : j < G.den) (h : i < j) : t i < t j := by
    by_contra! h'
    have := monoCount n h'
    rw [(ht i hi).2.1, (ht j hj).2.1] at this
    omega
  have sumEq : total B n L = ∑ i ∈ range G.den, (B : ℝ) / x i := by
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
      have hh := monoCount n (show k+1 ≤ L from mem_range.mp hk)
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
  have hd := dpos G
  obtain ⟨hδ, hdδ, _⟩ := tiny G
  let err := fun i : ℕ => corr n (t i) - (i : ℝ) * (G.delta / G.den)
  have dq : (G.den : ℝ) * (G.delta / G.den) = G.delta :=
    mul_div_cancel₀ _ (by cases G <;> norm_num [Row.den,Window.Q])
  have hpos : 0 < G.delta / G.den := div_pos hδ (by cases G <;> norm_num [Row.den,Window.Q])
  have bounds (i) (hi : i < G.den) : 0 ≤ corr n (t i) ∧ corr n (t i) < G.d ∧
      0 ≤ (i : ℝ) * (G.delta / G.den) ∧ (i : ℝ) * (G.delta / G.den) ≤ G.delta := by
    refine ⟨?_, (Grid.corr_mono hn (ht i hi).1.le).trans_lt hsmall,
      mul_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    · simpa [corr] using Grid.corr_mono hn (Nat.zero_le (t i))
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hpos.le).trans_eq dq
  have hlog (i) (hi : i < G.den) :
      log (x i) = log n + ((i : ℝ) * G.num - t i * (G.den : ℝ)) * G.d + err i := by
    have he : log 3 = G.num * G.d - G.delta / G.den := by
      apply mul_left_cancel₀ (show (G.den : ℝ) ≠ 0 by cases G <;> norm_num [Row.den,Window.Q])
      rw [mul_sub, dq, mul_left_comm, qd G, Row.delta]
      ring
    unfold x err
    rw [log_iterate_T₁ hn, (ht i hi).2.1, he, ← qd G]
    ring
  let c := ⌈(log n - log B) / G.d⌉₊ + 1
  have h0 := sub_nonneg.mpr (log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
    (show (B : ℝ) ≤ n by exact_mod_cast (show B ≤ n from hg 0)))
  have cc : log n - log B + G.d ≤ (c : ℝ) * G.d ∧ (c : ℝ) * G.d ≤ log n - log B + 2*G.d := by
    have h1 := (div_le_iff₀ hd).mp (Nat.le_ceil ((log n - log B) / G.d))
    have h2 := (lt_div_iff₀ hd).mp (show (⌈(log n - log B) / G.d⌉₊ : ℝ) - 1 <
      (log n - log B) / G.d by linarith [Nat.ceil_lt_add_one (div_nonneg h0 hd.le)])
    unfold c
    push_cast
    constructor <;> linarith
  let r := fun i : ℕ => (c+i*G.num) % G.den
  let h := fun i : ℕ => (c+i*G.num) / G.den - t i
  have nc (i) (hi : i < G.den) : t i ≤ (c+i*G.num) / G.den := by
    apply (Nat.le_div_iff_mul_le (den_pos G : 0 < G.den)).mpr
    suffices (t i : ℝ) * G.den ≤ c + (i : ℝ) * G.num by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hd
    have hm := log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
      (show (B : ℝ) ≤ x i by exact_mod_cast hg (t i))
    have he := hlog i hi
    unfold err at he
    obtain ⟨_, b, a, _⟩ := bounds i hi
    linarith only [he, a, b, cc.1, hdδ, hm]
  have de (i) (hi : i < G.den) : r i + G.den * (h i + t i) = c + i*G.num := by
    unfold h r
    rw [Nat.sub_add_cancel (nc i hi), Nat.mod_add_div]
  have ri : Set.InjOn r ↑(range G.den) := by
    intro i hi j hj e
    have em : c+i*G.num ≡ c+j*G.num [MOD G.den] := e
    exact (Nat.ModEq.cancel_right_of_coprime (by cases G <;> decide +kernel : Nat.Coprime G.den G.num)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) em)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have neq (i j) (hi : i < G.den) (hj : j < G.den) (hij : i < j) (eq : x i = x j) : False := by
    have he := hlog i hi
    rw [eq, hlog j hj] at he
    unfold err at he
    have a := Grid.corr_mono hn (order hi hj hij).le
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij.le) hpos.le
    obtain ⟨i1,i2,i3,i4⟩ := bounds i hi
    obtain ⟨j1,j2,j3,j4⟩ := bounds j hj
    have eqn : i*G.num + t j*G.den = j*G.num + t i*G.den := by
      rcases lt_trichotomy (i*G.num + t j*G.den) (j*G.num + t i*G.den) with hl|hl|hl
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
    have := congrArg (fun a => (c + a) % G.den) eqn
    simpa only [← add_assoc, Nat.add_mul_mod_self_right] using this
  refine ⟨⟨x,h,r,?_,ri,?_,fun i hi => (ht i hi).2.2, fun i _ => hg (t i),
    fun i _ h => ha h (t i),fun i _ => hu (t i),
    ?_,?_⟩,sumEq⟩
  · apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (den_pos G : 0 < G.den))
    rw [card_image_of_injOn ri]
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun e => neq j i (mem_range.mp hj) (mem_range.mp hi) e eq.symm)
      (le_of_not_gt fun e => neq i j (mem_range.mp hi) (mem_range.mp hj) e eq)
  · intro i hi
    have h' : i < G.den := by omega
    obtain ⟨lt, st⟩ := between n (t i) (t (i+1)) (ht i h').2.2
      (by rw [(ht i h').2.1, (ht _ hi).2.1])
    refine ⟨_, Nat.sub_pos_of_lt lt, st, ?_⟩
    have e1 := de i h'
    have e2 := de _ hi
    refine Nat.add_right_cancel (m := G.den * t i) ?_
    rw [add_assoc, ← mul_add, add_assoc, Nat.sub_add_cancel lt.le, e2]
    rw [add_assoc (r i + G.num), ← mul_add, add_right_comm (r i), e1]
    ring
  · intro i hi
    have e : (r i : ℝ) + G.den * ((h i : ℝ) + t i) = c + (i : ℝ)*G.num := by exact_mod_cast de i hi
    have e' := congrArg (fun z => z * G.d) e
    have he := hlog i hi
    unfold err at he
    obtain ⟨a,b,u,v⟩ := bounds i hi
    rw [← qd G]
    constructor <;> linarith only [a,b,u,v,he,e',cc.1,cc.2,hdδ]

end
end Collatz.Cycles.Window
