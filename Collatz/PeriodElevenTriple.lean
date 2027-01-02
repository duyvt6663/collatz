import Collatz.PeriodElevenThreshold
import Collatz.PeriodElevenReuse

/-!
# Two new inputs at one date

The two extra starts have higher rank one step before the common
arrival. Their agreement with the reference is first, including when
earlier comparisons are allowed unequal ages. The integer comparison
clears the denominators in the lower bound for their combined weight.
-/

namespace Collatz.PeriodEleven.Triple

open Collatz.Affine Collatz.Cycles Finset
open Collatz.PeriodEleven.Threshold Collatz.PeriodEleven.Reuse

private def scan (x k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x,k)
  | n+1 => scan (T₁ x) (k + x % 2) n

private theorem scan_eq (x k n : ℕ) :
    scan x k n = (T₁^[n] x, k + oddCount x n) := by
  induction n generalizing x k with
  | zero => simp [scan, oddCount]
  | succ n h =>
    rw [scan, h, Nat.add_comm n 1, iterate_add', oddCount_add, oddCount_one,
        Function.iterate_one, add_assoc]

/-- A new contact if any earlier age was allowed on the second path. -/
def New (p v j : ℕ) : Prop :=
  Contact p v j j ∧ ∀ i < j, ∀ r, ¬ Contact p v i r

private theorem first {p v j : ℕ} (hp : 0 < p) (h : Contact p v (j+1) (j+1))
    (hd : oddCount p j ≠ oddCount v j) : New p v (j+1) := by
  refine ⟨h, ?_⟩
  intro i hi r c
  have hh := h.offset hp c (by omega)
  have he : r = i := by omega
  subst r
  have e : oddCount p (i + (j - i)) = oddCount v (i + (j - i)) := by
    rw [oddCount_add, oddCount_add, c.1, c.2]
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at e
  exact hd e

/-- All the checks on a base use only natural numbers. -/
private def row (p j a z g : ℕ) : Bool :=
  decide (100 ≤ p ∧ p % 2 = 1 ∧ 1000 * (2^(j+1)*z) ≤ 1001 * (3^a*p)) &&
  (scan p 0 (j+1) == (z,a)) && (scan (p+g) 0 (j+1) == (z,a)) &&
  (scan (p+(g+4)) 0 (j+1) == (z,a)) &&
  (scan p 0 j).2 != (scan (p+g) 0 j).2 &&
  (scan p 0 j).2 != (scan (p+(g+4)) 0 j).2

structure Result (p n a z g : ℕ) : Prop where
  size : 100 ≤ p
  isOdd : p % 2 = 1
  reach : Path p n a z
  one : New p (p+g) n
  two : New p (p+(g+4)) n
  weight : 192 * (2^n * z)^2 < 200 * (3^a * p)^2

private theorem liftRow {p j a z g : ℕ} (h : row p j a z g) (u : ℕ) :
    Result (p + 2^(j+1)*u) (j+1) a (z + 3^a*u) g := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, scan_eq, zero_add, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp, ho, bound⟩, hb⟩, h1⟩, h2⟩, d1⟩, d2⟩
  let m := 2^(j+1)*u
  have em : m = 2^j*(2*u) := by simp [m, pow_succ, mul_assoc]
  have lift (x : ℕ) (hx : Path x (j+1) a z) :
      Path (x+m) (j+1) a (z+3^a*u) := hx.lift u
  have b := lift p hb
  have new (k : ℕ) (c : Path (p+k) (j+1) a z)
      (ne : oddCount p j ≠ oddCount (p+k) j) : New (p+m) (p+m+k) (j+1) := by
    rw [add_right_comm p m k]
    have f := lift (p+k) c
    apply first (by omega)
    · unfold Contact
      rw [b.1,b.2]
      exact f
    · have e (x : ℕ) : oddCount (x+m) j = oddCount x j := by
        apply oddCount_eq_of_modEq
        rw [em]
        simp [Nat.ModEq]
      rwa [e, e]
  have hodd : (p+m)%2 = 1 := by rw [em, mul_left_comm]; omega
  refine ⟨by omega, hodd, b, new g h1 d1, new (g+4) h2 d2, ?_⟩
  have bd : 1000 * (2^(j+1)*(z+3^a*u)) ≤ 1001 * (3^a*(p+2^(j+1)*u)) := by
    rw [mul_add (2^(j+1)), mul_add (3^a) p, mul_left_comm (2^(j+1)) (3^a)]
    omega
  have hp' : 0 < 3^a*(p+2^(j+1)*u) := by positivity
  generalize 2^(j+1)*(z+3^a*u) = X at bd ⊢
  generalize 3^a*(p+2^(j+1)*u) = Y at bd hp' ⊢
  nlinarith [Nat.pow_le_pow_left bd 2, sq_pos_of_pos hp']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem firstRow (u : ℕ) :
    Result (2303086471572631655833236311548522010401775 + 2^145*u) 145 92
      (4056171481083388719037763519699229901757081 + 3^92*u) 12 :=
  liftRow (j := 144) (by decide +kernel) u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem secondRow (u : ℕ) :
    Result (4702132308881597429268962420783611920108673445813231 + 2^172*u) 172 109
      (7968055591375734585981898193432941343685653658224768 + 3^109*u) 12 :=
  liftRow (j := 171) (by decide +kernel) u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem thirdRow (u : ℕ) :
    Result (128075150086111153822364271206243516370626057461707144674351878890215 + 2^227*u)
      227 144
      (301381463443317619322221792079894455417473179165815869398623733521985 + 3^144*u) 20 :=
  liftRow (j := 226) (by decide +kernel) u

/-- Two nearby new inputs and the reference supply all nine ordered pairs. -/
theorem Result.win {p n a z g : ℕ} (h : Result p n a z g)
    (hg : 1 ≤ g) (hs : g ≤ 20) (hp : AvoidsOne p) :
    let U := p + (g+4)
    p < U ∧ U < p ^ 3 ∧ 9 ≤ (pairsThrough U).card ∧ U ^ 3 < p ^ 3 * (pairsThrough U).card := by
  classical
  have hsize := h.size
  let S : Finset ℕ := {p, p+g, p+(g+4)}
  let U := p+(g+4)
  have hc : S.card = 3 := by
    have hn : p ∉ ({p+g,p+(g+4)} : Finset ℕ) := by simp; omega
    have hn' : p+g ∉ ({p+(g+4)} : Finset ℕ) := by simp
    unfold S
    rw [card_insert_of_notMem hn, card_insert_of_notMem hn', card_singleton]
  have hz : AvoidsOne z := by
    intro i he
    exact hp (n+i) (by rw [iterate_add', h.reach.1, he])
  have path (x : ℕ) (hx : x ∈ S) : x ∈ Icc 1 U ∧ Path x n a z := by
    simp only [S, mem_insert, mem_singleton] at hx
    have hpath (y : ℕ) (hy : Contact p y n n) : Path y n a z := by
      unfold Contact at hy
      rw [h.reach.1, h.reach.2] at hy
      exact hy
    constructor
    · rw [mem_Icc]; dsimp [U]; omega
    · rcases hx with rfl | rfl | rfl
      · exact h.reach
      · exact hpath _ h.one.1
      · exact hpath _ h.two.1
  have sub : S ×ˢ S ⊆ pairsThrough U := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨ix,px⟩ := path x hx
    obtain ⟨iy,py⟩ := path y hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ix,iy⟩, avoids_of_reach hz px.1,
      avoids_of_reach hz py.1, n, px.1.trans py.1.symm, px.2.trans py.2.symm⟩
  have nine := card_le_card sub
  rw [card_product, hc] at nine
  have hu : U ≤ 2*p := by dsimp [U]; omega
  have hup : U < p^3 := by
    have h2 : 3 ≤ p^2 := le_trans (by decide : 3 ≤ (100:ℕ)^2) (Nat.pow_le_pow_left hsize _)
    rw [pow_succ]
    exact lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_right h2 (by omega))
  have cub : U^3 < p^3 * 9 := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hu 3)
    rw [mul_pow, mul_comm]
    have hpos : 0 < p := by omega
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  exact ⟨by omega, hup, nine, cub.trans_le (Nat.mul_le_mul_left _ nine)⟩

end Collatz.PeriodEleven.Triple
