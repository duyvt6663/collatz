import Collatz.PeriodElevenThreshold
import Collatz.PeriodElevenReuse

/-!
# Earlier contacts at a repeated destination

A return at the penultimate state preserves the incoming reference edge.
Removing it from the reference and the same number of odd departures
from the competitor preserves first contact in both directions. The
removed sections need not have equal duration.
-/

namespace Collatz.PeriodEleven.Laps

open Collatz.Affine Collatz.Cycles Finset
open Collatz.PeriodEleven.Threshold Collatz.PeriodEleven.Reuse

/-- Exclude all contacts at earlier dates, whatever the competing age. -/
def Fresh (p v j r : ℕ) : Prop :=
  Contact p v j r ∧ ∀ i < j, ∀ s, ¬ Contact p v i s

theorem fresh_iff {p v j r : ℕ} (hp : 0 < p) :
    Fresh p v (j+1) (r+1) ↔
      Contact p v (j+1) (r+1) ∧ T₁^[r] v ≠ T₁^[j] p := by
  constructor
  · rintro ⟨h, hfirst⟩
    refine ⟨h, fun e => hfirst j (by omega) r ⟨e, ?_⟩⟩
    have f := h.2
    rw [oddCount_succ, oddCount_succ, e] at f
    omega
  · rintro ⟨h,hne⟩
    refine ⟨h, fun i hi s prev => ?_⟩
    have off := h.offset hp prev hi.le
    apply hne
    rw [show r = s+(j-i) by omega, iterate_add', prev.1, ← iterate_add',
      Nat.add_sub_of_le (show i ≤ j by omega)]

/-- Strip an entire return on the reference and a prefix of its rank on v. -/
theorem strip {p v u j r t L Q : ℕ} (hp : 0 < p)
    (lap : Path (T₁^[j] p) L Q (T₁^[j] p)) (cut : Path v t Q u) :
    Fresh p v (j+L+1) (t+r+1) ↔ Fresh p u (j+1) (r+1) := by
  rw [fresh_iff hp, fresh_iff hp]
  have e : T₁^[j+L] p = T₁^[j] p := by rw [iterate_add', lap.1]
  have a : oddCount p (j+L+1) = Q + oddCount p (j+1) := by
    rw [oddCount_succ, e, oddCount_add, lap.2, oddCount_succ]
    omega
  simp only [Contact, Reuse.Path, a, Nat.add_assoc t r 1, iterate_add' v t,
    cut.1, oddCount_add v t, Nat.add_left_cancel_iff, cut.2,
    Function.iterate_succ_apply' T₁ (j+L), e, Function.iterate_succ_apply' T₁ j]

/-- There is an odd state just before the next odd departure. -/
theorem split_odd {v r Q : ℕ} (h : Q < oddCount v r) :
    ∃ t < r, oddCount v t = Q ∧ T₁^[t] v % 2 = 1 := by
  induction r with
  | zero => simp at h
  | succ r ih =>
    by_cases lt : Q < oddCount v r
    · obtain ⟨t,ht,e,b⟩ := ih lt
      exact ⟨t,by omega,e,b⟩
    rw [oddCount_succ] at h
    exact ⟨r,by omega,by omega,by omega⟩

/-- A first contact on a repeated edge comes from a first contact
on the preceding copy of the edge. -/
theorem peel {p v j r L Q : ℕ} (hp : 0 < p) (hj : 0 < oddCount p (j+1))
    (lap : Path (T₁^[j] p) L Q (T₁^[j] p))
    (h : Fresh p v (j+L+1) r) :
    ∃ t s u, r = t+s+1 ∧ Q ≤ t ∧ u % 2 = 1 ∧ Path v t Q u ∧
      Fresh p u (j+1) (s+1) := by
  have e : T₁^[j+L] p = T₁^[j] p := by rw [iterate_add', lap.1]
  have lt : Q < oddCount v r := by
    rw [h.1.2, oddCount_succ, e, oddCount_add, lap.2]
    rw [oddCount_succ] at hj
    omega
  obtain ⟨t,ht,a,b⟩ := split_odd lt
  have path : Path v t Q (T₁^[t] v) := ⟨rfl,a⟩
  have hr : r = t + (r - t - 1) + 1 := by omega
  refine ⟨t,r-t-1,_,hr,a ▸ oddCount_le v t,b,path,(strip hp lap path).mp ?_⟩
  rwa [← hr]

/-- At a new negative record by m units, every complete earlier turn
requires a prefix with at least the return rank, m steps ahead of time. -/
theorem record_lead {p v j r L Q m d : ℕ} (hp : 0 < p)
    (hj : 0 < oddCount p (j+1))
    (lap : Path (T₁^[j] p) L Q (T₁^[j] p))
    (h : Fresh p v (j+L+1) r) (early : r + d + m = j+L+1)
    (prior : ∀ u s, u % 2 = 1 → Fresh p u (j+1) s → j+1 ≤ s+d) :
    Q + m ≤ L ∧ Q ≤ oddCount v (L-m) := by
  obtain ⟨t,s,u,hr,ht,hu,cut,prev⟩ := peel hp hj lap h
  have old := prior u (s+1) hu prev
  exact ⟨by omega, cut.2 ▸ oddCount_mono v (show t ≤ L-m by omega)⟩


/-- A no-win hypothesis and minimality in a form valid for every cutoff. -/
structure Singleton (p : ℕ) : Prop where
  pos : 0 < p
  perm : AvoidsOne p
  least : ∀ v : ℕ, 0 < v → AvoidsOne v → p ≤ v
  bound : ∀ U : ℕ, p^3 * (pairsThrough U).card ≤ U^3

theorem two_diagonals {p v : ℕ} (hyp : Singleton p) (hv : 0 < v)
    (miss : AvoidsOne v) (hne : v ≠ p) : 2*p^3 ≤ v^3 := by
  classical
  have pv := hyp.least v hv miss
  have p1 := hyp.pos
  let S : Finset (ℕ × ℕ) := {(p,p),(v,v)}
  have sub : S ⊆ pairsThrough v := by
    intro z hz
    simp only [S, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega,pv⟩,mem_Icc.mpr ⟨by omega,pv⟩⟩,
        hyp.perm,hyp.perm,0,rfl,rfl⟩
    · exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩,
        miss,miss,0,rfl,rfl⟩
  have card : S.card = 2 := by simp [S, Ne.symm hne]
  rw [mul_comm, ← card]
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (hyp.bound v)

/-- A contact m steps early forces a large corrected height. -/
theorem early_height {p v j r m : ℕ} (hyp : Singleton p)
    (h : Contact p v j r) (hm : 0 < m) (early : j = r + m) :
    2 * (2^m * 3^(oddCount p j) * p)^3 ≤ (2^j * T₁^[j] p)^3 := by
  have hp := hyp.pos
  have pos := iterate_T₁_pos hp j
  have miss : AvoidsOne (T₁^[j] p) := by
    intro i hi
    exact hyp.perm (j+i) (by rw [iterate_add',hi])
  have diff : v ≠ p := by
    rintro rfl
    have len := Reuse.Path.unique pos h
      (show Reuse.Path v j (oddCount v j) (T₁^[j] v) from ⟨rfl,rfl⟩)
    omega
  obtain ⟨hv,bd⟩ := h.bounds pos
  have low := two_diagonals hyp hv (avoids_of_reach miss h.1) diff
  have high : 2^m * 3^(oddCount p j) * v ≤ 2^j * T₁^[j] p := by
    calc
      _ = 2^m * (v * 3^(oddCount p j)) := by ring
      _ ≤ 2^m * (2^r * T₁^[j] p) := Nat.mul_le_mul_left _ bd
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_comm m, ← early]
  rw [mul_pow, ← mul_assoc, mul_comm 2, mul_assoc]
  exact (Nat.mul_le_mul_left _ low).trans (by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left high _)

/-- A direct exclusion test on the unrounded reference height. -/
theorem no_short {p v j r : ℕ} (hyp : Singleton p)
    (h : Contact p v j r)
    (small : (2^j * T₁^[j] p)^3 < 16 * (3^(oddCount p j) * p)^3) : j ≤ r := by
  by_contra! lt
  have e := early_height hyp h (m := j-r) (by omega) (by omega)
  have a : 2 ≤ 2^(j-r) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j-r by omega)
  have b := Nat.pow_le_pow_left (Nat.mul_le_mul_right (3^(oddCount p j) * p) a) 3
  rw [mul_pow 2] at b
  rw [mul_assoc (2^(j-r))] at e
  omega

/-- A fixed terminal list can have a different sublist for each padded
age. Charge actual padded heights. The terminal affine upper may exceed U. -/
theorem grid_squares {p z a U : ℕ} {S : Finset ℕ} {r : ℕ → ℕ}
    (hyp : Singleton p) (hz : AvoidsOne z) (h : Contacts S r z a)
    (I : Finset ℕ) (F : ℕ → Finset ℕ)
    (subset : ∀ R ∈ I, F R ⊆ S)
    (bounded : ∀ R ∈ I, ∀ v ∈ F R, r v ≤ R ∧ pad R (r v) v ≤ U) :
    p^3 * (∑ R ∈ I, (F R).card ^ 2) ≤ U^3 := by
  classical
  let G := fun R => (F R).image fun v => pad R (r v) v
  have inc (R : ℕ) (hR : R ∈ I) : G R ⊆ starts S r R := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨subset R hR hv,(bounded R hR v hv).1⟩,rfl⟩
  have card (R : ℕ) (hR : R ∈ I) : (G R).card = (F R).card := by
    apply card_image_iff.mpr
    intro v hv w hw he
    exact (pad_unique (h.odd v (subset R hR hv)) (h.odd w (subset R hR hw))
      (bounded R hR v hv).1 (bounded R hR w hw).1 he).1
  have cap (R : ℕ) (hR : R ∈ I) (x : ℕ) (hx : x ∈ G R) : x ≤ U := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (bounded R hR v hv).2
  let f := fun R => G R ×ˢ G R
  have dj : (I : Set ℕ).PairwiseDisjoint f := by
    intro R hR Q hQ ne
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (h.disjoint ne)
      (inc R hR (mem_product.mp hx).1) (inc Q hQ (mem_product.mp hy).1)
  have sub : I.biUnion f ⊆ pairsThrough U := by
    intro z' hz'
    obtain ⟨R,hR,hmem⟩ := mem_biUnion.mp hz'
    obtain ⟨hx,hy⟩ := mem_product.mp hmem
    obtain ⟨px,ex,ax⟩ := h.mem_starts (inc R hR hx)
    obtain ⟨py,ey,ay'⟩ := h.mem_starts (inc R hR hy)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨px,cap R hR _ hx⟩,
      mem_Icc.mpr ⟨py,cap R hR _ hy⟩⟩,avoids_of_reach hz ex,
      avoids_of_reach hz ey,R,ex.trans ey.symm,ax.trans ay'.symm⟩
  refine le_trans (Nat.mul_le_mul_left _ ?_) (hyp.bound U)
  calc
    _ = ∑ R ∈ I, (f R).card := by
      apply sum_congr rfl
      intro R hR
      simp only [f,card_product,card R hR,sq]
    _ = (I.biUnion f).card := (card_biUnion dj).symm
    _ ≤ _ := card_le_card sub

end Collatz.PeriodEleven.Laps
