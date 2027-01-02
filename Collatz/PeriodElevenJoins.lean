import Collatz.PeriodElevenLaps
import Collatz.PeriodElevenNovel

/-!
# First joins and ordered pairs from several cuts on a repeated orbit

All paths use the shortcut. A fresh match against a reference transports
the entire tree at its penultimate vertex. Its first joins to the chosen
competitor are mutually exclusive. A separate count permits different
terminal ranks and different padded ages in one integer cutoff.
-/

namespace Collatz.PeriodEleven.Joins

open Collatz.Affine Collatz.Cycles Finset
open Collatz.PeriodEleven.Threshold Collatz.PeriodEleven.Reuse
open Collatz.PeriodEleven.Laps

variable {p v w j r t s : ℕ}

/-- Two first joins to the same competitor cannot charge one input twice. -/
theorem first_unique (hv : 0 < v) {t' s' : ℕ}
    (h : Fresh v w t s) (h' : Fresh v w t' s') : t = t' ∧ s = s' := by
  have e : t = t' := by
    rcases lt_trichotomy t t' with a | a | a
    · exact (h'.2 _ a _ h.1).elim
    · exact a
    · exact (h.2 _ a _ h'.1).elim
  subst t'
  exact ⟨rfl, Path.unique (iterate_T₁_pos hv t) h.1 h'.1⟩

/-- For a fixed fresh arrival, its entire penultimate tree gives exactly
the other fresh arrivals with positive duration, at their true ages. -/
theorem penultimate (hp : 0 < p) (h : Fresh p v (j+1) (r+1)) :
    Fresh p w (j+1) (s+1) ↔ Contact v w r s := by
  obtain ⟨⟨a,b⟩,c⟩ := (fresh_iff hp).mp h
  rw [fresh_iff hp]
  constructor
  · rintro ⟨⟨a',b'⟩,c'⟩
    rw [Function.iterate_succ_apply'] at a a'
    have e : T₁^[s] w = T₁^[r] v := by
      have u := a'.trans a.symm
      have l := a.trans (Function.iterate_succ_apply' T₁ j p)
      have f := a'.trans (Function.iterate_succ_apply' T₁ j p)
      have inj : ∀ x y : ℕ, T₁ x = T₁ y → x % 2 = y % 2 → x = y := by
        intro x y eq par
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy
        · rw [T₁_even (par.trans hy), T₁_even hy] at eq
          omega
        · rw [T₁_odd (par.trans hy), T₁_odd hy] at eq
          omega
      apply inj _ _ u
      have n : T₁^[r] v % 2 ≠ T₁^[j] p % 2 := fun q => c (inj _ _ l q)
      have m : T₁^[s] w % 2 ≠ T₁^[j] p % 2 := fun q => c' (inj _ _ f q)
      omega
    refine ⟨e, ?_⟩
    rw [oddCount_succ, e] at b'
    rw [oddCount_succ] at b
    omega
  · rintro ⟨e,f⟩
    refine ⟨⟨?_,?_⟩, e ▸ c⟩
    · rw [Function.iterate_succ_apply', e]
      exact (Function.iterate_succ_apply' T₁ r v).symm.trans a
    · rwa [oddCount_succ, e, f, ← oddCount_succ]

/-- Partition that tree by the exact first date on v, including date zero. -/
theorem partition (hp : 0 < p) (hv : 0 < v) (h : Fresh p v (j+1) (r+1)) :
    Fresh p w (j+1) (s+1) ↔
      ∃ i ≤ r, ∃ u, Fresh v w i u ∧ s = u + (r-i) := by
  rw [penultimate hp h]
  constructor
  · intro b
    classical
    have hx : ∃ i, ∃ u, Contact v w i u := ⟨r,s,b⟩
    have le := Nat.find_min' hx (show ∃ u, Contact v w r u from ⟨s,b⟩)
    obtain ⟨u,q⟩ := Nat.find_spec hx
    exact ⟨_,le,u,⟨q,fun i hi l e => Nat.find_min hx hi ⟨l,e⟩⟩,b.offset hv q le⟩
  · rintro ⟨i,hi,u,b,rfl⟩
    simpa [Nat.add_sub_of_le hi] using b.1.advance (r-i)

/-- Dropping n turns of rank at a path cut aligns its suffix to the same
endpoint, including cuts between successive complete turns. -/
theorem align {x z a i K L n : ℕ} (h : Path v r a z)
    (pre : Path v t (i+n*K) x) (ht : t ≤ r)
    (lap : Path z L K z) :
    Path x (r-t+n*L) (a-i) z := by
  have loop : Path z (n*L) (n*K) z := by
    clear pre
    induction n with
    | zero => simp [Reuse.Path]
    | succ m ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact ih.follow lap
  have g : Path x (r-t) (a-(i+n*K)) z := by
    obtain ⟨hh,ha⟩ := h
    rw [← Nat.add_sub_of_le ht, iterate_add', pre.1] at hh
    rw [← Nat.add_sub_of_le ht, oddCount_add, pre.1, pre.2] at ha
    exact ⟨hh, by omega⟩
  have le := oddCount_mono v ht
  rw [pre.2,h.2] at le
  convert g.follow loop using 1
  omega


/-- A fastest fresh arrival minimizes every prefix against the entire
inverse tree at that rank. No common duration is required of the rivals. -/
theorem prefix_fast (hp : 0 < p) (h : Fresh p v (j+1) (r+1))
    (fast : ∀ y u, y % 2 = 1 → Fresh p y (j+1) (u+1) → r ≤ u)
    (hw : w % 2 = 1) (ht : t ≤ r) (alt : Contact v w t s) :
    t ≤ s := by
  have d := alt.advance (r-t)
  rw [Nat.add_sub_of_le ht] at d
  have e := fast w _ hw ((penultimate hp h).mpr d)
  omega

/-- Price many groups at one cutoff. The rank, endpoint and padded age
can all vary with the group. Shared odd bases require different padding. -/
theorem simultaneous {ι : Type} (I : Finset ι) (S : ι → Finset ℕ)
    (a z R : ι → ℕ) (age : ι → ℕ → ℕ) {U : ℕ}
    (miss : ∀ i ∈ I, AvoidsOne (z i))
    (hits : ∀ i ∈ I, Contacts (S i) (age i) (z i) (a i))
    (fit : ∀ i ∈ I, ∀ y ∈ S i, age i y ≤ R i ∧ pad (R i) (age i y) y ≤ U)
    (sep : ∀ i ∈ I, ∀ k ∈ I, ∀ y ∈ S i, y ∈ S k →
      R i - age i y = R k - age k y → i = k) :
    (∑ i ∈ I, (S i).card ^ 2) ≤ (pairsThrough U).card := by
  classical
  let G := fun i => (S i).image fun y => pad (R i) (age i y) y
  have card (i) (hi : i ∈ I) : (G i).card = (S i).card := by
    apply card_image_iff.mpr
    intro v hv w hw he
    exact (odd_part_unique ((hits i hi).odd v hv) ((hits i hi).odd w hw) he).1
  have dj (i) (hi : i ∈ I) (k) (hk : k ∈ I) (ne : i ≠ k) : Disjoint (G i) (G k) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,he⟩ := mem_image.mp hx'
    obtain ⟨rfl,e⟩ := odd_part_unique ((hits k hk).odd w hw) ((hits i hi).odd v hv) he
    exact ne (sep _ hi _ hk _ hv hw e.symm)
  have mem (i) (hi : i ∈ I) (x) (hx : x ∈ G i) :
      x ∈ Icc 1 U ∧ AvoidsOne x ∧ Reuse.Path x (R i) (a i) (z i) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have b := fit i hi v hv
    have c := hits i hi
    have h := pad_reaches b.1 (c.reaches v hv) (c.rank v hv)
    have pos : 0 < v := by have := c.odd v hv; omega
    have ep : 0 < pad (R i) (age i v) v := by unfold pad; positivity
    exact ⟨mem_Icc.mpr ⟨ep,b.2⟩,avoids_of_reach (miss i hi) h.1,h⟩
  let f := fun i => G i ×ˢ G i
  have dd : (I : Set ι).PairwiseDisjoint f := by
    intro i hi k hk ne
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (dj i hi k hk ne)
      (mem_product.mp hx).1 (mem_product.mp hy).1
  have sub : I.biUnion f ⊆ pairsThrough U := by
    intro z' hz'
    obtain ⟨i,hi,hmem⟩ := mem_biUnion.mp hz'
    obtain ⟨hx,hy⟩ := mem_product.mp hmem
    obtain ⟨px,ex,ax⟩ := mem i hi _ hx
    obtain ⟨py,ey,ay⟩ := mem i hi _ hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨px,py⟩,ex,ey,R i,
      ax.1.trans ay.1.symm,ax.2.trans ay.2.symm⟩
  calc
    _ = ∑ i ∈ I, (f i).card := by
      apply sum_congr rfl
      intro i hi
      simp only [f,card_product,card i hi,sq]
    _ = (I.biUnion f).card := (card_biUnion dd).symm
    _ ≤ _ := card_le_card sub

/-- A return to z after a positive number of steps always uses the same
last edge. Here T y = z and T^[l] z = y describe the reference edge. -/
theorem return_parent {z y l n : ℕ} (edge : T₁ y = z) (back : T₁^[l] z = y)
    (loop : T₁^[n+1] z = z) : T₁^[n] z = y := by
  have c : T₁^[l+1] z = z := by rw [Function.iterate_succ_apply', back, edge]
  calc
    _ = T₁^[l+1+n] z := by rw [iterate_add', c]
    _ = T₁^[n+1+l] z := by rw [show l+1+n = n+1+l by omega]
    _ = _ := by rw [iterate_add', loop, back]

/-- Any input feeding a different incoming edge must pay strictly more
rank than its arrival via the cycle parent. This separates entire trees. -/
theorem rank_separation {z y l a b c x : ℕ} (hz : 0 < z)
    (edge : T₁ y = z) (back : T₁^[l] z = y)
    (fresh : Reuse.Path x (t+1) a z) (diff : T₁^[t] x ≠ y)
    (feed : Reuse.Path w r b x)
    (old : Reuse.Path w (s+1) c z) (parent : T₁^[s] w = y) : a+b < c := by
  have whole := feed.follow fresh
  have neq : T₁^[r+t] w ≠ y := by rw [iterate_add', feed.1]; exact diff
  by_contra! le
  have bound : s ≤ r+t := by
    by_contra! lt
    have mono := oddCount_mono w (show r+(t+1) ≤ s+1 by omega)
    rw [whole.2, old.2] at mono
    have e := Path.unique hz whole (show Reuse.Path w (s+1) (b+a) z from
      ⟨old.1, by rw [old.2]; omega⟩)
    omega
  rcases lt_or_eq_of_le bound with h | h
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ r+t by omega)
    have ret := whole.1
    rw [show r+(t+1) = s+1+(n+1) by omega, iterate_add', old.1] at ret
    apply neq
    rw [hn, iterate_add', old.1, return_parent edge back ret]
  · exact neq (h ▸ parent)

end Collatz.PeriodEleven.Joins
