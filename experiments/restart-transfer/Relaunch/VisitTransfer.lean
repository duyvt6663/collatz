import Relaunch.VisitSites

/-!
A later site may carry an earlier launch as long as no earlier site
was as small. The interval test uses the original product, even if the
remaining trajectory subsequently cycles. All inequalities are integral.
-/
namespace Collatz.RestartStudy.VisitTransfer
open ShortReversal RankFloor MinimumRecord VisitCost VisitSites

variable {site : Nat → Prop} {B y r v s w j D : Nat}

/-- A history that was allowed to pass larger sites. -/
structure Past (site : Nat → Prop) (B y r v : Nat) : Prop where
  eligible : site v
  value : run r y = v
  fit : Fits y r 0 (room v)
  high : ∀ i, i < r → B < run i y
  later : ∀ i, i < r → site (run i y) → v < run i y

/-- A strict new minimum, before or at the first entrance below the floor. -/
structure Drop (site : Nat → Prop) (B v s w : Nat) : Prop where
  eligible : site w
  value : run s v = w
  fit : Fits v s (room v) (room w)
  less : w < v
  prior : ∀ i, i < s → B < run i v ∧ w < run i v

theorem first (ok : Site v) (hit : run r y = v)
    (none : ∀ i, i < r → ¬Site (run i y)) : Past Site 65536 y r v := by
  have a := initial_fits (first_suffix hit ok none)
  rw [hit] at a
  refine ⟨ok, hit, a, ?_, fun i hi hs => False.elim (none i hi hs)⟩
  intro i hi
  exact Nat.lt_of_not_ge (fun h => none i hi (Or.inl h))

theorem Past.extend (p : Past site B y r v) (d : Drop site B v s w) :
    Past site B y (r+s) w := by
  have aux : ∀ i, r ≤ i → i < r+s → B < run i y ∧ w < run i y := by
    intro i hi lt
    have h := d.prior (i-r) (by omega)
    rw [← p.value, ← run_add, Nat.add_sub_of_le hi] at h
    exact h
  refine ⟨d.eligible, by rw [run_add,p.value,d.value], ?_, ?_, ?_⟩
  · exact p.fit.trans (by rw [p.value]; exact d.fit)
  · intro i hi
    by_cases h : i < r
    · exact p.high i h
    exact (aux i (by omega) hi).1
  · intro i hi hs
    by_cases h : i < r
    · exact Nat.lt_trans d.less (p.later i h hs)
    exact (aux i (by omega) hi).2

/-- No assumption at all is needed on the states after this history. -/
theorem Past.distinct (p : Past site B y r v) (i k : Nat) (lt : i < k)
    (le : k ≤ r) : run i y ≠ run k y := by
  intro eq
  have e : run (i+(r-k)) y = v := by
    rw [run_add,eq,← run_add,Nat.add_sub_of_le le,p.value]
  have h := p.later (i+(r-k)) (by omega) (by rw [e]; exact p.eligible)
  rw [e] at h
  omega

theorem weak_at_low {v j : Nat} (prior : ∀ i, i < j → run j v < run i v) :
    Weak v j := by
  intro i l eq
  by_cases zero : l = 0
  · simp [zero,odd]
  have a := odd_lower l (run i v)
  rw [← run_add,eq] at a
  have b := prior i (by omega)
  have c := Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.le_of_lt b))
  exact Nat.le_of_mul_le_mul_right c (by omega)

theorem record_cut {n l : Nat} (jp : 0 < j)
    (prior : ∀ i, i < j → run j v < run i v)
    (cost : 2^j*j + 3^odd j v*room v ≤ 2^j*(run j v).sqrt)
    (cut : LastCut 6309 10000 (run j v) n l)
    (eq : run l (run j v) = w) (high : 65536 < w) (ok : site w) :
    Drop site 65536 v (j+l) w := by
  have h := above_cut (by decide) (by decide) site_gap cut.suffix
    (show 65536 ≤ run l (run j v) by omega)
  have le : w ≤ run j v := by
    by_cases z : l = 0
    · rw [z,run] at eq
      exact Nat.le_of_eq eq.symm
    have a := h 0 (by omega)
    rw [run,eq] at a
    omega
  have low := prior 0 jp
  rw [run] at low
  have f := fresh_fits (weak_at_low prior) cost cut.suffix
  rw [run_add,eq] at f
  refine ⟨ok, by rw [run_add,eq], f, by omega, ?_⟩
  intro i hi
  by_cases lt : i < j
  · have a := prior i lt
    omega
  have a := h (i-j) (by omega)
  rw [eq, ← run_add, Nat.add_sub_of_le (by omega : j ≤ i)] at a
  omega

theorem floor_drop (high : B < v) (low : w ≤ B) (ok : site w)
    (fit : Fits v s (room v) (room w))
    (hit : run s v = w) (before : ∀ i, i < s → B < run i v) :
    Drop site B v s w :=
  ⟨ok, hit, fit, by omega, fun i hi => ⟨before i hi, Nat.lt_of_le_of_lt low (before i hi)⟩⟩

/-- A selected narrow interval, including the endpoint check at scale one. -/
def Narrow (D y t : Nat) : Prop :=
  2*D*2^t ≤ 3^odd t y * y ∧ 3^odd t y * y < 3*D*2^t ∧
    (D = 1 → 6 ≤ run t y)

def Marked (site : Nat → Prop) (B D v j : Nat) : Prop :=
  ∃ y r, Past site B y r v ∧ Narrow D y (r+j)

def Outer (D v j : Nat) : Prop :=
  2*D*2^j ≤ 3^odd j v * v ∧ 3^odd j v * v < 4*D*2^j ∧
    (D = 1 → 6 ≤ run j v)

theorem move (d : Drop site B v s w) (h : Marked site B D v (s+j)) :
    Marked site B D w j := by
  obtain ⟨y,r,p,t⟩ := h
  exact ⟨y, r+s, p.extend d, by rw [Nat.add_assoc]; exact t⟩

/-- A bound on the original product that follows from the credited correction. -/
theorem Past.lower (p : Past site B y r v) : 2^r*(v-room v) ≤ 3^odd r y*y := by
  have h := p.fit
  unfold Fits at h
  rw [Nat.mul_zero,Nat.add_zero] at h
  have eq := identity r y
  rw [p.value] at eq
  rw [Nat.mul_sub]
  omega

theorem Past.correction (p : Past site B y r v) (large : 32768 < v) :
    3*(2^r*v) < 4*(3^odd r y*y) := by
  have h := small_room large
  have a := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide) : 0 < 2^r)
  rw [Nat.mul_left_comm] at a
  have b := p.lower
  rw [Nat.mul_sub] at b
  omega

theorem outer (large : 32768 < v) (h : Marked site B D v j) :
    Outer D v j := by
  obtain ⟨y,r,p,lo,hi,endpoint⟩ := h
  rw [odd_add,p.value,Nat.pow_add,Nat.pow_add] at lo hi
  have base := odd_lower r y
  rw [p.value] at base
  have l := Nat.mul_le_mul_left (3^odd j v) base
  have u := Nat.mul_lt_mul_of_pos_left (p.correction large) (Nat.pow_pos (by decide) : 0 < 3^odd j v)
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^r)
    calc
      _ = 2*D*(2^r*2^j) := by ac_rfl
      _ ≤ 3^odd r y * 3^odd j v * y := lo
      _ = 3^odd j v * (3^odd r y*y) := by ac_rfl
      _ ≤ 3^odd j v * (2^r*v) := l
      _ = _ := by ac_rfl
  · apply Nat.lt_of_mul_lt_mul_left (a := 3*2^r)
    calc
      _ = 3^odd j v * (3*(2^r*v)) := by ac_rfl
      _ < 3^odd j v * (4*(3^odd r y*y)) := u
      _ = 4*(3^odd r y * 3^odd j v * y) := by ac_rfl
      _ < 4*(3*D*(2^r*2^j)) := Nat.mul_lt_mul_of_pos_left hi (by decide)
      _ = _ := by ac_rfl
  · rw [run_add,p.value] at endpoint
    exact endpoint

/-- Upper window adjusted by the current site's own correction allowance. -/
def Adjusted (D v j : Nat) : Prop :=
  2*D*2^j ≤ 3^odd j v * v ∧ 3^odd j v * (v-room v) < 3*D*2^j ∧
    (D = 1 → 6 ≤ run j v)

theorem adjusted (large : 32768 < v) (h : Marked site B D v j) :
    Adjusted D v j := by
  obtain ⟨lo,_,endpt⟩ := outer large h
  obtain ⟨y,r,p,_,hi,_⟩ := h
  rw [odd_add,p.value,Nat.pow_add,Nat.pow_add] at hi
  refine ⟨lo, ?_, endpt⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2^r)
  calc
    _ = 3^odd j v * (2^r*(v-room v)) := by ac_rfl
    _ ≤ 3^odd j v * (3^odd r y*y) := Nat.mul_le_mul_left _ p.lower
    _ = 3^odd r y * 3^odd j v * y := by ac_rfl
    _ < 3*D*(2^r*2^j) := hi
    _ = _ := by ac_rfl

/-- The inner interval works for every history ending here for the first time. -/
def Inner (D v j : Nat) : Prop :=
  2*D*2^j ≤ 3^odd j v * (v-6499) ∧ 3^odd j v * v < 3*D*2^j ∧
    (D = 1 → 6 ≤ run j v)

theorem inner (ok : Site v) (hit : run r y = v)
    (none : ∀ i, i < r → ¬Site (run i y)) (h : Inner D v j) :
    Narrow D y (r+j) := by
  obtain ⟨lo,hi,last⟩ := h
  have a := entry_error hit ok none
  have b := identity r y
  rw [hit] at b
  have base : 2^r*(v-6499) ≤ 3^odd r y*y := by rw [Nat.mul_sub]; omega
  have up := odd_lower r y
  rw [hit] at up
  unfold Narrow
  rw [odd_add,hit,Nat.pow_add,Nat.pow_add,run_add,hit]
  refine ⟨?_, ?_, last⟩
  · calc
      _ = 2^r*(2*D*2^j) := by ac_rfl
      _ ≤ 2^r*(3^odd j v*(v-6499)) := Nat.mul_le_mul_left _ lo
      _ = 3^odd j v*(2^r*(v-6499)) := Nat.mul_left_comm _ _ _
      _ ≤ 3^odd j v*(3^odd r y*y) := Nat.mul_le_mul_left _ base
      _ = _ := by ac_rfl
  · calc
      _ = 3^odd j v*(3^odd r y*y) := by ac_rfl
      _ ≤ 3^odd j v*(2^r*v) := Nat.mul_le_mul_left _ up
      _ = 2^r*(3^odd j v*v) := by ac_rfl
      _ < 2^r*(3*D*2^j) := Nat.mul_lt_mul_of_pos_left hi (Nat.pow_pos (by decide))
      _ = _ := by ac_rfl

/-- Arbitrary decreasing integer weights, including unnormalized binomial weights. -/
noncomputable def pay (test : Nat → Prop) (q : Nat → Nat) (j : Nat) : Nat := by
  classical
  exact if test j then q j else 0

theorem pointwise (d : Drop site B v s w) (q : Nat → Nat)
    (decr : ∀ a b, a ≤ b → q b ≤ q a) (j : Nat) :
    pay (Marked site B D v) q (s+j) ≤ pay (Marked site B D w) q j := by
  classical
  unfold pay
  by_cases h : Marked site B D v (s+j)
  · rw [if_pos h, if_pos (move d h)]
    exact decr _ _ (by omega)
  rw [if_neg h]
  exact Nat.zero_le _

/-- Sum over the first n indices beginning at a. -/
def total (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f a + total f (a+1) n

theorem split (f : Nat → Nat) (a s n : Nat) :
    total f a (s+n) = total f a s + total f (a+s) n := by
  induction s generalizing a with
  | zero => simp [total]
  | succ s ih =>
    rw [Nat.succ_add,total,total,ih,show a+1+s = a+(s+1) by omega]
    omega

theorem increasing (f : Nat → Nat) (a n t : Nat) (h : n ≤ t) :
    total f a n ≤ total f a t := by
  have z := split f a n (t-n)
  rw [Nat.add_sub_of_le h] at z
  omega

theorem compare {f g : Nat → Nat} {a b : Nat} (n : Nat)
    (h : ∀ i, f (a+i) ≤ g (b+i)) : total f a n ≤ total g b n := by
  induction n generalizing a b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (h 0) (ih (a := a+1) (b := b+1) (fun i => by
      rw [show a+1+i = a+(i+1) by omega, show b+1+i = b+(i+1) by omega]
      exact h (i+1)))

theorem early (test : Nat → Prop) (q : Nat → Nat)
    (decr : ∀ a b, a ≤ b → q b ≤ q a) (a n : Nat) :
    total (pay test q) a n ≤ n*q 0 := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    have h : pay test q a ≤ q 0 := by
      unfold pay
      split
      · exact decr _ _ (Nat.zero_le _)
      · exact Nat.zero_le _
    rw [total,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add h (ih (a+1))

noncomputable def count (site : Nat → Prop) (B D v : Nat) (q : Nat → Nat)
    (n : Nat) := total (pay (Marked site B D v) q) 0 n

/-- The price of the discarded prefix is independent of the deadline. -/
theorem transfer (d : Drop site B v s w) (q : Nat → Nat)
    (decr : ∀ a b, a ≤ b → q b ≤ q a) (n : Nat) :
    count site B D v q n ≤ s*q 0 + count site B D w q n := by
  unfold count
  let f := pay (Marked site B D v) q
  have le := increasing f 0 n (s+n) (by omega)
  rw [split, Nat.zero_add] at le
  refine Nat.le_trans le (Nat.add_le_add (early _ _ decr 0 s) ?_)
  apply compare
  intro i
  rw [Nat.zero_add]
  exact pointwise d q decr i

theorem same_window (large : 32768 < v) (q : Nat → Nat) (n : Nat) :
    count site B D v q n ≤ total (pay (Outer D v) q) 0 n := by
  classical
  apply compare
  intro i
  unfold pay
  by_cases h : Marked site B D v (0+i)
  · rw [if_pos h, if_pos (outer large h)]
    exact Nat.le_refl _
  rw [if_neg h]
  exact Nat.zero_le _

theorem adjusted_count (large : 32768 < v) (q : Nat → Nat) (n : Nat) :
    count site B D v q n ≤ total (pay (Adjusted D v) q) 0 n := by
  classical
  apply compare
  intro i
  unfold pay
  by_cases h : Marked site B D v (0+i)
  · rw [if_pos h, if_pos (adjusted large h)]
    exact Nat.le_refl _
  rw [if_neg h]
  exact Nat.zero_le _

end Collatz.RestartStudy.VisitTransfer
