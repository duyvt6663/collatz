import Collatz.WindowSieve

/-!
Count the shortfall below a chosen price for each cell. At a transition
we subtract the increase in a bounded height potential. At the first and
last transition we add complementary charges for the same local event.
The nonnegative prices let the recursion stop at a zero remaining budget.
-/
namespace Collatz.Cycles.Window
open Finset

structure Scheme where
  S : ℕ
  tip : ℕ
  top : ℕ
  cut : ℕ
  grid : Row
  sieve : Bool
  whole : Bool

def sigma (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sigma f n + f n

lemma sigma_eq (f : ℕ → ℕ) (n : ℕ) : sigma f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma, ih, sum_range_succ]

namespace Scheme
variable (C : Scheme)

/-- The original and filtered counts use 41 transitions. A whole window
also charges the source, and row B uses three more transitions. -/
def last := if C.whole then (match C.grid with | .a => 40 | .b => 43) else 40
abbrev len := C.last + 1
def slots := if C.whole then C.len + 1 else C.len

lemma len_le : C.len ≤ 44 := by
  unfold len last
  split <;> try decide
  split <;> decide

def base (H : ℕ) := C.S * (2^H - 1) / (2 * 2^H)

/-- Reduce the first two increments when the source price is also paid. -/
def stepFee (i : ℕ) :=
  let b := C.base (i+1)
  if C.whole && i < 2 then min b (C.S * (if i = 0 then 14 else 20) / 100) else b

def phi (h : ℕ) := min C.top (sigma C.stepFee h)

/-- A wrap of the phase gives a step of two in the integer part.
In a whole window the tilted event is an exponent of at least three. -/
def bonus (h H r r' : ℕ) :=
  if (if C.whole then H+3 ≤ h+(if r' < r then 2 else 1) else 0 < h ∧ H = 0)
  then C.tip else 0

lemma bonus_le (h H r r' : ℕ) : C.bonus h H r r' ≤ C.tip := by
  unfold bonus
  split_ifs <;> omega

def extra (j h H r r' src : ℕ) :=
  (if j = 0 then C.bonus h H r r' + (if C.whole then src else 0) else 0) +
  (if j = C.last then C.tip - C.bonus h H r r' else 0)

def fee (z w j h H : ℕ) :=
  price C.grid C.S (pos C.grid z (j+1) + (w-z)) H + C.phi h - C.phi H +
    C.extra j h H (pos C.grid z j) (pos C.grid z (j+1)) (price C.grid C.S w h)

def branches (z j h : ℕ) := h + turns C.grid z (j+1) - turns C.grid z j

/-- The whole count also checks immediate odd predecessors with
exponent one, obtained by dividing the source by 4, 16 or 64. -/
def allowed (m : Bool) (h n H : ℕ) : Bool :=
  (!(C.sieve && (m || h ≤ 1)) || n ≤ H + 2) &&
    !(C.sieve && C.whole && ((h = 3 && n = H+5) || (h = 5 && n = H+7)))

def mark (m : Bool) (h n H : ℕ) : Bool :=
  C.sieve && (((m || h = 0) && n = H + 1) ||
    (C.whole && H = 1 && ((h = 2 && n = H+3) || (h = 4 && n = H+5))))

def inputs (B : ℕ) := C.sieve = true → 4 < B ∧ VerifiedBelow B

/-- Remaining transitions, current height, half-value mark and remaining budget. Each terminal
branch uses the spacing bound, including the residue-3 restriction. -/
def walk (B z w : ℕ) : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, h, _, b => b * cap C.grid B z w (turns C.grid z C.len) h
  | k+1, h, m, b =>
    if b = 0 then 0 else
    let j := C.last-k
    let n := C.branches z j h
    sigma (fun H => if C.allowed m h n H then
      walk B z w k H (C.mark m h n H) (b - C.fee z w j h H) else 0) n

def deficit (B z w t : ℕ) :=
  sigma (fun h => C.walk B z w C.len h false (t+C.tip)) C.cut

def valid : Prop := C.phi C.cut = C.top ∧ C.top ≤ C.len * (C.S / 4)

variable {B z w : ℕ} (A : Path C.grid B)

noncomputable def raw (i : ℕ) := ⌊(C.S : ℝ) * loss C.grid (A.r i) (A.h i)⌋₊

lemma raw_ge {i r : ℕ} (hr : A.r i ≤ r) (hw : r ≤ C.grid.den) :
    price C.grid C.S r (A.h i) ≤ C.raw A i :=
  Nat.le_floor (price_le C.grid _ _ _ _ hr hw)

lemma base_price (r H : ℕ) : C.base H ≤ price C.grid C.S r H := by
  unfold price base
  apply (Nat.le_div_iff_mul_le (by unfold M; positivity)).mpr
  have h : M ≤ 2 * lo C.grid r := by
    have : M/2 ≤ lo C.grid r := le_max_left _ _
    exact (by decide : M ≤ 2 * (M/2)).trans (Nat.mul_le_mul_left _ this)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (2^H) h)).trans ?_
  have he := Nat.mul_le_mul_right (lo C.grid r) (Nat.div_mul_le_self (C.S*(2^H-1)) (2*2^H))
  calc
    _ = (C.S*(2^H-1)/(2*2^H)) * (2*2^H) * lo C.grid r := by ring
    _ ≤ _ := he.trans_eq (by ring)

lemma base_le (i : ℕ) (hi : i < C.grid.den) : C.base (A.h i) ≤ C.raw A i :=
  (C.base_price _ _).trans (C.raw_ge A (rlt A i hi).le le_rfl)

lemma phi_mono : Monotone C.phi := by
  apply monotone_nat_of_le_succ
  intro h
  unfold phi
  rw [sigma]
  omega

lemma increase (h H : ℕ) (he : H ≤ h + 1) : C.phi H ≤ C.base H + C.phi h := by
  rcases Nat.eq_or_lt_of_le he with rfl|hl
  · have hstep : C.stepFee h ≤ C.base (h+1) := by
      simp only [stepFee]
      split
      · exact min_le_left _ _
      exact le_rfl
    unfold phi
    rw [sigma]
    omega
  have := C.phi_mono (show H ≤ h by omega)
  omega

lemma base_pos {H : ℕ} (hh : 0 < H) : C.S / 4 ≤ C.base H := by
  have h : 2 ≤ 2^H := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  unfold base
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ ≤ C.S/4 * (4*(2^H-1)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

noncomputable def paid (i n : ℕ) : ℕ := ∑ j ∈ range n,
  (C.raw A (i+j+1) + C.phi (A.h (i+j)) - C.phi (A.h (i+j+1)) +
    C.extra j (A.h (i+j)) (A.h (i+j+1)) (A.r (i+j)) (A.r (i+j+1)) (C.raw A (i+j)))

lemma rise (a : ℕ) (ha : a+1 < C.grid.den) : A.h (a+1) ≤ A.h a + 1 := by
  obtain ⟨t,ht,_,e⟩ := A.step a ha
  have h := rlt A a (by omega)
  rcases C with ⟨_,_,_,_,G,_,_⟩
  cases G <;> simp only [Row.den,Row.num,Window.Q,Window.P] at e h <;> omega

lemma telescopes (i n : ℕ) (hi : i+n < C.grid.den) :
    C.paid A i n + C.phi (A.h (i+n)) =
    (∑ j ∈ range n, C.raw A (i+j+1)) + C.phi (A.h i) +
    (∑ j ∈ range n, C.extra j (A.h (i+j)) (A.h (i+j+1)) (A.r (i+j)) (A.r (i+j+1)) (C.raw A (i+j))) := by
  unfold paid
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    rw [← add_assoc] at hi ⊢
    have h := C.increase _ _ (C.rise A _ hi)
    have h' := C.base_le A _ hi
    rw [sum_range_succ, sum_range_succ (f := fun j => C.raw A (i+j+1)),
      sum_range_succ (f := fun j => C.extra j (A.h (i+j)) (A.h (i+j+1)) (A.r (i+j)) (A.r (i+j+1)) (C.raw A (i+j)))]
    omega

lemma saturated (v : C.valid) (i : ℕ) (hi : i+C.len < C.grid.den) (hh : C.cut ≤ A.h i) :
    C.top ≤ C.paid A i C.len := by
  have aux (k : ℕ) (hk : k ≤ C.len) :
      C.phi (A.h (i+k)) ≤ (∑ j ∈ range k, C.raw A (i+j+1)) ∨
      k * (C.S/4) ≤ ∑ j ∈ range k, C.raw A (i+j+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      have he : i+k+1 < C.grid.den := by omega
      have a := C.increase _ _ (C.rise A _ he)
      have b := C.base_le A _ he
      rw [← add_assoc, sum_range_succ, Nat.succ_mul]
      by_cases h : A.h (i+k+1) = 0
      · left; simp [h,phi,sigma]
      have := C.base_pos (Nat.pos_of_ne_zero h)
      omega
  have h := C.phi_mono hh
  rw [v.1] at h
  have ht : C.phi (A.h (i+C.len)) ≤ C.top := min_le_left _ _
  have htop := v.2
  have := C.telescopes A i C.len hi
  rcases aux C.len le_rfl with h|h <;> omega

lemma walk_bound (hv : C.inputs B) (hb : 0 < B) (g : good C.grid C.len z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A C.len z w i)
    (k j : ℕ) (hj : j+k = C.len) (h b m : ℕ) (flag : Bool)
    (hh : ∀ i ∈ s, A.h (i+j) = h)
    (hm : ∀ i ∈ s, flag = true → ReachesOne (A.x (i+j)/2))
    (eq : ∀ i ∈ s, ∀ l ∈ s, ∀ t ≤ j, A.h (i+t) = A.h (l+t))
    (hp : ∀ i ∈ s, m ≤ b + C.paid A i j) :
    (∑ i ∈ s, (m - C.paid A i C.len)) ≤ C.walk B z w k h flag b := by
  induction k generalizing s j h b flag with
  | zero =>
    have : j = C.len := by omega
    subst j
    rw [walk]
    refine (sum_le_sum (g := fun _ => b) fun i hi => Nat.sub_le_iff_le_add.mpr (hp i hi)).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (capacity A hb g s hs eq h hh)
  | succ k ih =>
    rw [walk]
    split
    · rename_i hb'
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      have he : C.paid A i j ≤ C.paid A i C.len :=
        sum_le_sum_of_subset (range_mono (by omega))
      have := hp i hi
      omega
    simp only [show C.last-k = j by unfold len at hj; omega, sigma_eq]
    let next := fun i => A.h (i+j+1)
    have hn (i) (hi : i ∈ s) : next i ∈ range (C.branches z j h) := by
      obtain ⟨a,ha,_,e⟩ := jump A g (hs i hi) j (by omega)
      rw [hh i hi] at e
      apply mem_range.mpr
      unfold next branches
      omega
    rw [← sum_fiberwise_of_maps_to hn]
    apply sum_le_sum
    intro H _
    let u := s.filter fun i => next i = H
    have step (i) (hi : i ∈ u) :
        ∃ a, 2^a * A.x (i+j+1) = 3*A.x (i+j)+1 ∧ H+a = C.branches z j h := by
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      obtain ⟨a,_,hx,he⟩ := jump A g (hs i hi) j (by omega)
      unfold next at ei
      rw [ei,hh i hi] at he
      exact ⟨a,hx,by unfold branches; omega⟩
    split
    · apply ih _ (fun i hi => hs i (mem_filter.mp hi).1) (j+1) (by omega)
      · intro i hi
        rw [← add_assoc]
        exact (mem_filter.mp hi).2
      · intro i hi hflag
        obtain ⟨hi',_⟩ := mem_filter.mp hi
        obtain ⟨a,hx,he⟩ := step i hi
        simp only [mark,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hflag
        obtain ⟨hb',hv'⟩ := hv hflag.1
        have hj' := (hs i hi').1
        rw [← add_assoc]
        rcases hflag.2 with ⟨test,eq⟩|⟨_,test⟩
        · have ha : a = 1 := by omega
          rw [ha,pow_one] at hx
          apply transport hx (A.odd _ (by omega))
          rcases test with hf|hz
          · exact hm i hi' hf
          exact mark_zero A hb' hv' (by omega) ((hh i hi').trans hz)
        · apply smaller_mark A hb' hv' (by omega) hx
          rw [hh i hi']
          omega
      · intro i hi l hl t ht
        obtain ⟨hi,ei⟩ := mem_filter.mp hi
        obtain ⟨hl,el⟩ := mem_filter.mp hl
        rcases Nat.eq_or_lt_of_le ht with rfl|h'
        · rw [← add_assoc, ← add_assoc]; exact ei.trans el.symm
        exact eq i hi l hl _ (by omega)
      · intro i hi
        obtain ⟨hi,ei⟩ := mem_filter.mp hi
        unfold next at ei
        have hu := (hs i hi).2.2
        have hf := follow A g (hs i hi) (j+1) (by omega)
        rw [← add_assoc] at hf
        have he := C.raw_ge A (i := i+j+1) (r := pos C.grid z (j+1)+(w-z)) (by omega)
          (g.2.2 _ (by omega))
        have h' := hp i hi
        rw [ei] at he
        unfold paid at h' ⊢
        rw [sum_range_succ, ei, hh i hi]
        have hf₀ := follow A g (hs i hi) j (by omega)
        -- Within a cell the same offset is added to both phases.
        have hb : C.bonus h H (A.r (i+j)) (A.r (i+j+1)) =
            C.bonus h H (pos C.grid z j) (pos C.grid z (j+1)) := by
          simp [bonus, hf, hf₀]
        have src : j = 0 → price C.grid C.S w h ≤ C.raw A (i+j) := by
          intro ej
          rw [← hh i hi, ej, add_zero]
          exact C.raw_ge A hu.le g.2.1
        have extle :
            C.extra j h H (pos C.grid z j) (pos C.grid z (j+1)) (price C.grid C.S w h) ≤
            C.extra j h H (A.r (i+j)) (A.r (i+j+1)) (C.raw A (i+j)) := by
          unfold extra
          rw [hb]
          split_ifs <;> omega
        unfold fee
        omega

    · rename_i bad
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      obtain ⟨hi',_⟩ := mem_filter.mp hi
      obtain ⟨a,hx,he⟩ := step i hi
      have hj' := (hs i hi').1
      exfalso
      apply bad
      rw [allowed, Bool.and_eq_true]
      constructor
      · by_contra hbase
        simp at hbase
        obtain ⟨⟨on,test⟩,hlt⟩ := hbase
        have ha := restrict_jump A (hv on).1 (hv on).2 (by omega) hx (by
          by_cases hf : flag = true
          · exact Or.inr (hm i hi' hf)
          exact Or.inl ((hh i hi').le.trans (test (by simpa using hf))))
        omega
      · rw [Bool.not_eq_true']
        by_contra nope
        rw [Bool.not_eq_false] at nope
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at nope
        exact smaller_exclude A (hv nope.1.1).1 (hv nope.1.1).2 (by omega) hx
          (by rw [hh i hi']; omega)

lemma cell_bound (hv : C.inputs B) (v : C.valid) (hb : 0 < B) (g : good C.grid C.len z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A C.len z w i) (t : ℕ) (ht : t+C.tip ≤ C.top) :
    (∑ i ∈ s, (t+C.tip - C.paid A i C.len)) ≤ C.deficit B z w t := by
  let u := s.filter fun i => A.h i < C.cut
  have he : (∑ i ∈ s, (t+C.tip - C.paid A i C.len)) =
      ∑ i ∈ u, (t+C.tip - C.paid A i C.len) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hu
    exact Nat.sub_eq_zero_of_le (ht.trans (C.saturated A v i (hs i hi).1
      (le_of_not_gt fun h => hu (mem_filter.mpr ⟨hi,h⟩))))
  rw [he,deficit,sigma_eq,← sum_fiberwise_of_maps_to
    (show ∀ i ∈ u, A.h i ∈ range C.cut from fun _ hi => mem_range.mpr (mem_filter.mp hi).2)]
  apply sum_le_sum
  intro h _
  apply C.walk_bound A hv hb g _
    (fun i hi => hs i (mem_filter.mp (mem_filter.mp hi).1).1) C.len 0 (Nat.zero_add _) (flag := false)
  · exact fun _ hi => (mem_filter.mp hi).2
  · simp
  · intro i hi l hl a ha
    have : a = 0 := by omega
    subst a
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
  · intros; omega

end Scheme
end Collatz.Cycles.Window
