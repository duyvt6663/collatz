import Collatz.Statements

/-!
# Counting early even inputs on shortcut paths

If the starts are below `2^b` and their final images are distinct, each block of
length `2^j * b` determines the start by the set of its even positions.
Summing over these subsets bounds both the number of paths with few even inputs
(`block_count`) and their total weight (`block_mass`). See
`experiments/escape/Escape-mass.md`, §2, for the applications and conventions.
-/

namespace Collatz.Escape
open Finset

/-- Positions of even inputs among the first `k` shortcut steps. -/
def marks (x k : ℕ) := (range k).filter fun i => T₁^[i] x % 2 = 0

private theorem decode (x y k : ℕ)
    (h : ∀ i < k, T₁^[i] x % 2 = 0 ↔ T₁^[i] y % 2 = 0) :
    x ≡ y [MOD 2^k] := by
  induction k generalizing x y with
  | zero => simp only [Nat.ModEq, pow_zero, Nat.mod_one]
  | succ k ih =>
    have nh : T₁ x ≡ T₁ y [MOD 2^k] := by
      apply ih
      intro i hi
      simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)
    have nh' := nh.mul_left' 2
    rw [← pow_succ'] at nh'
    have eq : x%2 = 0 ↔ y%2 = 0 := h 0 (by omega)
    by_cases e : x%2 = 0
    · have f := eq.mp e
      rw [T₁, T₁, if_pos e, if_pos f, show 2*(x/2)=x by omega,
        show 2*(y/2)=y by omega] at nh'
      exact nh'
    · have f := mt eq.mpr e
      rw [T₁, T₁, if_neg e, if_neg f, show 2*((3*x+1)/2)=3*x+1 by omega,
        show 2*((3*y+1)/2)=3*y+1 by omega] at nh'
      have cp := (show Nat.Coprime 2 3 by decide).pow_left (k+1)
      exact Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel
        (Nat.ModEq.refl 1) nh')

/-- The parity word uniquely specifies a start in the first residue interval. -/
theorem marks_inj (k x y : ℕ) (hx : x < 2^k) (hy : y < 2^k)
    (e : marks x k = marks y k) : x = y := by
  apply Nat.ModEq.eq_of_lt_of_lt (decode x y k ?_) hx hy
  intro i hi
  have he : i ∈ marks x k ↔ i ∈ marks y k := by rw [e]
  simpa [marks,hi] using he

private def codes (m w : ℕ) := ((range m).powerset).filter fun s => s.card ≤ w

private theorem code_bound (m w : ℕ) : (codes m w).card ≤ (m+1)^w := by
  induction w with
  | zero =>
    have sub : codes m 0 ⊆ {∅} := by
      intro s hs
      exact mem_singleton.mpr (card_eq_zero.mp (by
        have := (mem_filter.mp hs).2
        omega))
    simpa using card_le_card sub
  | succ w ih =>
    let A := codes m w
    let G := ((range m) ×ˢ A).image fun z => insert z.1 z.2
    have sub : codes m (w+1) ⊆ A ∪ G := by
      intro t ht
      obtain ⟨hs,hc⟩ := mem_filter.mp ht
      have s := mem_powerset.mp hs
      by_cases he : t = ∅
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,by simp [he]⟩)
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
      have sub' : t.erase i ∈ A := by
        refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i t).trans s),?_⟩
        have := card_erase_add_one hi
        omega
      exact mem_union_right _ (mem_image.mpr ⟨(i,t.erase i),
        mem_product.mpr ⟨s hi,sub'⟩,insert_erase hi⟩)
    have hg : G.card ≤ m * A.card := by
      unfold G
      exact card_image_le.trans (by rw [card_product,card_range])
    calc
      _ ≤ A.card + G.card := (card_le_card sub).trans (card_union_le _ _)
      _ ≤ A.card + m*A.card := Nat.add_le_add_left hg _
      _ = (m+1)*A.card := by ring
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

private theorem grows (x b t : ℕ) (hx : x < 2^b) : T₁^[t] x < 2^(b+t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ, pow_succ, T₁]
    split <;> omega

/-- Length of block `j`, starting with the block of length `b`. -/
def len (b j : ℕ) := 2^j*b

/-- First date of block `j`. -/
def start (b j : ℕ) := len b j - b

/-- Even positions relative to the start of block `j`. -/
def profile (x b j : ℕ) := marks (T₁^[start b j] x) (len b j)

private theorem join (b j : ℕ) : start b (j+1) = start b j + len b j := by
  have ge : b ≤ 2^j*b := Nat.le_mul_of_pos_left _ (by positivity)
  simp only [start,len,pow_succ',Nat.mul_assoc]
  omega

/-- The first `J` blocks partition the dates before the start of block `J`. -/
theorem total_marks (x b J : ℕ) :
    ∑ j ∈ range J, (profile x b j).card = (marks x (start b J)).card := by
  induction J with
  | zero => simp [start,len,marks]
  | succ J ih =>
    rw [sum_range_succ, ih, join]
    simp only [profile,marks,card_filter,sum_range_add]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm (start b J) i, Function.iterate_add_apply]

/-- Equal profiles give equal block entries, hence equal final images. -/
private theorem profile_inj (s : Finset ℕ) (b J n : ℕ)
    (finish : start b J ≤ n)
    (small : ∀ x ∈ s, x < 2^b)
    (distinct : Set.InjOn (T₁^[n]) ↑s) (j : ℕ) (hj : j ∈ range J) :
    Set.InjOn (fun x => profile x b j) ↑s := by
  have l : len b j ≤ len b J := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide) (mem_range.mp hj).le)
  have h : b ≤ len b j := Nat.le_mul_of_pos_left _ (by positivity)
  have t : start b j ≤ n := le_trans (Nat.sub_le_sub_right l b) finish
  intro x sx y sy eq
  have sm (u : ℕ) (hu : u ∈ s) : T₁^[start b j] u < 2^len b j := by
    have a := grows u b (start b j) (small _ hu)
    rwa [show b + start b j = len b j by unfold start; omega] at a
  have e := marks_inj _ _ _ (sm x sx) (sm y sy) eq
  apply distinct sx sy
  rw [← Nat.sub_add_cancel t, Function.iterate_add_apply, Function.iterate_add_apply, e]

/-- Each final image has a short description by the index of one block
and a subset of its even dates. No independence of successive blocks is used. -/
theorem block_count (s : Finset ℕ) (b J w n : ℕ)
    (finish : start b J ≤ n)
    (small : ∀ x ∈ s, x < 2^b)
    (few : ∀ x ∈ s, (marks x (start b J)).card < J*(w+1))
    (distinct : Set.InjOn (T₁^[n]) ↑s) :
    s.card ≤ J * (len b J+1)^w := by
  let cut (j : ℕ) := s.filter fun x => (profile x b j).card ≤ w
  have sub : s ⊆ (range J).biUnion cut := by
    intro x hx
    have h : ∑ j ∈ range J, (profile x b j).card < ∑ _j ∈ range J, (w+1) := by
      rw [total_marks,sum_const,card_range,smul_eq_mul]
      exact few x hx
    obtain ⟨j,hj,he⟩ := exists_lt_of_sum_lt h
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,by omega⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  rw [← card_range J, ← smul_eq_mul, ← sum_const,card_range]
  apply sum_le_sum
  intro j hj
  have l : len b j ≤ len b J := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide) (mem_range.mp hj).le)
  refine le_trans ?_ (code_bound (len b J) w)
  apply card_le_card_of_injOn (fun x => profile x b j)
  · intro x hx
    exact mem_filter.mpr ⟨mem_powerset.mpr
      ((filter_subset _ _).trans (range_mono l)), (mem_filter.mp hx).2⟩
  · exact (profile_inj s b J n finish small distinct j hj).mono
      (fun _ hx => (mem_filter.mp hx).1)

-- A rational supporting line for the discrete exponential.
private theorem tangent (u v : ℕ) :
    (1 + (v:ℚ) - (u:ℚ)) * (1/3:ℚ)^v ≤ (1/3:ℚ)^u := by
  by_cases h : v < u
  · have le : (v:ℚ)+1 ≤ u := by exact_mod_cast h
    have t : 1 + (v:ℚ) - u ≤ 0 := by linarith
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg t (by positivity)) (by positivity)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ v)
    clear h
    have l : 1+(k:ℚ) ≤ (3:ℚ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ,Nat.cast_succ]
        linarith [show (0:ℚ) ≤ k by positivity]
    rw [Nat.cast_add, show 1+((u:ℚ)+k)-u=1+k by ring, pow_add,
      mul_left_comm, one_div, inv_pow, inv_pow, ← div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr l)

-- Equal-weight AM–GM for powers of 1/3 with natural exponents.
private theorem avg (e : ℕ → ℕ) (J : ℕ) :
    (J:ℚ) * (1/3:ℚ)^(∑ i ∈ range J, e i) ≤
      ∑ i ∈ range J, ((1/3:ℚ)^J)^(e i) := by
  let v := ∑ i ∈ range J, e i
  have h := sum_le_sum (s := range J) (fun i _ => tangent (J * e i) v)
  simp only [← sum_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_mul, ← mul_sum, ← Nat.cast_sum, pow_mul] at h
  have eq : ∑ i ∈ range J, e i = v := rfl
  rw [eq] at h
  convert h using 1 <;> first | rfl | (unfold v; ring)

/-- The normalized total of the distinct final images is bounded
by complete parity moments on the individual blocks. -/
theorem block_mass (s : Finset ℕ) (b J n : ℕ)
    (finish : start b J ≤ n)
    (small : ∀ x ∈ s, x < 2^b)
    (distinct : Set.InjOn (T₁^[n]) ↑s) :
    (J:ℚ) * ∑ x ∈ s, (1/3:ℚ)^(marks x (start b J)).card ≤
      ∑ j ∈ range J, (1+(1/3:ℚ)^J)^(len b j) := by
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ s, ∑ j ∈ range J,
    ((1/3:ℚ)^J)^(profile x b j).card) ?_ ?_
  · apply sum_le_sum
    intro x _
    rw [← total_marks]
    exact avg (fun i => (profile x b i).card) J
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  let g := fun x => profile x b j
  have inject : Set.InjOn g ↑s := profile_inj s b J n finish small distinct j hj
  have sub : s.image g ⊆ (range (len b j)).powerset := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (filter_subset _ _)
  let r := (1/3:ℚ)^J
  calc
    _ = ∑ v ∈ s.image g, r^v.card := (sum_image inject).symm
    _ ≤ ∑ v ∈ (range (len b j)).powerset, r^v.card :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold r; positivity)
    _ = _ := by
      simpa only [prod_const,card_range,r] using
        (prod_one_add (f := fun _ : ℕ => r) (range (len b j))).symm

end Collatz.Escape

#print axioms Collatz.Escape.marks_inj
#print axioms Collatz.Escape.total_marks
#print axioms Collatz.Escape.block_count
#print axioms Collatz.Escape.block_mass
