import Collatz.Escape.Separation

/-!
# Testing separation with two comparisons per duration difference

At difference d the only possibly close powers of three are the neighbors
of 2^d. The certificate supplies a candidate lower exponent for each d.
The two inequalities themselves certify the required bracketing, so the
function producing these candidates requires no accuracy assumption.
-/

namespace Collatz.Escape

/-- Check the gaps immediately below and above each power of two. -/
def checkNeighbors (B n : ℕ) (lower : ℕ → ℕ) : Bool :=
  decide (2*n < 3*B) && (List.range n).all fun i =>
    let d := i+1
    let k := lower d
    decide ((3*B+2*n)*3^k < 3*B*2^d ∧ (3*B+2*n)*2^d < 3*B*3^(k+1))

private def gap (B n x y : ℕ) : Prop :=
  x = y ∨ (3*B+2*n)*x < 3*B*y ∨ (3*B+2*n)*y < 3*B*x

private theorem gap_swap {B n x y : ℕ} (h : gap B n x y) : gap B n y x := by
  rcases h with eq | lt | gt
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inr lt)
  · exact Or.inr (Or.inl gt)

private theorem gap_scale {B n x y : ℕ} (h : gap B n x y) {c : ℕ} (hc : 0 < c) :
    gap B n (x*c) (y*c) := by
  unfold gap
  simp only [← mul_assoc]
  rcases h with eq | lt | gt
  · exact Or.inl (congrArg (· * c) eq)
  · exact Or.inr (Or.inl (Nat.mul_lt_mul_of_pos_right lt hc))
  · exact Or.inr (Or.inr (Nat.mul_lt_mul_of_pos_right gt hc))

private theorem gap_double {B n x y : ℕ} (h : 2*n < 3*B)
    (hx : 0 < x) (he : 2*x ≤ y) : gap B n x y := by
  refine Or.inr (Or.inl ?_)
  calc
    _ < (3*B*2)*x := Nat.mul_lt_mul_of_pos_right (by omega) hx
    _ = 3*B*(2*x) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ he

private theorem neighbor_powers {B n : ℕ} {lower : ℕ → ℕ}
    (h : checkNeighbors B n lower = true) {d : ℕ} (hd : d ≤ n) (k : ℕ) :
    gap B n (2^d) (3^k) := by
  rw [checkNeighbors, Bool.and_eq_true, List.all_eq_true] at h
  cases d with
  | zero =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      apply gap_double (of_decide_eq_true h.1) (by decide)
      exact le_trans (by decide : 2*2^0 ≤ 3^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
  | succ i =>
    have h' := of_decide_eq_true (h.2 i (List.mem_range.mpr hd))
    rcases le_or_gt k (lower (i+1)) with le | gt
    · exact Or.inr (Or.inr (lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) h'.1))
    · exact Or.inr (Or.inl (lt_of_lt_of_le h'.2
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) gt))))

private theorem neighbor_product {B n : ℕ} {lower : ℕ → ℕ}
    (h : checkNeighbors B n lower = true) {d : ℕ} (hd : d ≤ n) (a b : ℕ) :
    gap B n (3^a * 2^d) (3^b) := by
  rcases le_or_gt a b with ab | ba
  · have g := gap_scale (neighbor_powers h hd (b-a)) (show 0 < 3^a by positivity)
    rwa [← pow_add, Nat.sub_add_cancel ab, mul_comm (2^d)] at g
  · apply gap_swap
    rw [checkNeighbors, Bool.and_eq_true] at h
    apply gap_double (of_decide_eq_true h.1) (by positivity)
    calc
      2*3^b ≤ 3*3^b := Nat.mul_le_mul_right _ (by decide)
      _ = 3^(b+1) := (pow_succ' _ _).symm
      _ ≤ 3^a := Nat.pow_le_pow_right (by decide) ba
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

/-- A successful list of neighbor tests certifies every admissible pair of slopes. -/
theorem separated_of_neighbors {B n : ℕ} {lower : ℕ → ℕ}
    (h : checkNeighbors B n lower = true) : separated B n := by
  intro m hm a _ b _
  have hg : gap B n (3^a * 2^m) (3^b * 2^n) := by
    rcases le_total n m with le | le
    · have g := gap_scale (neighbor_product h (show m-n ≤ n by omega) a b)
        (show 0 < 2^n by positivity)
      rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel le] at g
    · have g := gap_scale (neighbor_product h (show n-m ≤ n by omega) b a)
        (show 0 < 2^m by positivity)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel le] at g
      exact gap_swap g
  dsimp only
  rcases hg with eq | lt | gt
  · omega
  · refine ⟨fun _ => lt, fun h' => False.elim (lt.not_ge ?_)⟩
    exact Nat.mul_le_mul (Nat.le_add_right _ _) h'.le
  · refine ⟨fun h' => False.elim (gt.not_ge ?_), fun _ => gt⟩
    exact Nat.mul_le_mul (Nat.le_add_right _ _) h'.le

private theorem compare_mono {b B m n x y : ℕ} (hb : b ≤ B) (hm : m ≤ n)
    (h : (3*b+2*n)*x < 3*b*y) : (3*B+2*m)*x < 3*B*y := by
  have hxy : x ≤ y := by
    by_contra! hxy
    exact h.not_ge (Nat.mul_le_mul (Nat.le_add_right _ _) hxy.le)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  linarith only [h, Nat.mul_le_mul_left k hxy, Nat.mul_le_mul_right x hm]

/-- A successful calculation also covers smaller durations and higher cutoffs. -/
theorem checkNeighbors_mono {b B m n : ℕ} {lower : ℕ → ℕ}
    (h : checkNeighbors b n lower = true) (hb : b ≤ B) (hm : m ≤ n) :
    checkNeighbors B m lower = true := by
  rw [checkNeighbors, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨decide_eq_true (by have := of_decide_eq_true h.1; omega), ?_⟩
  intro i hi
  have hg := of_decide_eq_true (h.2 i (List.mem_range.mpr
    (lt_of_lt_of_le (List.mem_range.mp hi) hm)))
  exact decide_eq_true ⟨compare_mono hb hm hg.1, compare_mono hb hm hg.2⟩

/-- All products are checked as integers. The proposed exponent is only a witness. -/
private theorem calibration_71 : checkNeighbors 4106 71 (fun d => 63093*d/100000) = true := by
  decide +kernel

/-- The 71-step comparison needs only 142 neighboring-power inequalities. -/
theorem separated_71 : separated 4106 71 :=
  separated_of_neighbors calibration_71

/-- The pair 2^65 and 3^41 forces this cutoff for the separation test. -/
theorem separated_71_min {B : ℕ} (h : separated B 71) : 4106 ≤ B := by
  have h' := (h 136 (by decide) 0 (by decide) 41 (by decide)).2 (by decide +kernel)
  norm_num at h'
  omega

theorem separated_71_iff {B : ℕ} : separated B 71 ↔ 4106 ≤ B :=
  ⟨separated_71_min, fun hb =>
    separated_of_neighbors (checkNeighbors_mono calibration_71 hb le_rfl)⟩

/-- On this entire range first arrival by the least start decides the score comparison. -/
theorem competes_iff_firstOrigin_71 {x n : ℕ} (hx : 4106 ≤ x) (hn : n ≤ 71) :
    competes x n ↔ firstOrigin x n :=
  competes_iff_firstOrigin (by omega) hx
    (separated_of_neighbors (checkNeighbors_mono calibration_71 le_rfl hn))

end Collatz.Escape
