import Collatz.PackedCover

/-!
# Packed runs above a range that is already verified

`covered_of_runs` follows every member of every open node below a node. When the range below `B0` is
verified already, the members below `B0` need no run: a start above 1 that reaches one joins the orbit
of 1 (`hasSmallerJoin_of_reachesOne`). `runOKFrom` and `covered_of_runs_from` are `runOK` and
`covered_of_runs` with the runs of a class starting at its member number `(B0 - r) / two_d`, where `r`
and `two_d` are the first member and the step of the class. Every earlier member of the class is below
`B0`. So a range can be extended in slabs, and each slab costs the runs of its own members only.

The command `packed_chunks` at the end declares the numbered theorems of a generated file.
-/

namespace Collatz.PackedSieve

open Collatz Collatz.Cycles Collatz.ResidueSieve

/-- A start above 1 that reaches one joins the orbit of 1. -/
theorem hasSmallerJoin_of_reachesOne {n : ℕ} (hn : 1 < n) (h : ReachesOne n) : HasSmallerJoin n := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hca, hc⟩ := exists_iterate_T_eq_iterate_T₁ a n
  have hsplit : T^[c] n = T^[c - a] 1 := by
    have h1 : T^[c] n = T^[c - a] (T^[a] n) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hca]
    rw [h1, ha]
  have h1 : T₁^[a] n = T^[c - a] 1 := hc.symm.trans hsplit
  rcases iterate_T_one (c - a) with h | h | h
  · exact ⟨1, 0, a, Nat.one_pos, hn, by rw [h1, h]; rfl⟩
  · refine ⟨1, 1, a + 1, Nat.one_pos, hn, ?_⟩
    have h2 : T₁^[a + 1] n = T₁ (T₁^[a] n) := Function.iterate_succ_apply' T₁ a n
    rw [h2, h1, h]
    decide
  · refine ⟨1, 1, a, Nat.one_pos, hn, ?_⟩
    rw [h1, h]
    decide

/-- The runs of one class of an open node above the verified range: the class starts above 1 and not
above `B0`, its members from number `(B0 - r) / two_d` on reach past `2 ^ e` members of the node, and
run `b` passes. -/
def classOK (B0 w e el k C R g b : ℕ) (t : Node) : Bool :=
  decide (1 < t.r) && decide (t.r ≤ B0) && decide (0 < t.two_d) &&
    decide (2 ^ e ≤ 3 * ((B0 - t.r) / t.two_d + R * (2 ^ el * C))) &&
    check w el k C g t.r t.two_d t.tr t.p3 ((B0 - t.r) / t.two_d + b * (2 ^ el * C))

/-- Run `i` of a table below `u`, above the verified range `B0`. As in `runOK` there are `3 * R` runs
per open node, `R` for each class of `q mod 3`, and a class whose starts are `2 mod 3` has none. Run
`i % R` of a class follows its members from number `(B0 - r) / two_d + (i % R) * (2 ^ el * C)` on. -/
def runOKFrom (B B0 w e el k C R f : ℕ) (u : Node) (paths groups : List ℕ) (i : ℕ) : Bool :=
  decide (B ≤ (nodeAt f u (paths.getD (i / (3 * R)) 0)).r +
      (nodeAt f u (paths.getD (i / (3 * R)) 0)).two_d * 2 ^ e) &&
    (decide ((third (nodeAt f u (paths.getD (i / (3 * R)) 0)) (i / R % 3)).r % 3 = 2) ||
      classOK B0 w e el k C R (groups.getD i 0) (i % R)
        (third (nodeAt f u (paths.getD (i / (3 * R)) 0)) (i / R % 3)))

/-- A node is covered once the range below `B0` is verified and, for every open node `f` levels below
it and every class of `q mod 3`, either the starts are `2 mod 3` or the packed runs above `B0` pass. -/
theorem covered_of_runs_from {B B0 w e el k C R f : ℕ} {u : Node} {paths groups : List ℕ}
    (hV : VerifiedBelow B0) (hu : u.Valid) (hp : openPaths f u = paths) (hR : 0 < R)
    (hm : 0 < 2 ^ el * C)
    (h : ∀ i < paths.length * (3 * R), runOKFrom B B0 w e el k C R f u paths groups i = true) :
    SubtreeCovered B u := by
  refine covered_of_paths hu hp (fun l hl => ?_)
  intro q hq
  have hv := nodeAt_valid f u (paths.getD l 0) hu
  have hρ : q % 3 < 3 := Nat.mod_lt _ (by decide)
  have hq3 : 3 * (q / 3) + q % 3 = q := Nat.div_add_mod q 3
  -- index arithmetic for a run of this node
  have hidx : ∀ ρ b, ρ < 3 → b < R →
      (l * 3 + ρ) * R + b < paths.length * (3 * R) ∧
      ((l * 3 + ρ) * R + b) / (3 * R) = l ∧ ((l * 3 + ρ) * R + b) / R % 3 = ρ ∧
      ((l * 3 + ρ) * R + b) % R = b := by
    intro ρ b hρ' hb
    have h1 : (l * 3 + ρ) * R + b < (l * 3 + ρ + 1) * R := by
      rw [Nat.add_mul (l * 3 + ρ) 1 R, Nat.one_mul]
      omega
    have h2 : (l * 3 + ρ + 1) * R ≤ (l + 1) * (3 * R) := by
      have : l * 3 + ρ + 1 ≤ (l + 1) * 3 := by omega
      calc (l * 3 + ρ + 1) * R ≤ (l + 1) * 3 * R := Nat.mul_le_mul_right R this
        _ = (l + 1) * (3 * R) := by ring
    have h3 : (l + 1) * (3 * R) ≤ paths.length * (3 * R) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl)
    have h4 : l * (3 * R) ≤ (l * 3 + ρ) * R + b := by
      have : l * (3 * R) = l * 3 * R := by ring
      have h5 : l * 3 * R ≤ (l * 3 + ρ) * R := Nat.mul_le_mul_right R (Nat.le_add_right _ _)
      omega
    have hdivR : ((l * 3 + ρ) * R + b) / R = l * 3 + ρ :=
      Nat.div_eq_of_lt_le (Nat.le_add_right _ _) h1
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact Nat.div_eq_of_lt_le h4 (by omega)
    · rw [hdivR]
      omega
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  -- the member as a member of its class
  have hn : (third (nodeAt f u (paths.getD l 0)) (q % 3)).r +
      (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d * (q / 3) =
      (nodeAt f u (paths.getD l 0)).r + (nodeAt f u (paths.getD l 0)).two_d * q := by
    show (nodeAt f u (paths.getD l 0)).r + (nodeAt f u (paths.getD l 0)).two_d * (q % 3) +
      3 * (nodeAt f u (paths.getD l 0)).two_d * (q / 3) = _
    have : (nodeAt f u (paths.getD l 0)).two_d * (q % 3) +
        3 * (nodeAt f u (paths.getD l 0)).two_d * (q / 3) =
        (nodeAt f u (paths.getD l 0)).two_d * (3 * (q / 3) + q % 3) := by ring
    rw [Nat.add_assoc, this, hq3]
  -- `q` is below `2 ^ e`
  obtain ⟨hi0, hl0, hρ0, hb0⟩ := hidx (q % 3) 0 hρ hR
  have h0 := h _ hi0
  unfold runOKFrom at h0
  rw [Bool.and_eq_true, hl0, hρ0, hb0, Bool.or_eq_true] at h0
  have hB := of_decide_eq_true h0.1
  have hqlt : q < 2 ^ e := by
    by_contra hge
    have hge' : 2 ^ e ≤ q := Nat.le_of_not_lt hge
    have := Nat.mul_le_mul_left (nodeAt f u (paths.getD l 0)).two_d hge'
    omega
  by_cases hd3 : (third (nodeAt f u (paths.getD l 0)) (q % 3)).r % 3 = 2
  · -- every start of this class is `2 mod 3`
    have hmod : ((nodeAt f u (paths.getD l 0)).r + (nodeAt f u (paths.getD l 0)).two_d * q) % 3
        = 2 := by
      rw [← hn]
      show ((third (nodeAt f u (paths.getD l 0)) (q % 3)).r +
        3 * (nodeAt f u (paths.getD l 0)).two_d * (q / 3)) % 3 = 2
      rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact hd3
    exact join_of_mod3_eq2 (k := 0) (by simpa using hmod) (by simp; omega)
  · -- the runs of the class pass
    have live : ∀ b, b < R → classOK B0 w e el k C R (groups.getD ((l * 3 + q % 3) * R + b) 0) b
        (third (nodeAt f u (paths.getD l 0)) (q % 3)) = true := by
      intro b hb
      obtain ⟨hi, hl', hρ', hb'⟩ := hidx (q % 3) b hρ hb
      have hrun := h _ hi
      unfold runOKFrom at hrun
      rw [Bool.and_eq_true, hl', hρ', hb', Bool.or_eq_true] at hrun
      rcases hrun.2 with hdead | hlive
      · exact absurd (of_decide_eq_true hdead) hd3
      · exact hlive
    have hlive := live 0 hR
    unfold classOK at hlive
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlive
    obtain ⟨⟨⟨⟨hr1, hrB⟩, htd⟩, hcap⟩, _⟩ := hlive
    rw [← hn]
    by_cases hlow : q / 3 < (B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
        (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d
    · -- below the verified range
      have h2 : (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d *
          ((B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
            (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d) ≤
          B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r := Nat.mul_div_le _ _
      have h3 : (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d * (q / 3 + 1) ≤
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d *
          ((B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
            (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d) :=
        Nat.mul_le_mul_left _ hlow
      have h4 : (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d * (q / 3 + 1) =
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d * (q / 3) +
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d := by ring
      exact hasSmallerJoin_of_reachesOne (by omega) (hV _ (by omega) (by omega))
    · -- in a run
      have hJle := Nat.le_of_not_lt hlow
      have hjlt : q / 3 - (B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d < R * (2 ^ el * C) := by omega
      have hb : (q / 3 - (B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d) / (2 ^ el * C) < R := by
        rw [Nat.div_lt_iff_lt_mul hm]
        exact hjlt
      have hlive' := live _ hb
      unfold classOK at hlive'
      simp only [Bool.and_eq_true] at hlive'
      have hchk := hlive'.2
      have h1 := Nat.div_add_mod (q / 3 - (B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d) (2 ^ el * C)
      have h2 := Nat.mod_lt (q / 3 - (B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d) hm
      have h3 : 2 ^ el * C * ((q / 3 - (B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d) / (2 ^ el * C)) =
          (q / 3 - (B0 - (third (nodeAt f u (paths.getD l 0)) (q % 3)).r) /
          (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d) / (2 ^ el * C) * (2 ^ el * C) :=
        Nat.mul_comm _ _
      exact check_sound (third_valid hv (q % 3)) hchk (q / 3) (by omega) (by omega)

/-! ## One number per kernel evaluation -/

open Lean Elab Command in
/-- `packed_chunks A a k : m₁ m₂ …` declares the theorems `a(k+1) : A m₁`, `a(k+2) : A m₂` and so on,
each one `forall_lt_chunk` applied to the theorem before it and one kernel evaluation. A generated file
then holds one number for each kernel evaluation in place of one line. -/
elab "packed_chunks " A:ident a:ident k:num " : " ms:num* : command => do
  let mut j := k.getNat
  for m in ms do
    let prev := mkIdent (Name.mkSimple (toString a.getId ++ toString j))
    let next := mkIdent (Name.mkSimple (toString a.getId ++ toString (j + 1)))
    elabCommand (← `(theorem $next : $A $m :=
      Collatz.PackedSieve.forall_lt_chunk $prev (by decide +kernel)))
    j := j + 1

end Collatz.PackedSieve
