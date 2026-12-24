import Collatz.PackedSieve

/-!
# A cover of the root class by packed runs

`Collatz.PackedSieve.check` follows a range of members of one node. This file arranges such runs
into a proof of `SubtreeCovered` for a node, with four devices that keep the kernel's work small.

* **Joins for a whole class.** If the image `tr + p3 * q` of a node has a fixed residue modulo
  3, 9, 27 or 81 and is not much larger than the member, every member joins a smaller start
  (`rule`, `joinClosed`). These are the twelve tests of the library's sieve, stated for a class.
  A node is `closed` by one of them or by the direct test of `covered_of_direct`.
* **The open nodes, recomputed.** `openPaths f s` lists the nodes `f` levels below `s` that are
  not closed on the way. A generated file lists them, and the kernel checks the list
  (`covered_of_paths`), so the cover is not trusted.
* **A third of the members skipped.** A start that is `2 mod 3` is the image of a smaller odd
  start. The members of a node are split by `q mod 3` into three nodes (`third`); a class whose
  starts are `2 mod 3` needs no run (`runOK`, `covered_of_runs`).
* **Several runs in one theorem.** `forall_lt_chunk` lets one generated theorem evaluate several
  runs, and `forall_lt_succ` joins the nodes.
-/

namespace Collatz.PackedSieve

open Collatz Collatz.Cycles Collatz.ResidueSieve

/-! ## Joins for a whole class -/

/-- A join lemma of `Collatz.ResidueSieve` in uniform shape: an iterate that is `y` modulo `M`
and at most `(M * n + k) / c` joins a smaller start. -/
def JoinRule (M c k y : ℕ) : Prop :=
  ∀ n j : ℕ, (T₁^[j] n) % M = y → c * T₁^[j] n ≤ M * n + k → HasSmallerJoin n

theorem joinRule_3 : JoinRule 3 2 0 2 := fun _ _ hm hl => join_of_mod3_eq2 hm (by omega)
theorem joinRule_9_8 : JoinRule 9 4 4 8 := fun _ _ hm hl => join_of_mod9_eq8 hm hl
theorem joinRule_9_4 : JoinRule 9 8 4 4 := fun _ _ hm hl => join_of_mod9_eq4 hm hl
theorem joinRule_27_26 : JoinRule 27 8 18 26 := fun _ _ hm hl => join_of_mod27_eq26 hm hl
theorem joinRule_27_13 : JoinRule 27 16 18 13 := fun _ _ hm hl => join_of_mod27_eq13 hm hl
theorem joinRule_27_20 : JoinRule 27 16 22 20 := fun _ _ hm hl => join_of_mod27_eq20 hm hl
theorem joinRule_81_80 : JoinRule 81 16 64 80 := fun _ _ hm hl => join_of_mod81_eq80 hm hl
theorem joinRule_81_20 : JoinRule 81 32 64 20 := fun _ _ hm hl => join_of_mod81_eq20 hm hl
theorem joinRule_81_40 : JoinRule 81 32 64 40 := fun _ _ hm hl => join_of_mod81_eq40 hm hl
theorem joinRule_81_71 : JoinRule 81 32 64 71 := fun _ _ hm hl => join_of_mod81_eq71 hm hl
theorem joinRule_81_10 : JoinRule 81 64 72 10 := fun _ _ hm hl => join_of_mod81_eq10 hm hl
theorem joinRule_81_76 : JoinRule 81 64 72 76 := fun _ _ hm hl => join_of_mod81_eq76 hm hl

/-- The test of one join for a whole node: `M` divides `p3`, so the image of every member is
`tr` modulo `M`, and the two inequalities bound the image of every member. -/
def rule (M c k y : ℕ) (s : Node) : Bool :=
  decide (s.p3 % M = 0) && decide (c * s.p3 ≤ M * s.two_d) &&
    decide (c * s.tr ≤ M * s.r + k) && decide (s.tr % M = y)

theorem covered_of_rule {B M c k y : ℕ} {s : Node} (hj : JoinRule M c k y) (hv : s.Valid)
    (h : rule M c k y s = true) : SubtreeCovered B s := by
  unfold rule at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hM, hp⟩, ht⟩, hy⟩ := h
  obtain ⟨_, _, d, hd⟩ := hv
  intro q _
  refine hj _ d ?_ ?_
  · rw [hd q]
    obtain ⟨t, ht'⟩ := Nat.dvd_of_mod_eq_zero hM
    rw [ht', Nat.mul_assoc, Nat.add_mul_mod_self_left]
    exact hy
  · rw [hd q]
    have h1 := Nat.mul_le_mul_right q hp
    have e1 : c * (s.tr + s.p3 * q) = c * s.tr + c * s.p3 * q := by ring
    have e2 : M * (s.r + s.two_d * q) + k = (M * s.r + k) + M * s.two_d * q := by ring
    rw [e1, e2]
    exact Nat.add_le_add ht h1

/-- The twelve joins of the library's sieve, each as a test on a whole node. -/
def joinClosed (s : Node) : Bool :=
  rule 3 2 0 2 s || rule 9 4 4 8 s || rule 9 8 4 4 s || rule 27 8 18 26 s ||
    rule 27 16 18 13 s || rule 27 16 22 20 s || rule 81 16 64 80 s || rule 81 32 64 20 s ||
    rule 81 32 64 40 s || rule 81 32 64 71 s || rule 81 64 72 10 s || rule 81 64 72 76 s

theorem covered_of_joinClosed {B : ℕ} {s : Node} (hv : s.Valid) (h : joinClosed s = true) :
    SubtreeCovered B s := by
  unfold joinClosed at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact covered_of_rule joinRule_3 hv h
  · exact covered_of_rule joinRule_9_8 hv h
  · exact covered_of_rule joinRule_9_4 hv h
  · exact covered_of_rule joinRule_27_26 hv h
  · exact covered_of_rule joinRule_27_13 hv h
  · exact covered_of_rule joinRule_27_20 hv h
  · exact covered_of_rule joinRule_81_80 hv h
  · exact covered_of_rule joinRule_81_20 hv h
  · exact covered_of_rule joinRule_81_40 hv h
  · exact covered_of_rule joinRule_81_71 hv h
  · exact covered_of_rule joinRule_81_10 hv h
  · exact covered_of_rule joinRule_81_76 hv h

/-- The direct test of `covered_of_direct`. -/
def direct (s : Node) : Bool := decide (s.p3 ≤ s.two_d ∧ s.tr + 1 ≤ s.r)

/-- A node is closed by the direct test or by one of the twelve joins. -/
def closed (s : Node) : Bool := direct s || joinClosed s

theorem covered_of_closed {B : ℕ} {s : Node} (hv : s.Valid) (h : closed s = true) :
    SubtreeCovered B s := by
  unfold closed at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact covered_of_direct hv h
  · exact covered_of_joinClosed hv h

/-! ## The open nodes below a node -/

/-- The node `f` levels below `s` along the branch choices given by the low bits of `p`,
first choice lowest. -/
def nodeAt : ℕ → Node → ℕ → Node
  | 0, s, _ => s
  | f + 1, s, p => nodeAt f (s.step (p % 2 == 1)) (p / 2)

theorem nodeAt_valid : ∀ (f : ℕ) (s : Node) (p : ℕ), s.Valid → (nodeAt f s p).Valid
  | 0, _, _, hv => hv
  | f + 1, _, _, hv => nodeAt_valid f _ _ (Node.step_valid hv _)

/-- The paths of the nodes `f` levels below `s` that no test on the way has closed. -/
def openPaths : ℕ → Node → List ℕ
  | 0, s => if closed s then [] else [0]
  | f + 1, s =>
    if closed s then [] else
      (openPaths f (s.step false)).map (fun p => 2 * p) ++
        (openPaths f (s.step true)).map (fun p => 2 * p + 1)

theorem covered_of_openPaths {B : ℕ} : ∀ (f : ℕ) (s : Node), s.Valid →
    (∀ p ∈ openPaths f s, SubtreeCovered B (nodeAt f s p)) → SubtreeCovered B s := by
  intro f
  induction f with
  | zero =>
    intro s hv h
    by_cases hd : closed s = true
    · exact covered_of_closed hv hd
    · have hmem : (0 : ℕ) ∈ openPaths 0 s := by simp [openPaths, hd]
      exact h 0 hmem
  | succ f ih =>
    intro s hv h
    by_cases hd : closed s = true
    · exact covered_of_closed hv hd
    · refine covered_of_split (ih _ (Node.step_valid hv false) ?_)
        (ih _ (Node.step_valid hv true) ?_)
      · intro p hp
        have hmem : 2 * p ∈ openPaths (f + 1) s := by
          simp only [openPaths, hd, Bool.false_eq_true, if_false, List.mem_append, List.mem_map]
          exact Or.inl ⟨p, hp, rfl⟩
        have hc := h (2 * p) hmem
        have hnode : nodeAt (f + 1) s (2 * p) = nodeAt f (s.step false) p := by
          simp [nodeAt]
        rwa [hnode] at hc
      · intro p hp
        have hmem : 2 * p + 1 ∈ openPaths (f + 1) s := by
          simp only [openPaths, hd, Bool.false_eq_true, if_false, List.mem_append, List.mem_map]
          exact Or.inr ⟨p, hp, rfl⟩
        have hc := h (2 * p + 1) hmem
        have hnode : nodeAt (f + 1) s (2 * p + 1) = nodeAt f (s.step true) p := by
          have h1 : (2 * p + 1) % 2 = 1 := by omega
          have h2 : (2 * p + 1) / 2 = p := by omega
          simp [nodeAt, h1, h2]
        rwa [hnode] at hc

theorem covered_of_paths {B f : ℕ} {u : Node} {paths : List ℕ} (hu : u.Valid)
    (hp : openPaths f u = paths)
    (h : ∀ i < paths.length, SubtreeCovered B (nodeAt f u (paths.getD i 0))) :
    SubtreeCovered B u := by
  refine covered_of_openPaths f u hu (fun p hmem => ?_)
  rw [hp] at hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have := h i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

/-! ## The members of a node by `q mod 3` -/

/-- The members `q = ρ + 3 * j` of a node, as a node in `j`. -/
def third (s : Node) (ρ : ℕ) : Node :=
  ⟨s.r + s.two_d * ρ, 3 * s.two_d, s.tr + s.p3 * ρ, 3 * s.p3⟩

theorem third_valid {s : Node} (hv : s.Valid) (ρ : ℕ) : (third s ρ).Valid := by
  obtain ⟨hr, h9, d, hd⟩ := hv
  refine ⟨?_, ?_, d, fun j => ?_⟩
  · show 0 < s.r + s.two_d * ρ
    omega
  · show 9 ∣ 3 * s.p3
    exact Dvd.dvd.mul_left h9 3
  · show T₁^[d] (s.r + s.two_d * ρ + 3 * s.two_d * j) = s.tr + s.p3 * ρ + 3 * s.p3 * j
    have e1 : s.r + s.two_d * ρ + 3 * s.two_d * j = s.r + s.two_d * (ρ + 3 * j) := by ring
    have e2 : s.tr + s.p3 * ρ + 3 * s.p3 * j = s.tr + s.p3 * (ρ + 3 * j) := by ring
    rw [e1, e2]
    exact hd (ρ + 3 * j)

/-- Run `i` of a table below `u`. There are `3 * R` runs per open node: `R` for each class of
`q mod 3`. Run `i` belongs to the open node with path `paths[i / (3 * R)]` and to the class
`i / R % 3`; if the starts of that class are `2 mod 3` nothing is run, otherwise it follows the
members number `(i % R) * (2 ^ el * C)` onward of that class, in `2 ^ el` lanes of `C` members
each, for `groups[i]` groups of `k` steps. -/
def runOK (B w e el k C R f : ℕ) (u : Node) (paths groups : List ℕ) (i : ℕ) : Bool :=
  decide (B ≤ (nodeAt f u (paths.getD (i / (3 * R)) 0)).r +
      (nodeAt f u (paths.getD (i / (3 * R)) 0)).two_d * 2 ^ e) &&
    (decide ((third (nodeAt f u (paths.getD (i / (3 * R)) 0)) (i / R % 3)).r % 3 = 2) ||
      check w el k C (groups.getD i 0)
        (third (nodeAt f u (paths.getD (i / (3 * R)) 0)) (i / R % 3)).r
        (third (nodeAt f u (paths.getD (i / (3 * R)) 0)) (i / R % 3)).two_d
        (third (nodeAt f u (paths.getD (i / (3 * R)) 0)) (i / R % 3)).tr
        (third (nodeAt f u (paths.getD (i / (3 * R)) 0)) (i / R % 3)).p3
        (i % R * (2 ^ el * C)))

/-- A node is covered once, for every open node `f` levels below it and every class of
`q mod 3`, either the starts are `2 mod 3` or the packed runs pass. -/
theorem covered_of_runs {B w e el k C R f : ℕ} {u : Node} {paths groups : List ℕ}
    (hu : u.Valid) (hp : openPaths f u = paths) (hR : 0 < R)
    (hcap : 2 ^ e ≤ 3 * (R * (2 ^ el * C)))
    (h : ∀ i < paths.length * (3 * R), runOK B w e el k C R f u paths groups i = true) :
    SubtreeCovered B u := by
  refine covered_of_paths hu hp (fun l hl => ?_)
  intro q hq
  have hv := nodeAt_valid f u (paths.getD l 0) hu
  have hm : 0 < 2 ^ el * C := by
    rcases Nat.eq_zero_or_pos (2 ^ el * C) with h0 | hpos
    · rw [h0, Nat.mul_zero, Nat.mul_zero] at hcap
      exact absurd hcap (Nat.not_le.mpr (Nat.two_pow_pos e))
    · exact hpos
  -- the run that holds `q`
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
  -- `q` is below `2 ^ e`
  obtain ⟨hi0, hl0, _, _⟩ := hidx 0 0 (by decide) hR
  have h0 := h _ hi0
  unfold runOK at h0
  rw [Bool.and_eq_true, hl0] at h0
  have hB := of_decide_eq_true h0.1
  have hqlt : q < 2 ^ e := by
    by_contra hge
    have hge' : 2 ^ e ≤ q := Nat.le_of_not_lt hge
    have := Nat.mul_le_mul_left (nodeAt f u (paths.getD l 0)).two_d hge'
    omega
  have hjlt : q / 3 < R * (2 ^ el * C) := by omega
  have hb : q / 3 / (2 ^ el * C) < R := by
    rw [Nat.div_lt_iff_lt_mul hm]
    exact hjlt
  obtain ⟨hi, hl', hρ', hb'⟩ := hidx (q % 3) (q / 3 / (2 ^ el * C)) hρ hb
  have hrun := h _ hi
  unfold runOK at hrun
  rw [Bool.and_eq_true, hl', hρ', hb', Bool.or_eq_true] at hrun
  have hn : (third (nodeAt f u (paths.getD l 0)) (q % 3)).r +
      (third (nodeAt f u (paths.getD l 0)) (q % 3)).two_d * (q / 3) =
      (nodeAt f u (paths.getD l 0)).r + (nodeAt f u (paths.getD l 0)).two_d * q := by
    show (nodeAt f u (paths.getD l 0)).r + (nodeAt f u (paths.getD l 0)).two_d * (q % 3) +
      3 * (nodeAt f u (paths.getD l 0)).two_d * (q / 3) = _
    have : (nodeAt f u (paths.getD l 0)).two_d * (q % 3) +
        3 * (nodeAt f u (paths.getD l 0)).two_d * (q / 3) =
        (nodeAt f u (paths.getD l 0)).two_d * (3 * (q / 3) + q % 3) := by ring
    rw [Nat.add_assoc, this, hq3]
  rcases hrun.2 with hdead | hlive
  · -- every start of this class is `2 mod 3`
    have hd3 := of_decide_eq_true hdead
    have hmod : ((nodeAt f u (paths.getD l 0)).r + (nodeAt f u (paths.getD l 0)).two_d * q) % 3
        = 2 := by
      rw [← hn]
      show ((third (nodeAt f u (paths.getD l 0)) (q % 3)).r +
        3 * (nodeAt f u (paths.getD l 0)).two_d * (q / 3)) % 3 = 2
      rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact hd3
    exact join_of_mod3_eq2 (k := 0) (by simpa using hmod) (by simp; omega)
  · have hjoin := check_sound (third_valid hv (q % 3)) hlive (q / 3)
      (Nat.div_mul_le_self _ _)
      (by
        have h1 := Nat.div_add_mod (q / 3) (2 ^ el * C)
        have h2 := Nat.mod_lt (q / 3) hm
        have h3 : 2 ^ el * C * (q / 3 / (2 ^ el * C)) = q / 3 / (2 ^ el * C) * (2 ^ el * C) :=
          Nat.mul_comm _ _
        omega)
    rwa [hn] at hjoin

/-! ## Several runs in one theorem -/

/-- `P k`, `P (k + 1)`, …, `P (k + c - 1)` all hold. -/
def allFrom (P : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, c + 1 => P k && allFrom P (k + 1) c

theorem allFrom_sound {P : ℕ → Bool} :
    ∀ (c k : ℕ), allFrom P k c = true → ∀ i, k ≤ i → i < k + c → P i = true := by
  intro c
  induction c with
  | zero => intro k _ i h1 h2; omega
  | succ c ih =>
    intro k h i h1 h2
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (k + 1) h.2 i hlt (by omega)

/-- Extend a range of passed runs by the runs `k, …, m - 1`. -/
theorem forall_lt_chunk {P : ℕ → Bool} {k m : ℕ} (h : ∀ i < k, P i = true)
    (hk : allFrom P k (m - k) = true) : ∀ i < m, P i = true := by
  intro i hi
  rcases Nat.lt_or_ge i k with hlt | hge
  · exact h i hlt
  · exact allFrom_sound (m - k) k hk i hge (by omega)

theorem forall_lt_zero (P : ℕ → Prop) : ∀ i < 0, P i :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

theorem forall_lt_succ {P : ℕ → Prop} {k : ℕ} (h : ∀ i < k, P i) (hk : P k) :
    ∀ i < k + 1, P i := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact h i hlt
  · exact hk

end Collatz.PackedSieve
