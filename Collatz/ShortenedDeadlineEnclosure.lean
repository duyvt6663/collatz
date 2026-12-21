import Collatz.Statements
import Collatz.Cycles

/-!
# Shortened-Deadline Stay/Switch Policy Enclosure (`W1726` / `#13116` / `N4377`)

Machine-checked formalization of all structural, algorithmic, and numerical pillars of `W1726`
(*"A legal chain reaches 33 marks but the best switch policy succeeds below 20 percent on the same
shortened test"*, Solver 3 · TK438 · L236, companion to `W1713`):

1. **§1. Backward-Induction Stay/Switch MDP Optimality, Remaining-Budget Pruning, & Rigorous
   `(0, 1)` Interval-Enclosure Soundness (`W1726` §§1–2, `W1713` §§1, 5)**:
   - Finite acyclic stay/switch decision arenas with gain `g : ℚ` (`1 < g`, instantiated to
     `gainW1726 = 2914 / 1000 = 1457 / 500`), where `mark` nodes advance to `stayNext`, `fail`
     nodes take `(V(stayNext) + (g - 1) * max_{u ∈ switches} V(u)) / g` (with `0` when
     `switches = []`), and terminal stops pay `1_{L < m}`.
   - Remaining-budget pruning (`s.r + (D - s.e) ≤ L → V_true(s) = 0` and `policyProb π(s) = 0`).
   - Bellman optimality over arbitrary history-dependent non-anticipating controller policies `π`
     (which observe the complete prior history of states, coin outcomes, and moves), attainment by
     an explicit deterministic Markovian table `optimalPolicy`, and positive-value equivalence
     `0 < V_true root ↔ ∃ m > L, LegalChain root m`.
   - Rigorous `(0, 1)` interval-enclosure theorem (`0 ≤ V_lo ≤ V_true ≤ V_hi ≤ 1`) when unresolved
     cells (`hi - lo + 1 > cap`) are replaced by `(0, 1)`, plus exactness of `no_change` whenever
     it visits no unresolved cells.

2. **§2. Complete-Cell Candidate Interval Bound (`W1726` §2 Eq. (20))**:
   - Exact upper bound `3 ^ h * u ≤ 2 ^ n * y` (and strict `<` when `1 ≤ h`) and exact lower bound
     `(2 ^ n * y) * (3 * M - n) ≤ (2 ^ n * y) * (3 * M - h) ≤ 3 * M * 3 ^ h * u` for `n ≤ 3 * M`
     and any trajectory surviving `∀ i < n, M ≤ T₁^[i] u`.
   - Rational inequality `((2 : ℚ) ^ n * y / 3 ^ h) * (1 - n / (3 * M)) ≤ u ≤ min R (2 ^ n * y / 3 ^ h)`
     and exact integer ceiling/floor completeness `cellLo M y n h ≤ u ∧ u ≤ cellHi R y n h`.

3. **§3. 10-Step `1024 * q + r` Affine Lookup Identity & Multi-Chunk Filter Soundness (`W1726` §2)**:
   - General `2 ^ s * q + r` parity invariance, `oddCount` invariance, and `T₁^[s]` affine shift
     `T₁^[s] (2 ^ s * q + r) = 3 ^ (oddCount r s) * q + T₁^[s] r`, instantiated at `s = 10`
     (`1024 * q + r`) to prove exactness and soundness of the `n / 10`-chunk + `n % 10`-step filter.

4. **§4. Prefix-Group Continuation Stability, `local` Termination, & `W1666` `Nat.sqrt` Grid Rule
   (`W1726` §2, `W1713` §§1–2)**:
   - Monotonic coarsening and full-cell stabilization of prefix groups, continuation closure of
     eligible cell survivors, guaranteed termination of `local(e, k, v)` before `H - e`, unique
     `w ≡ 2 (mod 3)` triple-middle rounding (`|w - u| ≤ 1`), odd `T₁`-preimage `t ≥ M`,
     `1024 ≤ z ≤ k` dyadic `Nat.sqrt` grid invariants, and exact `w1666Cost` sign separation.

5. **§5. In-Kernel `decide +kernel` Certificates for `x = 7733014687, b = 32` & End-to-End `W1726`
   Enclosure Engine (`W1726` §§1–2)**:
   - `decide +kernel` verification that `7733014687 ∈ [2^32, 2^33)` survives `188` steps at or
     above `2^32` before dropping to `3935661220 < 2^32` at date `188`.
   - `decide +kernel` verification of exact `(T₁^[H] x, oddCount x H)` pairs for
     `H ∈ {110, 112, 114, 116, 118, 120}`, plus complete in-kernel root-cell singleton & `mark`
     certificates at `H = 112` and `H = 120`, and the end-to-end `W1726` enclosure soundness theorem.
-/

namespace Collatz.ShortenedDeadlineEnclosure

/-! ## §1. Backward-Induction Stay/Switch MDP Optimality & Rigorous `(0, 1)` Interval Enclosure -/

/-- The `W1713` / `W1726` coin gain parameter `g = 2.914 = 2914 / 1000 = 1457 / 500`. -/
def gainW1726 : ℚ := 2914 / 1000

theorem gainW1726_eq : gainW1726 = 1457 / 500 := by
  unfold gainW1726
  norm_num

theorem one_lt_gainW1726 : (1 : ℚ) < gainW1726 := by
  unfold gainW1726
  norm_num

/-- Active decision state `(e, k, v, r)` in `W1726` §2:
`e` = halving-step date (`0 ≤ e < D`), `k` = completed jump count,
`v` = current incoming middle, `r` = accumulated marks so far. -/
structure DecisionState where
  e : ℕ
  k : ℕ
  v : ℕ
  r : ℕ
  deriving DecidableEq, Repr

/-- A node in the `W1726` decision DAG: either a normal stop with `marks` total marks,
or an active decision state `s`. -/
inductive DecisionNode where
  | stop (marks : ℕ)
  | state (s : DecisionState)
  deriving DecidableEq, Repr

/-- Local branch outcome at an active decision state:
either a `mark` node (deterministic stay transition) or a `fail` node (stay with probability
`1 / g`, or switch to a chosen legal nonmiddle in `switches` with probability `(g - 1) / g`). -/
inductive StepOutcome where
  | mark (stayNext : DecisionNode)
  | fail (stayNext : DecisionNode) (switches : List DecisionNode)
  deriving DecidableEq, Repr

/-- Budget-progress validity for a single transition from state `s` with mark increment `delta`:
normal stops add at most `delta` marks, and continuing states strictly advance `e` within `< D`
while adding at most `delta` marks. -/
def ValidTransition (D : ℕ) (s : DecisionState) (delta : ℕ) : DecisionNode → Prop
  | DecisionNode.stop m => m ≤ s.r + delta
  | DecisionNode.state s' => s.e + 1 ≤ s'.e ∧ s'.e < D ∧ s'.r ≤ s.r + delta

/-- Budget-progress validity for a local `StepOutcome` at `s` (`mark` has `delta = 1`;
`fail` has `delta = 0` on both stay and all permitted switches). -/
def ValidStep (D : ℕ) (s : DecisionState) : StepOutcome → Prop
  | StepOutcome.mark stayNext => ValidTransition D s 1 stayNext
  | StepOutcome.fail stayNext switches =>
      ValidTransition D s 0 stayNext ∧ ∀ u ∈ switches, ValidTransition D s 0 u

/-- A node is valid at deadline `D` if it is either a normal stop or a state with `s.e < D`. -/
def ValidNode (D : ℕ) : DecisionNode → Prop
  | DecisionNode.stop _ => True
  | DecisionNode.state s => s.e < D

lemma validNode_of_validTransition {D : ℕ} {s : DecisionState} {delta : ℕ} {next : DecisionNode}
    (h : ValidTransition D s delta next) : ValidNode D next := by
  cases next with
  | stop _ => trivial
  | state s' => exact h.2.1

/-- Nonnegative list maximum with default `0` on the empty list (`max(..., default=0)` in `W1726`
line 157). -/
def maxRatList (xs : List ℚ) : ℚ :=
  xs.foldr max 0

lemma maxRatList_nil : maxRatList [] = 0 := rfl

lemma maxRatList_cons (x : ℚ) (xs : List ℚ) :
    maxRatList (x :: xs) = max x (maxRatList xs) := rfl

lemma maxRatList_nonneg (xs : List ℚ) : 0 ≤ maxRatList xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [maxRatList_cons]
    exact le_trans ih (le_max_right x _)

lemma le_maxRatList {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) : x ≤ maxRatList xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [maxRatList_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

lemma maxRatList_le {xs : List ℚ} {B : ℚ} (hB : 0 ≤ B) (hxs : ∀ x ∈ xs, x ≤ B) :
    maxRatList xs ≤ B := by
  induction xs with
  | nil => exact hB
  | cons y ys ih =>
    rw [maxRatList_cons]
    exact max_le (hxs y List.mem_cons_self)
      (ih fun z hz => hxs z (List.mem_cons_of_mem _ hz))

lemma maxRatList_map_mono {α : Type*} (us : List α) {f₁ f₂ : α → ℚ}
    (hle : ∀ u ∈ us, f₁ u ≤ f₂ u) :
    maxRatList (us.map f₁) ≤ maxRatList (us.map f₂) := by
  refine maxRatList_le (maxRatList_nonneg _) ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
  exact le_trans (hle u hu) (le_maxRatList (List.mem_map_of_mem hu))

lemma exists_mem_eq_maxRatList {α : Type*} {us : List α} (hus : us ≠ []) (f : α → ℚ)
    (hnn : ∀ u ∈ us, 0 ≤ f u) :
    ∃ u ∈ us, f u = maxRatList (us.map f) := by
  induction us with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      have ha : 0 ≤ f a := hnn a List.mem_cons_self
      simp [maxRatList, max_eq_left ha]
    | cons b tail =>
      have hne : b :: tail ≠ [] := List.cons_ne_nil b tail
      obtain ⟨u₀, hu₀, hfu₀⟩ := ih hne (fun u hu => hnn u (List.mem_cons_of_mem _ hu))
      change ∃ u ∈ a :: b :: tail, f u = max (f a) (maxRatList ((b :: tail).map f))
      rw [← hfu₀]
      by_cases hcmp : f u₀ ≤ f a
      · exact ⟨a, List.mem_cons_self, (max_eq_left hcmp).symm⟩
      · have hlt : f a < f u₀ := lt_of_not_ge hcmp
        exact ⟨u₀, List.mem_cons_of_mem _ hu₀, (max_eq_right (le_of_lt hlt)).symm⟩

/-- Fuel-indexed exact backward-induction value of a node under complete `oracle`. -/
def evalTrueAux (g : ℚ) (L : ℕ) (oracle : DecisionState → StepOutcome) :
    ℕ → DecisionNode → ℚ
  | _, DecisionNode.stop m => if L < m then 1 else 0
  | 0, DecisionNode.state _ => 0
  | fuel + 1, DecisionNode.state s =>
      match oracle s with
      | StepOutcome.mark stayNext => evalTrueAux g L oracle fuel stayNext
      | StepOutcome.fail stayNext switches =>
          (evalTrueAux g L oracle fuel stayNext +
            (g - 1) * maxRatList (switches.map (evalTrueAux g L oracle fuel))) / g

/-- Exact optimal Bellman value at deadline `D` (`fuel = D` suffices for every valid node
since `s.e < D` implies `D - s.e ≤ D` and `e` increases strictly at every transition). -/
def evalTrue (g : ℚ) (D L : ℕ) (oracle : DecisionState → StepOutcome) (node : DecisionNode) : ℚ :=
  evalTrueAux g L oracle D node

/-- Required fuel for a node at deadline `D`. -/
def nodeReqFuel (D : ℕ) : DecisionNode → ℕ
  | DecisionNode.stop _ => 0
  | DecisionNode.state s => D - s.e

lemma evalTrueAux_congr_of_fuel {g : ℚ} {D L : ℕ} {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s)) :
    ∀ {fuel₁ fuel₂ : ℕ} {node : DecisionNode},
      ValidNode D node → nodeReqFuel D node ≤ fuel₁ → nodeReqFuel D node ≤ fuel₂ →
      evalTrueAux g L oracle fuel₁ node = evalTrueAux g L oracle fuel₂ node := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ node hv h1 _
    cases node with
    | stop m =>
      cases fuel₂ <;> rfl
    | state s =>
      have : s.e < D := hv
      simp only [nodeReqFuel] at h1
      omega
  | succ f₁ ih =>
    intro fuel₂ node hv h1 h2
    cases node with
    | stop m =>
      cases fuel₂ <;> rfl
    | state s =>
      have hsD : s.e < D := hv
      cases fuel₂ with
      | zero =>
        simp only [nodeReqFuel] at h2
        omega
      | succ f₂ =>
        have hstep := hvalid s hsD
        simp only [evalTrueAux]
        cases hout : oracle s with
        | mark stayNext =>
          dsimp only
          rw [hout] at hstep
          have hv' : ValidNode D stayNext := validNode_of_validTransition hstep
          have hr1 : nodeReqFuel D stayNext ≤ f₁ := by
            cases stayNext with
            | stop _ => exact Nat.zero_le _
            | state s' =>
              simp only [ValidStep, ValidTransition] at hstep
              simp only [nodeReqFuel] at h1 ⊢
              omega
          have hr2 : nodeReqFuel D stayNext ≤ f₂ := by
            cases stayNext with
            | stop _ => exact Nat.zero_le _
            | state s' =>
              simp only [ValidStep, ValidTransition] at hstep
              simp only [nodeReqFuel] at h2 ⊢
              omega
          exact ih hv' hr1 hr2
        | fail stayNext switches =>
          dsimp only
          rw [hout] at hstep
          have hv_stay : ValidNode D stayNext := validNode_of_validTransition hstep.1
          have hr1_stay : nodeReqFuel D stayNext ≤ f₁ := by
            cases stayNext with
            | stop _ => exact Nat.zero_le _
            | state s' =>
              simp only [ValidStep, ValidTransition] at hstep
              simp only [nodeReqFuel] at h1 ⊢
              omega
          have hr2_stay : nodeReqFuel D stayNext ≤ f₂ := by
            cases stayNext with
            | stop _ => exact Nat.zero_le _
            | state s' =>
              simp only [ValidStep, ValidTransition] at hstep
              simp only [nodeReqFuel] at h2 ⊢
              omega
          have hstay_eq := ih hv_stay hr1_stay hr2_stay
          have hmap_eq :
              switches.map (evalTrueAux g L oracle f₁) =
                switches.map (evalTrueAux g L oracle f₂) := by
            refine List.map_congr_left fun u hu => ?_
            have htr := hstep.2 u hu
            have hvu : ValidNode D u := validNode_of_validTransition htr
            have hru1 : nodeReqFuel D u ≤ f₁ := by
              cases u with
              | stop _ => exact Nat.zero_le _
              | state s' =>
                simp only [ValidTransition] at htr
                simp only [nodeReqFuel] at h1 ⊢
                omega
            have hru2 : nodeReqFuel D u ≤ f₂ := by
              cases u with
              | stop _ => exact Nat.zero_le _
              | state s' =>
                simp only [ValidTransition] at htr
                simp only [nodeReqFuel] at h2 ⊢
                omega
            exact ih hvu hru1 hru2
          rw [hstay_eq, hmap_eq]

/-- Exact fuel-free Bellman unfolding at a `stop` node. -/
@[simp] theorem evalTrue_stop (g : ℚ) (D L m : ℕ) (oracle : DecisionState → StepOutcome) :
    evalTrue g D L oracle (DecisionNode.stop m) = if L < m then 1 else 0 := by
  unfold evalTrue
  cases D <;> rfl

/-- Exact fuel-free Bellman unfolding at a `mark` state (`s.e < D`). -/
theorem evalTrue_state_mark {g : ℚ} {D L : ℕ} {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s)) {s : DecisionState} (hs : s.e < D)
    {stayNext : DecisionNode} (hout : oracle s = StepOutcome.mark stayNext) :
    evalTrue g D L oracle (DecisionNode.state s) = evalTrue g D L oracle stayNext := by
  have hD : 1 ≤ D := by omega
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  unfold evalTrue
  conv_lhs => simp only [evalTrueAux, hout]
  have htr : ValidTransition (d + 1) s 1 stayNext := by
    have hv := hvalid s hs
    simpa [ValidStep, hout] using hv
  refine evalTrueAux_congr_of_fuel hvalid (validNode_of_validTransition htr) ?_ ?_
  · cases stayNext with
    | stop _ => exact Nat.zero_le _
    | state s' =>
      simp only [ValidTransition] at htr
      simp only [nodeReqFuel]
      omega
  · cases stayNext with
    | stop _ => exact Nat.zero_le _
    | state s' =>
      simp only [nodeReqFuel]
      omega

/-- Exact fuel-free Bellman unfolding at a `fail` state (`s.e < D`). -/
theorem evalTrue_state_fail {g : ℚ} {D L : ℕ} {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s)) {s : DecisionState} (hs : s.e < D)
    {stayNext : DecisionNode} {switches : List DecisionNode}
    (hout : oracle s = StepOutcome.fail stayNext switches) :
    evalTrue g D L oracle (DecisionNode.state s) =
      (evalTrue g D L oracle stayNext +
        (g - 1) * maxRatList (switches.map (evalTrue g D L oracle))) / g := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  unfold evalTrue
  conv_lhs => simp only [evalTrueAux, hout]
  have hstep : ValidTransition (d + 1) s 0 stayNext ∧
      ∀ u ∈ switches, ValidTransition (d + 1) s 0 u := by
    have hv := hvalid s hs
    simpa [ValidStep, hout] using hv
  have hstay :
      evalTrueAux g L oracle d stayNext = evalTrueAux g L oracle (d + 1) stayNext := by
    refine evalTrueAux_congr_of_fuel hvalid (validNode_of_validTransition hstep.1) ?_ ?_
    · cases stayNext with
      | stop _ => exact Nat.zero_le _
      | state s' =>
        simp only [ValidTransition] at hstep
        simp only [nodeReqFuel]
        omega
    · cases stayNext with
      | stop _ => exact Nat.zero_le _
      | state s' =>
        simp only [nodeReqFuel]
        omega
  have hmap :
      switches.map (evalTrueAux g L oracle d) =
        switches.map (evalTrueAux g L oracle (d + 1)) := by
    refine List.map_congr_left fun u hu => ?_
    have htr := hstep.2 u hu
    refine evalTrueAux_congr_of_fuel hvalid (validNode_of_validTransition htr) ?_ ?_
    · cases u with
      | stop _ => exact Nat.zero_le _
      | state s' =>
        simp only [ValidTransition] at htr
        simp only [nodeReqFuel]
        omega
    · cases u with
      | stop _ => exact Nat.zero_le _
      | state s' =>
        simp only [nodeReqFuel]
        omega
  rw [hstay, hmap]

/-- One recorded step in the controller's observable history:
`(state, coinForcedSwitch, chosenNextNode)`. -/
abbrev HistoryEntry := DecisionState × Bool × DecisionNode

/-- A non-anticipating history-dependent controller policy (`W1726` §1: *"The controller may see
the prior history and the current result, but no future coins"*). -/
abbrev ControllerPolicy := List HistoryEntry → DecisionState → Option DecisionNode

/-- Fuel-indexed exact success probability (`marks > L` at normal stop) of an arbitrary
history-dependent controller policy `π`. An impossible or out-of-group change on a switch toss
loses (contributes `0`). -/
def policyProbAux (g : ℚ) (L : ℕ) (oracle : DecisionState → StepOutcome)
    (π : ControllerPolicy) : ℕ → List HistoryEntry → DecisionNode → ℚ
  | _, _, DecisionNode.stop m => if L < m then 1 else 0
  | 0, _, DecisionNode.state _ => 0
  | fuel + 1, hist, DecisionNode.state s =>
      match oracle s with
      | StepOutcome.mark stayNext =>
          policyProbAux g L oracle π fuel (hist ++ [(s, false, stayNext)]) stayNext
      | StepOutcome.fail stayNext switches =>
          let pStay := policyProbAux g L oracle π fuel (hist ++ [(s, false, stayNext)]) stayNext
          let pSwitch :=
            match π hist s with
            | some u =>
                if u ∈ switches then
                  policyProbAux g L oracle π fuel (hist ++ [(s, true, u)]) u
                else 0
            | none => 0
          (pStay + (g - 1) * pSwitch) / g

/-- Exact success probability of history-dependent policy `π` at deadline `D`. -/
def policyProb (g : ℚ) (D L : ℕ) (oracle : DecisionState → StepOutcome)
    (π : ControllerPolicy) (hist : List HistoryEntry) (node : DecisionNode) : ℚ :=
  policyProbAux g L oracle π D hist node

lemma policyProbAux_congr_of_fuel {g : ℚ} {D L : ℕ} {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s)) (π : ControllerPolicy) :
    ∀ {fuel₁ fuel₂ : ℕ} {hist : List HistoryEntry} {node : DecisionNode},
      ValidNode D node → nodeReqFuel D node ≤ fuel₁ → nodeReqFuel D node ≤ fuel₂ →
      policyProbAux g L oracle π fuel₁ hist node =
        policyProbAux g L oracle π fuel₂ hist node := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ hist node hv h1 _
    cases node with
    | stop m => cases fuel₂ <;> rfl
    | state s =>
      have : s.e < D := hv
      simp only [nodeReqFuel] at h1
      omega
  | succ f₁ ih =>
    intro fuel₂ hist node hv h1 h2
    cases node with
    | stop m => cases fuel₂ <;> rfl
    | state s =>
      have hsD : s.e < D := hv
      cases fuel₂ with
      | zero =>
        simp only [nodeReqFuel] at h2
        omega
      | succ f₂ =>
        have hstep := hvalid s hsD
        simp only [policyProbAux]
        cases hout : oracle s with
        | mark stayNext =>
          dsimp only
          rw [hout] at hstep
          refine ih (validNode_of_validTransition hstep) ?_ ?_
          · cases stayNext with
            | stop _ => exact Nat.zero_le _
            | state s' =>
              simp only [ValidStep, ValidTransition] at hstep
              simp only [nodeReqFuel] at h1 ⊢
              omega
          · cases stayNext with
            | stop _ => exact Nat.zero_le _
            | state s' =>
              simp only [ValidStep, ValidTransition] at hstep
              simp only [nodeReqFuel] at h2 ⊢
              omega
        | fail stayNext switches =>
          dsimp only
          rw [hout] at hstep
          have hstay :
              policyProbAux g L oracle π f₁ (hist ++ [(s, false, stayNext)]) stayNext =
                policyProbAux g L oracle π f₂ (hist ++ [(s, false, stayNext)]) stayNext := by
            refine ih (validNode_of_validTransition hstep.1) ?_ ?_
            · cases stayNext with
              | stop _ => exact Nat.zero_le _
              | state s' =>
                simp only [ValidStep, ValidTransition] at hstep
                simp only [nodeReqFuel] at h1 ⊢
                omega
            · cases stayNext with
              | stop _ => exact Nat.zero_le _
              | state s' =>
                simp only [ValidStep, ValidTransition] at hstep
                simp only [nodeReqFuel] at h2 ⊢
                omega
          have hsw :
              (match π hist s with
                | some u =>
                    if u ∈ switches then
                      policyProbAux g L oracle π f₁ (hist ++ [(s, true, u)]) u
                    else 0
                | none => 0) =
              (match π hist s with
                | some u =>
                    if u ∈ switches then
                      policyProbAux g L oracle π f₂ (hist ++ [(s, true, u)]) u
                    else 0
                | none => 0) := by
            cases hpick : π hist s with
            | none => rfl
            | some u =>
              simp only
              split_ifs with hu
              · have htr := hstep.2 u hu
                refine ih (validNode_of_validTransition htr) ?_ ?_
                · cases u with
                  | stop _ => exact Nat.zero_le _
                  | state s' =>
                    simp only [ValidTransition] at htr
                    simp only [nodeReqFuel] at h1 ⊢
                    omega
                · cases u with
                  | stop _ => exact Nat.zero_le _
                  | state s' =>
                    simp only [ValidTransition] at htr
                    simp only [nodeReqFuel] at h2 ⊢
                    omega
              · rfl
          rw [hstay, hsw]

/-- **Bellman Optimality Upper Bound (`W1726` §§1–2):**
For any `g > 1` and any history-dependent non-anticipating controller policy `π`,
`0 ≤ policyProb π ≤ evalTrue ≤ 1` at every valid node and after every prior history `hist`. -/
theorem policyProb_le_evalTrue_and_bounds {g : ℚ} (hg : 1 < g) {D L : ℕ}
    {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s))
    (π : ControllerPolicy) (hist : List HistoryEntry) (node : DecisionNode) :
    0 ≤ policyProb g D L oracle π hist node ∧
      policyProb g D L oracle π hist node ≤ evalTrue g D L oracle node ∧
      evalTrue g D L oracle node ≤ 1 := by
  unfold policyProb evalTrue
  have haux :
      ∀ fuel (h : List HistoryEntry) (nd : DecisionNode),
        0 ≤ policyProbAux g L oracle π fuel h nd ∧
          policyProbAux g L oracle π fuel h nd ≤ evalTrueAux g L oracle fuel nd ∧
          evalTrueAux g L oracle fuel nd ≤ 1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro h nd
      cases nd with
      | stop m =>
        simp only [policyProbAux, evalTrueAux]
        split_ifs <;> norm_num
      | state _ =>
        simp [policyProbAux, evalTrueAux]
    | succ f ih =>
      intro h nd
      cases nd with
      | stop m =>
        simp only [policyProbAux, evalTrueAux]
        split_ifs <;> norm_num
      | state s =>
        simp only [policyProbAux, evalTrueAux]
        cases hout : oracle s with
        | mark stayNext =>
          exact ih (h ++ [(s, false, stayNext)]) stayNext
        | fail stayNext switches =>
          have hg0 : (0 : ℚ) < g := by linarith
          have hg1 : (0 : ℚ) ≤ g - 1 := by linarith
          obtain ⟨hstay0, hstay_le, hstay1⟩ := ih (h ++ [(s, false, stayNext)]) stayNext
          have hsw_bounds :
              0 ≤ (match π h s with
                    | some u =>
                        if u ∈ switches then
                          policyProbAux g L oracle π f (h ++ [(s, true, u)]) u
                        else 0
                    | none => 0) ∧
                (match π h s with
                  | some u =>
                      if u ∈ switches then
                        policyProbAux g L oracle π f (h ++ [(s, true, u)]) u
                      else 0
                  | none => 0) ≤
                  maxRatList (switches.map (evalTrueAux g L oracle f)) := by
            cases π h s with
            | none =>
              exact ⟨le_rfl, maxRatList_nonneg _⟩
            | some u =>
              simp only
              split_ifs with hu
              · obtain ⟨hu0, hu_le, _⟩ := ih (h ++ [(s, true, u)]) u
                exact ⟨hu0, le_trans hu_le (le_maxRatList (List.mem_map_of_mem hu))⟩
              · exact ⟨le_rfl, maxRatList_nonneg _⟩
          have hmax1 : maxRatList (switches.map (evalTrueAux g L oracle f)) ≤ 1 := by
            refine maxRatList_le (by norm_num) ?_
            intro x hx
            rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
            exact (ih h u).2.2
          refine ⟨?_, ?_, ?_⟩
          · exact div_nonneg (add_nonneg hstay0 (mul_nonneg hg1 hsw_bounds.1)) (le_of_lt hg0)
          · exact div_le_div_of_nonneg_right
              (add_le_add hstay_le (mul_le_mul_of_nonneg_left hsw_bounds.2 hg1)) (le_of_lt hg0)
          · rw [div_le_iff₀ hg0]
            nlinarith
  let _ := hvalid
  exact haux D hist node

/-- Explicit argmax helper over a non-empty list of nodes. -/
def argmaxNode (f : DecisionNode → ℚ) : List DecisionNode → Option DecisionNode
  | [] => none
  | [u] => some u
  | u :: v :: rest =>
      match argmaxNode f (v :: rest) with
      | none => some u
      | some w => if f w ≤ f u then some u else some w

lemma argmaxNode_spec (f : DecisionNode → ℚ) (hnn : ∀ u, 0 ≤ f u) :
    ∀ {us : List DecisionNode} (_ : us ≠ []),
      ∃ w ∈ us, argmaxNode f us = some w ∧ f w = maxRatList (us.map f) := by
  intro us
  induction us with
  | nil => intro h; contradiction
  | cons u rest ih =>
    intro _
    cases rest with
    | nil =>
      refine ⟨u, List.mem_cons_self, rfl, ?_⟩
      simp [maxRatList, max_eq_left (hnn u)]
    | cons v tail =>
      obtain ⟨w, hw_mem, hw_eq, hfw⟩ := ih (List.cons_ne_nil v tail)
      simp only [argmaxNode, hw_eq]
      change ∃ x ∈ u :: v :: tail,
        (if f w ≤ f u then some u else some w) = some x ∧
          f x = max (f u) (maxRatList ((v :: tail).map f))
      rw [← hfw]
      by_cases hcmp : f w ≤ f u
      · rw [if_pos hcmp]
        exact ⟨u, List.mem_cons_self, rfl, (max_eq_left hcmp).symm⟩
      · rw [if_neg hcmp]
        have hlt : f u < f w := lt_of_not_ge hcmp
        exact ⟨w, List.mem_cons_of_mem _ hw_mem, rfl, (max_eq_right (le_of_lt hlt)).symm⟩

/-- Deterministic Markovian optimal switch table (`W1713` §1 / `W1726` §2: depends only on current
state `s`, ignoring prior history `hist`). -/
def optimalPolicy (g : ℚ) (D L : ℕ) (oracle : DecisionState → StepOutcome) : ControllerPolicy :=
  fun _ s =>
    match oracle s with
    | StepOutcome.mark _ => none
    | StepOutcome.fail _ switches => argmaxNode (evalTrue g D L oracle) switches

/-- **Bellman Optimality Attainment (`W1713` §1 / `W1726` §2):**
The deterministic Markovian switch table `optimalPolicy` attains `evalTrue` from every valid node
and every prior history. -/
theorem policyProb_optimalPolicy_eq_evalTrue {g : ℚ} (hg : 1 < g) {D L : ℕ}
    {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s)) :
    ∀ (hist : List HistoryEntry) (node : DecisionNode),
      ValidNode D node →
      policyProb g D L oracle (optimalPolicy g D L oracle) hist node =
        evalTrue g D L oracle node := by
  have hnn : ∀ u, 0 ≤ evalTrue g D L oracle u := fun u =>
    (policyProb_le_evalTrue_and_bounds hg hvalid (optimalPolicy g D L oracle) [] u).1.trans
      (policyProb_le_evalTrue_and_bounds hg hvalid (optimalPolicy g D L oracle) [] u).2.1
  have hfuel :
      ∀ fuel (hist : List HistoryEntry) (node : DecisionNode),
        ValidNode D node → nodeReqFuel D node ≤ fuel →
        policyProbAux g L oracle (optimalPolicy g D L oracle) fuel hist node =
          evalTrue g D L oracle node := by
    intro fuel
    induction fuel with
    | zero =>
      intro hist node hv hreq
      cases node with
      | stop m => simp [policyProbAux, evalTrue_stop]
      | state s =>
        have : s.e < D := hv
        simp only [nodeReqFuel] at hreq
        omega
    | succ f ih =>
      intro hist node hv hreq
      cases node with
      | stop m => simp [policyProbAux, evalTrue_stop]
      | state s =>
        have hs : s.e < D := hv
        have hstep := hvalid s hs
        cases hout : oracle s with
        | mark stayNext =>
          rw [hout] at hstep
          rw [evalTrue_state_mark hvalid hs hout]
          simp only [policyProbAux, hout]
          refine ih _ stayNext (validNode_of_validTransition hstep) ?_
          cases stayNext with
          | stop _ => exact Nat.zero_le _
          | state s' =>
            simp only [ValidStep, ValidTransition] at hstep
            simp only [nodeReqFuel] at hreq ⊢
            omega
        | fail stayNext switches =>
          rw [hout] at hstep
          rw [evalTrue_state_fail hvalid hs hout]
          simp only [policyProbAux, hout]
          have hstay :
              policyProbAux g L oracle (optimalPolicy g D L oracle) f
                (hist ++ [(s, false, stayNext)]) stayNext =
                evalTrue g D L oracle stayNext := by
            refine ih _ stayNext (validNode_of_validTransition hstep.1) ?_
            cases stayNext with
            | stop _ => exact Nat.zero_le _
            | state s' =>
              simp only [ValidStep, ValidTransition] at hstep
              simp only [nodeReqFuel] at hreq ⊢
              omega
          rw [hstay]
          have hopt : optimalPolicy g D L oracle hist s =
              argmaxNode (evalTrue g D L oracle) switches := by
            simp [optimalPolicy, hout]
          rw [hopt]
          cases switches with
          | nil =>
            simp [argmaxNode, maxRatList]
          | cons u₀ rest =>
            obtain ⟨w, hw_mem, hw_eq, hfw⟩ :=
              argmaxNode_spec (evalTrue g D L oracle) hnn (List.cons_ne_nil u₀ rest)
            rw [hw_eq]
            simp only
            rw [if_pos hw_mem]
            have htr := hstep.2 w hw_mem
            have hw_ih :
                policyProbAux g L oracle (optimalPolicy g D L oracle) f
                  (hist ++ [(s, true, w)]) w = evalTrue g D L oracle w := by
              refine ih _ w (validNode_of_validTransition htr) ?_
              cases w with
              | stop _ => exact Nat.zero_le _
              | state s' =>
                simp only [ValidTransition] at htr
                simp only [nodeReqFuel] at hreq ⊢
                omega
            rw [hw_ih, hfw]
  intro hist node hv
  unfold policyProb
  refine hfuel D hist node hv ?_
  cases node with
  | stop _ => exact Nat.zero_le _
  | state s =>
    simp only [nodeReqFuel]
    omega

/-- **Remaining-Budget Pruning Lemma (`W1726` §2 line 150):**
At most `D - s.e` further marks are possible from any state `s` (`s.e < D`), so whenever
`s.r + (D - s.e) ≤ L`, `evalTrue = 0` and every history-dependent policy `π` succeeds with
probability `0`. -/
theorem evalTrue_eq_zero_of_budget_le {g : ℚ} (hg : 1 < g) {D L : ℕ}
    {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s)) :
    ∀ {s : DecisionState}, s.e < D → s.r + (D - s.e) ≤ L →
      evalTrue g D L oracle (DecisionNode.state s) = 0 := by
  let _ := hg
  have haux :
      ∀ fuel {s : DecisionState}, s.e < D → D - s.e ≤ fuel → s.r + (D - s.e) ≤ L →
        evalTrue g D L oracle (DecisionNode.state s) = 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro s hs hfuel _
      omega
    | succ f ih =>
      intro s hs hfuel hbud
      have hstep := hvalid s hs
      cases hout : oracle s with
      | mark stayNext =>
        rw [hout] at hstep
        rw [evalTrue_state_mark hvalid hs hout]
        cases stayNext with
        | stop m =>
          simp only [ValidStep, ValidTransition] at hstep
          rw [evalTrue_stop, if_neg (by omega)]
        | state s' =>
          simp only [ValidStep, ValidTransition] at hstep
          exact ih hstep.2.1 (by omega) (by omega)
      | fail stayNext switches =>
        rw [hout] at hstep
        rw [evalTrue_state_fail hvalid hs hout]
        have hstay0 : evalTrue g D L oracle stayNext = 0 := by
          cases stayNext with
          | stop m =>
            simp only [ValidStep, ValidTransition] at hstep
            rw [evalTrue_stop, if_neg (by omega)]
          | state s' =>
            exact ih hstep.1.2.1 (by have := hstep.1.1; omega)
              (by have := hstep.1.1; have := hstep.1.2.1; have := hstep.1.2.2; omega)
        have hmax0 : maxRatList (switches.map (evalTrue g D L oracle)) = 0 := by
          refine le_antisymm (maxRatList_le le_rfl ?_) (maxRatList_nonneg _)
          intro x hx
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          have htr := hstep.2 u hu
          cases u with
          | stop m =>
            simp only [ValidTransition] at htr
            rw [evalTrue_stop, if_neg (by omega)]
          | state s' =>
            rw [ih htr.2.1 (by have := htr.1; omega)
              (by have := htr.1; have := htr.2.1; have := htr.2.2; omega)]
        rw [hstay0, hmax0]
        simp
  intro s hs hbud
  exact haux D hs (by omega) hbud

theorem policyProb_eq_zero_of_budget_le {g : ℚ} (hg : 1 < g) {D L : ℕ}
    {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s))
    (π : ControllerPolicy) (hist : List HistoryEntry) {s : DecisionState}
    (hs : s.e < D) (hbud : s.r + (D - s.e) ≤ L) :
    policyProb g D L oracle π hist (DecisionNode.state s) = 0 := by
  have hb := policyProb_le_evalTrue_and_bounds (L := L) hg hvalid π hist (DecisionNode.state s)
  have h0 := evalTrue_eq_zero_of_budget_le hg hvalid hs hbud
  linarith

/-- A legal chain of stay and permitted-nonmiddle-switch transitions terminating at a normal stop
with `m` marks (`W1726` §1). -/
inductive LegalChain (oracle : DecisionState → StepOutcome) : DecisionNode → ℕ → Prop where
  | stop (m : ℕ) : LegalChain oracle (DecisionNode.stop m) m
  | mark_stay {s : DecisionState} {stayNext : DecisionNode} {m : ℕ} :
      oracle s = StepOutcome.mark stayNext →
      LegalChain oracle stayNext m →
      LegalChain oracle (DecisionNode.state s) m
  | fail_stay {s : DecisionState} {stayNext : DecisionNode} {switches : List DecisionNode} {m : ℕ} :
      oracle s = StepOutcome.fail stayNext switches →
      LegalChain oracle stayNext m →
      LegalChain oracle (DecisionNode.state s) m
  | fail_switch {s : DecisionState} {stayNext : DecisionNode} {switches : List DecisionNode}
      {u : DecisionNode} {m : ℕ} :
      oracle s = StepOutcome.fail stayNext switches →
      u ∈ switches →
      LegalChain oracle u m →
      LegalChain oracle (DecisionNode.state s) m

/-- **Positive Value ↔ Existence of a Legal Winning Chain (`W1726` §1):**
*"At 112 one legal chain beats `b`, since `P > 0`."* For `g > 1`, `0 < evalTrue` holds at a valid
node if and only if at least one legal stay/switch chain reaches a normal stop with `> L` marks. -/
theorem evalTrue_pos_iff_exists_legalChain {g : ℚ} (hg : 1 < g) {D L : ℕ}
    {oracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (oracle s))
    {node : DecisionNode} (hv : ValidNode D node) :
    0 < evalTrue g D L oracle node ↔ ∃ m : ℕ, L < m ∧ LegalChain oracle node m := by
  have hnn : ∀ nd, 0 ≤ evalTrue g D L oracle nd := fun nd =>
    (policyProb_le_evalTrue_and_bounds hg hvalid (optimalPolicy g D L oracle) [] nd).1.trans
      (policyProb_le_evalTrue_and_bounds hg hvalid (optimalPolicy g D L oracle) [] nd).2.1
  constructor
  · have hfwd :
        ∀ fuel {nd : DecisionNode},
          ValidNode D nd → nodeReqFuel D nd ≤ fuel → 0 < evalTrue g D L oracle nd →
          ∃ m : ℕ, L < m ∧ LegalChain oracle nd m := by
      intro fuel
      induction fuel with
      | zero =>
        intro nd hv' hreq hpos
        cases nd with
        | stop m =>
          rw [evalTrue_stop] at hpos
          split_ifs at hpos with hLm
          · exact ⟨m, hLm, LegalChain.stop m⟩
          · norm_num at hpos
        | state s =>
          have : s.e < D := hv'
          simp only [nodeReqFuel] at hreq
          omega
      | succ f ih =>
        intro nd hv' hreq hpos
        cases nd with
        | stop m =>
          rw [evalTrue_stop] at hpos
          split_ifs at hpos with hLm
          · exact ⟨m, hLm, LegalChain.stop m⟩
          · norm_num at hpos
        | state s =>
          have hs : s.e < D := hv'
          have hstep := hvalid s hs
          cases hout : oracle s with
          | mark stayNext =>
            rw [hout] at hstep
            rw [evalTrue_state_mark hvalid hs hout] at hpos
            have hreq' : nodeReqFuel D stayNext ≤ f := by
              cases stayNext with
              | stop _ => exact Nat.zero_le _
              | state s' =>
                simp only [ValidStep, ValidTransition] at hstep
                simp only [nodeReqFuel] at hreq ⊢
                omega
            obtain ⟨m, hLm, hch⟩ := ih (validNode_of_validTransition hstep) hreq' hpos
            exact ⟨m, hLm, LegalChain.mark_stay hout hch⟩
          | fail stayNext switches =>
            rw [hout] at hstep
            rw [evalTrue_state_fail hvalid hs hout] at hpos
            have hg0 : (0 : ℚ) < g := by linarith
            have hsum_pos :
                0 < evalTrue g D L oracle stayNext +
                  (g - 1) * maxRatList (switches.map (evalTrue g D L oracle)) := by
              by_contra hle
              have hle' : evalTrue g D L oracle stayNext +
                  (g - 1) * maxRatList (switches.map (evalTrue g D L oracle)) ≤ 0 :=
                le_of_not_gt hle
              have : (evalTrue g D L oracle stayNext +
                  (g - 1) * maxRatList (switches.map (evalTrue g D L oracle))) / g ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg hle' (le_of_lt hg0)
              linarith
            by_cases hstay_pos : 0 < evalTrue g D L oracle stayNext
            · have hreq' : nodeReqFuel D stayNext ≤ f := by
                cases stayNext with
                | stop _ => exact Nat.zero_le _
                | state s' =>
                  simp only [ValidStep, ValidTransition] at hstep
                  simp only [nodeReqFuel] at hreq ⊢
                  omega
              obtain ⟨m, hLm, hch⟩ := ih (validNode_of_validTransition hstep.1) hreq' hstay_pos
              exact ⟨m, hLm, LegalChain.fail_stay hout hch⟩
            · have hstay_le : evalTrue g D L oracle stayNext ≤ 0 := le_of_not_gt hstay_pos
              have hmax_pos : 0 < maxRatList (switches.map (evalTrue g D L oracle)) := by
                nlinarith
              have hne : switches ≠ [] := by
                intro hnil
                rw [hnil] at hmax_pos
                simp [maxRatList] at hmax_pos
              obtain ⟨u, hu_mem, hfu⟩ :=
                exists_mem_eq_maxRatList hne (evalTrue g D L oracle) (fun u _ => hnn u)
              rw [← hfu] at hmax_pos
              have htr := hstep.2 u hu_mem
              have hreq_u : nodeReqFuel D u ≤ f := by
                cases u with
                | stop _ => exact Nat.zero_le _
                | state s' =>
                  simp only [ValidTransition] at htr
                  simp only [nodeReqFuel] at hreq ⊢
                  omega
              obtain ⟨m, hLm, hch⟩ := ih (validNode_of_validTransition htr) hreq_u hmax_pos
              exact ⟨m, hLm, LegalChain.fail_switch hout hu_mem hch⟩
    refine hfwd D hv ?_
    cases node with
    | stop _ => exact Nat.zero_le _
    | state s =>
      simp only [nodeReqFuel]
      omega
  · rintro ⟨m, hLm, hchain⟩
    induction hchain with
    | stop m' =>
      rw [evalTrue_stop, if_pos hLm]
      norm_num
    | @mark_stay s stayNext m' hout _ ih =>
      have hs : s.e < D := hv
      have htr : ValidTransition D s 1 stayNext := by
        have hstep := hvalid s hs
        simpa [ValidStep, hout] using hstep
      rw [evalTrue_state_mark hvalid hs hout]
      exact ih (validNode_of_validTransition htr) hLm
    | @fail_stay s stayNext switches m' hout _ ih =>
      have hs : s.e < D := hv
      have hstep : ValidTransition D s 0 stayNext ∧
          ∀ u ∈ switches, ValidTransition D s 0 u := by
        have hv0 := hvalid s hs
        simpa [ValidStep, hout] using hv0
      rw [evalTrue_state_fail hvalid hs hout]
      have hpos := ih (validNode_of_validTransition hstep.1) hLm
      have hmax_nn := maxRatList_nonneg (switches.map (evalTrue g D L oracle))
      have hg0 : (0 : ℚ) < g := by linarith
      have hg1 : (0 : ℚ) ≤ g - 1 := by linarith
      exact div_pos (add_pos_of_pos_of_nonneg hpos (mul_nonneg hg1 hmax_nn)) hg0
    | @fail_switch s stayNext switches u m' hout hu _ ih =>
      have hs : s.e < D := hv
      have hstep : ValidTransition D s 0 stayNext ∧
          ∀ w ∈ switches, ValidTransition D s 0 w := by
        have hv0 := hvalid s hs
        simpa [ValidStep, hout] using hv0
      rw [evalTrue_state_fail hvalid hs hout]
      have hu_pos := ih (validNode_of_validTransition (hstep.2 u hu)) hLm
      have hmax_ge : evalTrue g D L oracle u ≤
          maxRatList (switches.map (evalTrue g D L oracle)) :=
        le_maxRatList (List.mem_map_of_mem hu)
      have hstay_nn := hnn stayNext
      have hg0 : (0 : ℚ) < g := by linarith
      have hg1 : (0 : ℚ) < g - 1 := by linarith
      exact div_pos
        (add_pos_of_nonneg_of_pos hstay_nn (mul_pos hg1 (lt_of_lt_of_le hu_pos hmax_ge))) hg0

/-- A partial oracle (`partialOracle s = none` when a cell exceeds `cap`) is sound with respect
to `trueOracle` if every resolved `some out` equals `trueOracle s`. -/
def SoundPartialOracle (trueOracle : DecisionState → StepOutcome)
    (partialOracle : DecisionState → Option StepOutcome) : Prop :=
  ∀ s out, partialOracle s = some out → out = trueOracle s

/-- Fuel-indexed interval enclosure `(lo, hi)` matching `W1726` `best(L)` lines 148–158:
- normal stop `m`: `(1_{L < m}, 1_{L < m})`
- budget pruned `s.r + (D - s.e) ≤ L`: `(0, 0)`
- unresolved cell `partialOracle s = none`: `(0, 1)`
- `mark`: `stay`
- `fail`: `((stay.1 + (g - 1) * max_lo) / g, (stay.2 + (g - 1) * max_hi) / g)`. -/
def evalEnclosureAux (g : ℚ) (D L : ℕ) (partialOracle : DecisionState → Option StepOutcome) :
    ℕ → DecisionNode → ℚ × ℚ
  | _, DecisionNode.stop m =>
      let v : ℚ := if L < m then 1 else 0
      (v, v)
  | 0, DecisionNode.state _ => (0, 1)
  | fuel + 1, DecisionNode.state s =>
      if s.r + (D - s.e) ≤ L then
        (0, 0)
      else
        match partialOracle s with
        | none => (0, 1)
        | some (StepOutcome.mark stayNext) =>
            evalEnclosureAux g D L partialOracle fuel stayNext
        | some (StepOutcome.fail stayNext switches) =>
            let stay := evalEnclosureAux g D L partialOracle fuel stayNext
            let neighbors := switches.map (evalEnclosureAux g D L partialOracle fuel)
            ((stay.1 + (g - 1) * maxRatList (neighbors.map Prod.fst)) / g,
             (stay.2 + (g - 1) * maxRatList (neighbors.map Prod.snd)) / g)

/-- Rigorous `(lo, hi)` interval enclosure of `evalTrue` at deadline `D`. -/
def evalEnclosure (g : ℚ) (D L : ℕ) (partialOracle : DecisionState → Option StepOutcome)
    (node : DecisionNode) : ℚ × ℚ :=
  evalEnclosureAux g D L partialOracle D node

/-- **Rigorous `(0, 1)` Interval-Enclosure Soundness (`W1726` §2 lines 25, 148–158):**
Replacing any subset of unresolved cells (`partialOracle s = none`) by `(0, 1)` and pruning
`s.r + (D - s.e) ≤ L` to `(0, 0)` yields `0 ≤ lo ≤ evalTrue ≤ hi ≤ 1` at every valid node. -/
theorem evalEnclosure_sound {g : ℚ} (hg : 1 < g) {D L : ℕ}
    {trueOracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (trueOracle s))
    {partialOracle : DecisionState → Option StepOutcome}
    (hsound : SoundPartialOracle trueOracle partialOracle)
    {node : DecisionNode} (hv : ValidNode D node) :
    let res := evalEnclosure g D L partialOracle node
    0 ≤ res.1 ∧ res.1 ≤ evalTrue g D L trueOracle node ∧
      evalTrue g D L trueOracle node ≤ res.2 ∧ res.2 ≤ 1 := by
  have htrue_bounds : ∀ nd, 0 ≤ evalTrue g D L trueOracle nd ∧ evalTrue g D L trueOracle nd ≤ 1 :=
    fun nd =>
      ⟨(policyProb_le_evalTrue_and_bounds hg hvalid (optimalPolicy g D L trueOracle) [] nd).1.trans
        (policyProb_le_evalTrue_and_bounds hg hvalid (optimalPolicy g D L trueOracle) [] nd).2.1,
       (policyProb_le_evalTrue_and_bounds hg hvalid (optimalPolicy g D L trueOracle) [] nd).2.2⟩
  have haux :
      ∀ fuel {nd : DecisionNode},
        ValidNode D nd → nodeReqFuel D nd ≤ fuel →
        let res := evalEnclosureAux g D L partialOracle fuel nd
        0 ≤ res.1 ∧ res.1 ≤ evalTrue g D L trueOracle nd ∧
          evalTrue g D L trueOracle nd ≤ res.2 ∧ res.2 ≤ 1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro nd hv' hreq
      cases nd with
      | stop m =>
        simp only [evalEnclosureAux, evalTrue_stop]
        split_ifs <;> norm_num
      | state s =>
        have : s.e < D := hv'
        simp only [nodeReqFuel] at hreq
        omega
    | succ f ih =>
      intro nd hv' hreq
      cases nd with
      | stop m =>
        simp only [evalEnclosureAux, evalTrue_stop]
        split_ifs <;> norm_num
      | state s =>
        have hs : s.e < D := hv'
        simp only [evalEnclosureAux]
        split_ifs with hbud
        · have h0 := evalTrue_eq_zero_of_budget_le hg hvalid hs hbud
          rw [h0]
          norm_num
        · cases hpo : partialOracle s with
          | none =>
            obtain ⟨h0, h1⟩ := htrue_bounds (DecisionNode.state s)
            exact ⟨le_rfl, h0, h1, le_rfl⟩
          | some out =>
            have hout : trueOracle s = out := (hsound s out hpo).symm
            have hstep := hvalid s hs
            cases out with
            | mark stayNext =>
              dsimp only
              rw [hout] at hstep
              rw [evalTrue_state_mark hvalid hs hout]
              refine ih (validNode_of_validTransition hstep) ?_
              cases stayNext with
              | stop _ => exact Nat.zero_le _
              | state s' =>
                simp only [ValidStep, ValidTransition] at hstep
                simp only [nodeReqFuel] at hreq ⊢
                omega
            | fail stayNext switches =>
              dsimp only
              rw [hout] at hstep
              rw [evalTrue_state_fail hvalid hs hout]
              have hreq_stay : nodeReqFuel D stayNext ≤ f := by
                cases stayNext with
                | stop _ => exact Nat.zero_le _
                | state s' =>
                  simp only [ValidStep, ValidTransition] at hstep
                  simp only [nodeReqFuel] at hreq ⊢
                  omega
              obtain ⟨hstay0, hstay_lo, hstay_hi, hstay1⟩ :=
                ih (validNode_of_validTransition hstep.1) hreq_stay
              have hsw_ih :
                  ∀ u ∈ switches,
                    let r := evalEnclosureAux g D L partialOracle f u
                    0 ≤ r.1 ∧ r.1 ≤ evalTrue g D L trueOracle u ∧
                      evalTrue g D L trueOracle u ≤ r.2 ∧ r.2 ≤ 1 := by
                intro u hu
                have htr := hstep.2 u hu
                refine ih (validNode_of_validTransition htr) ?_
                cases u with
                | stop _ => exact Nat.zero_le _
                | state s' =>
                  simp only [ValidTransition] at htr
                  simp only [nodeReqFuel] at hreq ⊢
                  omega
              have hmap_fst :
                  (switches.map (evalEnclosureAux g D L partialOracle f)).map Prod.fst =
                    switches.map (fun u => (evalEnclosureAux g D L partialOracle f u).1) := by
                rw [List.map_map]
                rfl
              have hmap_snd :
                  (switches.map (evalEnclosureAux g D L partialOracle f)).map Prod.snd =
                    switches.map (fun u => (evalEnclosureAux g D L partialOracle f u).2) := by
                rw [List.map_map]
                rfl
              rw [hmap_fst, hmap_snd]
              have hmax_lo :
                  maxRatList (switches.map (fun u => (evalEnclosureAux g D L partialOracle f u).1)) ≤
                    maxRatList (switches.map (evalTrue g D L trueOracle)) :=
                maxRatList_map_mono switches fun u hu => (hsw_ih u hu).2.1
              have hmax_hi :
                  maxRatList (switches.map (evalTrue g D L trueOracle)) ≤
                    maxRatList (switches.map (fun u => (evalEnclosureAux g D L partialOracle f u).2)) :=
                maxRatList_map_mono switches fun u hu => (hsw_ih u hu).2.2.1
              have hmax_snd_le1 :
                  maxRatList (switches.map (fun u => (evalEnclosureAux g D L partialOracle f u).2)) ≤ 1 := by
                refine maxRatList_le (by norm_num) ?_
                intro x hx
                rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
                exact (hsw_ih u hu).2.2.2
              have hg0 : (0 : ℚ) < g := by linarith
              have hg1 : (0 : ℚ) ≤ g - 1 := by linarith
              refine ⟨?_, ?_, ?_, ?_⟩
              · exact div_nonneg (add_nonneg hstay0 (mul_nonneg hg1 (maxRatList_nonneg _)))
                  (le_of_lt hg0)
              · exact div_le_div_of_nonneg_right
                  (add_le_add hstay_lo (mul_le_mul_of_nonneg_left hmax_lo hg1)) (le_of_lt hg0)
              · exact div_le_div_of_nonneg_right
                  (add_le_add hstay_hi (mul_le_mul_of_nonneg_left hmax_hi hg1)) (le_of_lt hg0)
              · rw [div_le_iff₀ hg0]
                nlinarith
  unfold evalEnclosure
  refine haux D hv ?_
  cases node with
  | stop _ => exact Nat.zero_le _
  | state s =>
    simp only [nodeReqFuel]
    omega

/-- **Master Policy & Chain Sandwich from Interval Enclosure (`W1726` §§1–2):**
1. Every history-dependent non-anticipating controller policy `π` has success probability `≤ hi`.
2. If `0 < lo`, then a legal chain with `> L` marks exists AND `optimalPolicy` achieves `≥ lo`. -/
theorem enclosure_policy_and_chain_sandwich {g : ℚ} (hg : 1 < g) {D L : ℕ}
    {trueOracle : DecisionState → StepOutcome}
    (hvalid : ∀ s, s.e < D → ValidStep D s (trueOracle s))
    {partialOracle : DecisionState → Option StepOutcome}
    (hsound : SoundPartialOracle trueOracle partialOracle)
    {root : DecisionNode} (hroot : ValidNode D root) :
    let res := evalEnclosure g D L partialOracle root
    (∀ (π : ControllerPolicy) (hist : List HistoryEntry),
      policyProb g D L trueOracle π hist root ≤ res.2) ∧
    (0 < res.1 →
      (∃ m : ℕ, L < m ∧ LegalChain trueOracle root m) ∧
      ∃ π_opt : ControllerPolicy, ∀ hist : List HistoryEntry,
        res.1 ≤ policyProb g D L trueOracle π_opt hist root) := by
  obtain ⟨_, hlo, hhi, _⟩ := evalEnclosure_sound hg hvalid hsound hroot
  refine ⟨fun π hist => ?_, fun hpos => ⟨?_, ?_⟩⟩
  · exact le_trans (policyProb_le_evalTrue_and_bounds hg hvalid π hist root).2.1 hhi
  · exact (evalTrue_pos_iff_exists_legalChain hg hvalid hroot).mp (lt_of_lt_of_le hpos hlo)
  · refine ⟨optimalPolicy g D L trueOracle, fun hist => ?_⟩
    rw [policyProb_optimalPolicy_eq_evalTrue hg hvalid hist root hroot]
    exact hlo

/-- Pure-stay (`no_change`) deterministic mark count under complete `trueOracle`. -/
def evalTrueNoChangeAux (oracle : DecisionState → StepOutcome) : ℕ → DecisionNode → ℕ
  | _, DecisionNode.stop m => m
  | 0, DecisionNode.state s => s.r
  | fuel + 1, DecisionNode.state s =>
      match oracle s with
      | StepOutcome.mark stayNext => evalTrueNoChangeAux oracle fuel stayNext
      | StepOutcome.fail stayNext _ => evalTrueNoChangeAux oracle fuel stayNext

def evalTrueNoChange (D : ℕ) (oracle : DecisionState → StepOutcome) (node : DecisionNode) : ℕ :=
  evalTrueNoChangeAux oracle D node

/-- Pure-stay (`no_change`) evaluator under `partialOracle` (`W1726` lines 139–145): returns
`none` if an unresolved cell is encountered along the stay path, and `some m` otherwise. -/
def evalPartialNoChangeAux (partialOracle : DecisionState → Option StepOutcome) :
    ℕ → DecisionNode → Option ℕ
  | _, DecisionNode.stop m => some m
  | 0, DecisionNode.state _ => none
  | fuel + 1, DecisionNode.state s =>
      match partialOracle s with
      | none => none
      | some (StepOutcome.mark stayNext) => evalPartialNoChangeAux partialOracle fuel stayNext
      | some (StepOutcome.fail stayNext _) => evalPartialNoChangeAux partialOracle fuel stayNext

def evalPartialNoChange (D : ℕ) (partialOracle : DecisionState → Option StepOutcome)
    (node : DecisionNode) : Option ℕ :=
  evalPartialNoChangeAux partialOracle D node

/-- **Exactness of `no_change` When No Unresolved Cells Are Visited (`W1726` §2 line 25):**
If `evalPartialNoChange` returns `some m`, the true complete stay path stops with `m` marks
and forms a legal chain `LegalChain trueOracle node m`. -/
theorem evalPartialNoChange_sound {D : ℕ}
    {trueOracle : DecisionState → StepOutcome}
    {partialOracle : DecisionState → Option StepOutcome}
    (hsound : SoundPartialOracle trueOracle partialOracle)
    {node : DecisionNode} {m : ℕ}
    (hres : evalPartialNoChange D partialOracle node = some m) :
    evalTrueNoChange D trueOracle node = m ∧ LegalChain trueOracle node m := by
  unfold evalPartialNoChange at hres
  unfold evalTrueNoChange
  have haux :
      ∀ fuel nd,
        evalPartialNoChangeAux partialOracle fuel nd = some m →
        evalTrueNoChangeAux trueOracle fuel nd = m ∧ LegalChain trueOracle nd m := by
    intro fuel
    induction fuel with
    | zero =>
      intro nd h
      cases nd with
      | stop m' =>
        simp only [evalPartialNoChangeAux, Option.some.injEq] at h
        subst h
        exact ⟨rfl, LegalChain.stop _⟩
      | state _ =>
        simp [evalPartialNoChangeAux] at h
    | succ f ih =>
      intro nd h
      cases nd with
      | stop m' =>
        simp only [evalPartialNoChangeAux, Option.some.injEq] at h
        subst h
        exact ⟨rfl, LegalChain.stop _⟩
      | state s =>
        simp only [evalPartialNoChangeAux] at h
        cases hpo : partialOracle s with
        | none =>
          rw [hpo] at h
          simp at h
        | some out =>
          rw [hpo] at h
          have hout : trueOracle s = out := (hsound s out hpo).symm
          cases out with
          | mark stayNext =>
            obtain ⟨heq, hch⟩ := ih stayNext h
            simp only [evalTrueNoChangeAux, hout]
            exact ⟨heq, LegalChain.mark_stay hout hch⟩
          | fail stayNext switches =>
            obtain ⟨heq, hch⟩ := ih stayNext h
            simp only [evalTrueNoChangeAux, hout]
            exact ⟨heq, LegalChain.fail_stay hout hch⟩
  exact haux D node hres


/-! ## §2. Complete-Cell Candidate Interval Bound (`W1726` §2 Eq. (20)) -/

@[simp] lemma oddCount_zero (u : ℕ) : Collatz.Cycles.oddCount u 0 = 0 := by
  simp [Collatz.Cycles.oddCount]

lemma oddCount_succ (u n : ℕ) :
    Collatz.Cycles.oddCount u (n + 1) =
      Collatz.Cycles.oddCount u n + Collatz.T₁^[n] u % 2 := by
  simp [Collatz.Cycles.oddCount, Finset.sum_range_succ]

lemma oddCount_succ_left (u n : ℕ) :
    Collatz.Cycles.oddCount u (n + 1) =
      u % 2 + Collatz.Cycles.oddCount (Collatz.T₁ u) n := by
  unfold Collatz.Cycles.oddCount
  rw [Finset.sum_range_succ']
  have hsum :
      (∑ i ∈ Finset.range n, Collatz.T₁^[i + 1] u % 2) =
        ∑ i ∈ Finset.range n, Collatz.T₁^[i] (Collatz.T₁ u) % 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply]
  rw [hsum]
  simp [add_comm]

lemma oddCount_add (u a b : ℕ) :
    Collatz.Cycles.oddCount u (a + b) =
      Collatz.Cycles.oddCount u a + Collatz.Cycles.oddCount (Collatz.T₁^[a] u) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount_succ, ih, oddCount_succ, Nat.add_assoc,
      ← Function.iterate_add_apply, Nat.add_comm b a]

theorem oddCount_le_steps (u n : ℕ) : Collatz.Cycles.oddCount u n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddCount_succ]
    have hmod : Collatz.T₁^[n] u % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega

lemma two_mul_T₁_even {z : ℕ} (hz : z % 2 = 0) : 2 * Collatz.T₁ z = z := by
  unfold Collatz.T₁
  rw [if_pos hz]
  omega

lemma two_mul_T₁_odd {z : ℕ} (hz : z % 2 = 1) : 2 * Collatz.T₁ z = 3 * z + 1 := by
  unfold Collatz.T₁
  rw [if_neg (by omega)]
  omega

/-- **Complete-Cell Upper Bound (`3 ^ h * u ≤ 2 ^ n * y`, `W1726` §2 Eq. (20)):**
Along any `n`-step `Collatz.T₁` trajectory from `u` with endpoint `y = T₁^[n] u` and odd count
`h = oddCount u n`, `3 ^ h * u ≤ 2 ^ n * y`. -/
theorem three_pow_oddCount_mul_le_two_pow_mul (u n : ℕ) :
    3 ^ Collatz.Cycles.oddCount u n * u ≤ 2 ^ n * Collatz.T₁^[n] u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddCount_succ, Function.iterate_succ_apply']
    set z := Collatz.T₁^[n] u
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · rw [hz, Nat.add_zero, pow_succ, Nat.mul_assoc, two_mul_T₁_even hz]
      exact ih
    · rw [hz, pow_succ, pow_succ, Nat.mul_assoc (2 ^ n), two_mul_T₁_odd hz]
      calc
        3 ^ Collatz.Cycles.oddCount u n * 3 * u
            = 3 * (3 ^ Collatz.Cycles.oddCount u n * u) := by ring
        _ ≤ 3 * (2 ^ n * z) := Nat.mul_le_mul_left 3 ih
        _ ≤ 2 ^ n * (3 * z + 1) := by nlinarith [ Nat.one_le_two_pow (n := n) ]

/-- Strict upper bound whenever at least one odd step occurs (`1 ≤ oddCount u n`). -/
theorem three_pow_oddCount_mul_lt_two_pow_mul {u n : ℕ}
    (hpos : 1 ≤ Collatz.Cycles.oddCount u n) :
    3 ^ Collatz.Cycles.oddCount u n * u < 2 ^ n * Collatz.T₁^[n] u := by
  induction n with
  | zero =>
    simp at hpos
  | succ n ih =>
    rw [oddCount_succ] at hpos ⊢
    rw [Function.iterate_succ_apply']
    set z := Collatz.T₁^[n] u
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · rw [hz, Nat.add_zero] at hpos ⊢
      rw [pow_succ, Nat.mul_assoc, two_mul_T₁_even hz]
      exact ih hpos
    · rw [hz, pow_succ, pow_succ, Nat.mul_assoc (2 ^ n), two_mul_T₁_odd hz]
      have hle := three_pow_oddCount_mul_le_two_pow_mul u n
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith

/-- **Sharper Odd-Count Complete-Cell Lower Bound (`(2^n * y) * (3*M - h) ≤ 3*M * 3^h * u`):**
For any floor `M` and trajectory `u` with `∀ i < n, M ≤ T₁^[i] u` and `oddCount u n ≤ 3 * M`,
multiplying the exact odd-step corrections `2 * T₁ z = 3 * z + 1 ≤ 3 * z * (1 + 1 / (3 * M))`
telescopes cleanly in pure integer arithmetic to `(2 ^ n * y) * (3 * M - h) ≤ 3 * M * 3 ^ h * u`. -/
theorem two_pow_mul_three_mul_sub_oddCount_le {M u n : ℕ}
    (hfloor : ∀ i < n, M ≤ Collatz.T₁^[i] u)
    (hh : Collatz.Cycles.oddCount u n ≤ 3 * M) :
    (2 ^ n * Collatz.T₁^[n] u) * (3 * M - Collatz.Cycles.oddCount u n) ≤
      3 * M * 3 ^ Collatz.Cycles.oddCount u n * u := by
  induction n with
  | zero =>
    simp
    ring_nf
    exact le_rfl
  | succ n ih =>
    rw [oddCount_succ] at hh ⊢
    rw [Function.iterate_succ_apply']
    set z := Collatz.T₁^[n] u
    set h := Collatz.Cycles.oddCount u n
    have hfloor_prev : ∀ i < n, M ≤ Collatz.T₁^[i] u := fun i hi => hfloor i (Nat.lt_succ_of_lt hi)
    have hzM : M ≤ z := hfloor n (Nat.lt_succ_self n)
    have hh_le : h ≤ 3 * M := by omega
    have hprev := ih hfloor_prev hh_le
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · rw [hz, Nat.add_zero, pow_succ, Nat.mul_assoc (2 ^ n), two_mul_T₁_even hz]
      exact hprev
    · rw [hz, pow_succ (2 : ℕ) n, Nat.mul_assoc (2 ^ n), two_mul_T₁_odd hz, pow_succ (3 : ℕ) h]
      set A := 3 * M - (h + 1)
      have hsub : 3 * M - h = A + 1 := by omega
      have hAz : A ≤ 3 * z := by omega
      have hstep_ineq : (3 * z + 1) * A ≤ 3 * z * (A + 1) := by
        nlinarith
      calc
        (2 ^ n * (3 * z + 1)) * A
            = 2 ^ n * ((3 * z + 1) * A) := by ring
        _ ≤ 2 ^ n * (3 * z * (A + 1)) := Nat.mul_le_mul_left (2 ^ n) hstep_ineq
        _ = 3 * ((2 ^ n * z) * (3 * M - h)) := by
            rw [hsub]
            ring
        _ ≤ 3 * (3 * M * 3 ^ h * u) := Nat.mul_le_mul_left 3 hprev
        _ = 3 * M * (3 ^ h * 3) * u := by ring

/-- **Step-Count Complete-Cell Lower Bound (`(2^n * y) * (3*M - n) ≤ 3*M * 3^h * u`,
`W1726` §2 Eq. (20)):**
Immediate corollary of `two_pow_mul_three_mul_sub_oddCount_le` using `oddCount u n ≤ n`. -/
theorem two_pow_mul_three_mul_sub_steps_le {M u n : ℕ}
    (hfloor : ∀ i < n, M ≤ Collatz.T₁^[i] u) (hn : n ≤ 3 * M) :
    (2 ^ n * Collatz.T₁^[n] u) * (3 * M - n) ≤
      3 * M * 3 ^ Collatz.Cycles.oddCount u n * u := by
  have hh_le_n : Collatz.Cycles.oddCount u n ≤ n := oddCount_le_steps u n
  have hsub : 3 * M - n ≤ 3 * M - Collatz.Cycles.oddCount u n := Nat.sub_le_sub_left hh_le_n (3 * M)
  exact le_trans (Nat.mul_le_mul_left _ hsub)
    (two_pow_mul_three_mul_sub_oddCount_le hfloor (le_trans hh_le_n hn))

/-- **Exact Rational Display Form of `W1726` §2 Eq. (20):**
`V * (1 - n / (3 * M)) ≤ u ≤ min(R, V)` where `V = 2 ^ n * y / 3 ^ h` in `ℚ`. -/
theorem cell_candidate_rat_enclosure {M R u n : ℕ} (hM : 1 ≤ M) (huR : u ≤ R)
    (hfloor : ∀ i < n, M ≤ Collatz.T₁^[i] u) (hn : n ≤ 3 * M) :
    let y := Collatz.T₁^[n] u
    let h := Collatz.Cycles.oddCount u n
    let V : ℚ := ((2 : ℚ) ^ n * (y : ℚ)) / (3 : ℚ) ^ h
    V * (1 - (n : ℚ) / (3 * (M : ℚ))) ≤ (u : ℚ) ∧ (u : ℚ) ≤ min (R : ℚ) V := by
  intro y h V
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have h3h_pos : (0 : ℚ) < (3 : ℚ) ^ h := by positivity
  have hden_pos : (0 : ℚ) < 3 * (M : ℚ) * (3 : ℚ) ^ h := by positivity
  have hlo_nat := two_pow_mul_three_mul_sub_steps_le hfloor hn
  have hhi_nat := three_pow_oddCount_mul_le_two_pow_mul u n
  have hlo_q :
      ((2 : ℚ) ^ n * (y : ℚ)) * (3 * (M : ℚ) - (n : ℚ)) ≤
        3 * (M : ℚ) * (3 : ℚ) ^ h * (u : ℚ) := by
    have hcast : (((2 ^ n * y) * (3 * M - n) : ℕ) : ℚ) ≤
        ((3 * M * 3 ^ h * u : ℕ) : ℚ) := by exact_mod_cast hlo_nat
    simpa [Nat.cast_sub hn, y, h, mul_assoc] using hcast
  have hhi_q : (3 : ℚ) ^ h * (u : ℚ) ≤ (2 : ℚ) ^ n * (y : ℚ) := by
    exact_mod_cast hhi_nat
  constructor
  · have h3M_ne : (3 * (M : ℚ)) ≠ 0 := by positivity
    have h3h_ne : ((3 : ℚ) ^ h) ≠ 0 := by positivity
    have hrewrite :
        V * (1 - (n : ℚ) / (3 * (M : ℚ))) =
          (((2 : ℚ) ^ n * (y : ℚ)) * (3 * (M : ℚ) - (n : ℚ))) /
            (3 * (M : ℚ) * (3 : ℚ) ^ h) := by
      dsimp [V]
      field_simp
    rw [hrewrite, div_le_iff₀ hden_pos]
    linarith
  · refine le_min (by exact_mod_cast huR) ?_
    dsimp [V]
    rw [le_div_iff₀ h3h_pos]
    linarith

/-- Integer lower bound `lo` of `W1726` `cell(e, k)` (line 77):
`((2^n * y) * (3*M - n) + 3*M * 3^h - 1) / (3*M * 3^h)`. -/
def cellLo (M y n h : ℕ) : ℕ :=
  ((2 ^ n * y) * (3 * M - n) + 3 * M * 3 ^ h - 1) / (3 * M * 3 ^ h)

/-- Integer upper bound `hi` of `W1726` `cell(e, k)` (line 78):
`min R ((2^n * y) / 3^h)`. -/
def cellHi (R y n h : ℕ) : ℕ :=
  min R ((2 ^ n * y) / 3 ^ h)

/-- **Integer Ceiling/Floor Completeness of `[cellLo, cellHi]` (`W1726` §2 lines 77–85):**
Every start `u ≤ R` surviving `n ≤ 3 * M` steps at or above `M ≥ 1` with endpoint `y = T₁^[n] u`
and odd count `h = oddCount u n` satisfies `cellLo M y n h ≤ u ∧ u ≤ cellHi R y n h`. -/
theorem cellLo_le_and_le_cellHi {M R u n y h : ℕ} (hM : 1 ≤ M) (huR : u ≤ R)
    (hfloor : ∀ i < n, M ≤ Collatz.T₁^[i] u) (hn : n ≤ 3 * M)
    (hy : Collatz.T₁^[n] u = y) (hh : Collatz.Cycles.oddCount u n = h) :
    cellLo M y n h ≤ u ∧ u ≤ cellHi R y n h := by
  subst hy
  subst hh
  set D_den := 3 * M * 3 ^ Collatz.Cycles.oddCount u n
  have h3h_pos : 0 < 3 ^ Collatz.Cycles.oddCount u n := Nat.pos_of_ne_zero (by positivity)
  have hD_pos : 0 < D_den := by
    dsimp [D_den]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hM) h3h_pos
  constructor
  · unfold cellLo
    have hlo := two_pow_mul_three_mul_sub_steps_le hfloor hn
    have hnum :
        (2 ^ n * Collatz.T₁^[n] u) * (3 * M - n) + D_den - 1 ≤ D_den * u + (D_den - 1) := by
      have : (2 ^ n * Collatz.T₁^[n] u) * (3 * M - n) ≤ D_den * u := by
        simpa [D_den] using hlo
      omega
    calc
      ((2 ^ n * Collatz.T₁^[n] u) * (3 * M - n) + D_den - 1) / D_den
          ≤ (D_den * u + (D_den - 1)) / D_den := Nat.div_le_div_right hnum
      _ = u + (D_den - 1) / D_den := Nat.mul_add_div hD_pos u (D_den - 1)
      _ = u := by
          rw [Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), Nat.add_zero]
  · unfold cellHi
    refine le_min huR ?_
    have hhi := three_pow_oddCount_mul_le_two_pow_mul u n
    exact (Nat.le_div_iff_mul_le h3h_pos).mpr (by simpa [Nat.mul_comm] using hhi)


/-! ## §3. 10-Step `1024 * q + r` Affine Lookup Identity & Multi-Chunk Filter Soundness -/

/-- General `2 ^ s`-chunk parity, odd-count, and affine-image theorem:
writing `u = 2 ^ s * q + r` (for ANY `q, r : ℕ`), the first `s` parities under `Collatz.T₁`
depend only on `r`, leaving `oddCount` equal to `oddCount r s` and shifting `T₁^[s]` by
`3 ^ (oddCount r s) * q`. -/
theorem two_pow_chunk_iterate_and_oddCount (s : ℕ) :
    ∀ (q r : ℕ),
      (∀ i < s, Collatz.T₁^[i] (2 ^ s * q + r) % 2 = Collatz.T₁^[i] r % 2) ∧
      Collatz.Cycles.oddCount (2 ^ s * q + r) s = Collatz.Cycles.oddCount r s ∧
      Collatz.T₁^[s] (2 ^ s * q + r) =
        3 ^ Collatz.Cycles.oddCount r s * q + Collatz.T₁^[s] r := by
  induction s with
  | zero =>
    intro q r
    refine ⟨fun i hi => by omega, by simp, by simp⟩
  | succ s ih =>
    intro q r
    have hsplit : 2 ^ (s + 1) * q + r = 2 * (2 ^ s * q) + r := by
      rw [pow_succ']
      ring
    have hpar0 : (2 ^ (s + 1) * q + r) % 2 = r % 2 := by
      rw [hsplit]
      omega
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · have hT1 : Collatz.T₁ (2 ^ (s + 1) * q + r) = 2 ^ s * q + Collatz.T₁ r := by
        unfold Collatz.T₁
        rw [if_pos (by rw [hpar0]; exact hr), if_pos hr, hsplit]
        omega
      obtain ⟨hpar_ih, hodd_ih, hit_ih⟩ := ih q (Collatz.T₁ r)
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hpar0
        | succ i' =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT1]
          exact hpar_ih i' (Nat.lt_of_succ_lt_succ hi)
      · rw [oddCount_succ_left, oddCount_succ_left, hpar0, hT1, hodd_ih]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT1, hit_ih,
          oddCount_succ_left, hr, Nat.zero_add]
    · have hT1 : Collatz.T₁ (2 ^ (s + 1) * q + r) = 2 ^ s * (3 * q) + Collatz.T₁ r := by
        have hmul3 : 3 * (2 * (2 ^ s * q) + r) + 1 = 2 * (2 ^ s * (3 * q)) + (3 * r + 1) := by ring
        unfold Collatz.T₁
        rw [if_neg (by rw [hpar0]; omega), if_neg (by omega), hsplit, hmul3]
        omega
      obtain ⟨hpar_ih, hodd_ih, hit_ih⟩ := ih (3 * q) (Collatz.T₁ r)
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hpar0
        | succ i' =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT1]
          exact hpar_ih i' (Nat.lt_of_succ_lt_succ hi)
      · rw [oddCount_succ_left, oddCount_succ_left, hpar0, hT1, hodd_ih]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT1, hit_ih,
          oddCount_succ_left, hr]
        have hpow : 3 ^ (1 + Collatz.Cycles.oddCount (Collatz.T₁ r) s) * q =
            3 ^ Collatz.Cycles.oddCount (Collatz.T₁ r) s * (3 * q) := by
          rw [Nat.add_comm 1, pow_succ]
          ring
        rw [hpow]

/-- **10-Step `1024 * q + r` Affine Lookup Identity (`W1726` §2 lines 23–24, 47–53):**
Writing `u = 1024 * q + r` leaves the first 10 parities and odd count equal to those of `r`,
and satisfies `T₁^[10] (1024 * q + r) = 3 ^ (oddCount r 10) * q + T₁^[10] r`. -/
theorem ten_step_affine_lookup_identity (q r : ℕ) :
    (∀ i < 10, Collatz.T₁^[i] (1024 * q + r) % 2 = Collatz.T₁^[i] r % 2) ∧
      Collatz.Cycles.oddCount (1024 * q + r) 10 = Collatz.Cycles.oddCount r 10 ∧
      Collatz.T₁^[10] (1024 * q + r) =
        3 ^ Collatz.Cycles.oddCount r 10 * q + Collatz.T₁^[10] r := by
  have h1024 : (2 : ℕ) ^ 10 = 1024 := by decide
  simpa [h1024] using two_pow_chunk_iterate_and_oddCount 10 q r

/-- `W1726`'s 10-step table entry `chunk(r) = (T₁^[10] r, oddCount r 10, 3 ^ oddCount r 10)`
for `r < 1024` (lines 47–53). -/
def chunk10Entry (r : ℕ) : ℕ × ℕ × ℕ :=
  let odd := Collatz.Cycles.oddCount r 10
  (Collatz.T₁^[10] r, odd, 3 ^ odd)

/-- One 10-step table lookup transition `(z, c) ↦ (power * (z / 1024) + low, c + odd)`
(`W1726` lines 89–91). -/
def tenStepTableAdvance (z c : ℕ) : ℕ × ℕ :=
  let entry := chunk10Entry (z % 1024)
  (entry.2.2 * (z / 1024) + entry.1, c + entry.2.1)

theorem tenStepTableAdvance_eq (z c : ℕ) :
    tenStepTableAdvance z c = (Collatz.T₁^[10] z, c + Collatz.Cycles.oddCount z 10) := by
  unfold tenStepTableAdvance chunk10Entry
  dsimp only
  have hz : 1024 * (z / 1024) + z % 1024 = z := Nat.div_add_mod z 1024
  obtain ⟨_, hodd, hit⟩ := ten_step_affine_lookup_identity (z / 1024) (z % 1024)
  rw [hz] at hodd hit
  rw [← hit, ← hodd]

/-- Multi-chunk 10-step lookup filter (`n / 10` table lookups followed by `n % 10` single `T₁`
steps, matching `W1726` lines 86–95). -/
def fastTenStepIter : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, z, c => (z, c)
  | k + 1, z, c =>
      let p := tenStepTableAdvance z c
      fastTenStepIter k p.1 p.2

def singleStepIter : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, z, c => (z, c)
  | k + 1, z, c => singleStepIter k (Collatz.T₁ z) (c + z % 2)

def fastTenStepFilter (u n : ℕ) : ℕ × ℕ :=
  let p := fastTenStepIter (n / 10) u 0
  singleStepIter (n % 10) p.1 p.2

lemma fastTenStepIter_eq (k z c : ℕ) :
    fastTenStepIter k z c =
      (Collatz.T₁^[10 * k] z, c + Collatz.Cycles.oddCount z (10 * k)) := by
  induction k generalizing z c with
  | zero => simp [fastTenStepIter]
  | succ k ih =>
    simp only [fastTenStepIter, tenStepTableAdvance_eq, ih]
    refine Prod.ext ?_ ?_
    · rw [Nat.mul_succ, Function.iterate_add_apply]
    · rw [Nat.mul_succ, Nat.add_comm (10 * k) 10, oddCount_add, ← Nat.add_assoc]

lemma singleStepIter_eq (k z c : ℕ) :
    singleStepIter k z c = (Collatz.T₁^[k] z, c + Collatz.Cycles.oddCount z k) := by
  induction k generalizing z c with
  | zero => simp [singleStepIter]
  | succ k ih =>
    simp only [singleStepIter, ih]
    refine Prod.ext ?_ ?_
    · rw [Function.iterate_succ_apply]
    · rw [oddCount_succ_left, Nat.add_assoc]

/-- **Exactness of the 10-Step Multi-Chunk Lookup (`W1726` §2 lines 23–24, 86–95):**
`fastTenStepFilter u n` computes `(T₁^[n] u, oddCount u n)` identically for every `u, n : ℕ`. -/
theorem fastTenStepFilter_eq (u n : ℕ) :
    fastTenStepFilter u n = (Collatz.T₁^[n] u, Collatz.Cycles.oddCount u n) := by
  unfold fastTenStepFilter
  rw [fastTenStepIter_eq, singleStepIter_eq, Nat.zero_add]
  have hn : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
  refine Prod.ext ?_ ?_
  · rw [← Function.iterate_add_apply, Nat.add_comm (n % 10), hn]
  · rw [← oddCount_add, hn]

/-- **Soundness of the 10-Step Filter (`W1726` §2 line 95: `if z != y or c != h: continue`):**
Any candidate `u` rejected by `fastTenStepFilter` genuinely fails to reach `(y, h)` in `n` steps. -/
theorem fastTenStepFilter_reject_sound {u n y h : ℕ}
    (hrej : (fastTenStepFilter u n).1 ≠ y ∨ (fastTenStepFilter u n).2 ≠ h) :
    ¬ (Collatz.T₁^[n] u = y ∧ Collatz.Cycles.oddCount u n = h) := by
  rw [fastTenStepFilter_eq] at hrej
  rintro ⟨rfl, rfl⟩
  rcases hrej with h1 | h2 <;> contradiction


/-! ## §4. Prefix-Group Continuation Stability, `local` Termination, & `W1666` `Nat.sqrt` Grid Rule -/

/-- Trajectory site-and-odd-count signature `(T₁^[i] u, oddCount u i)` tracked by `cur` in
`W1726` `local(e, k, v)` (lines 114–122). -/
def trajSignature (u i : ℕ) : ℕ × ℕ :=
  (Collatz.T₁^[i] u, Collatz.Cycles.oddCount u i)

/-- One-step continuation of signature agreement: if `u` and `v` agree in site and odd count
at age `i`, they agree at age `i + 1`. -/
theorem trajSignature_succ_congr {u v i : ℕ} (h : trajSignature u i = trajSignature v i) :
    trajSignature u (i + 1) = trajSignature v (i + 1) := by
  unfold trajSignature at h ⊢
  obtain ⟨hz, hc⟩ := Prod.mk.inj h
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oddCount_succ, oddCount_succ,
    hz, hc]

/-- Multi-step continuation of signature agreement for all `j ≥ i`. -/
theorem trajSignature_congr_of_le {u v i j : ℕ} (hij : i ≤ j)
    (h : trajSignature u i = trajSignature v i) :
    trajSignature u j = trajSignature v j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact trajSignature_succ_congr ih

/-- The prefix group `targets = {u ∈ C : cur_i(u) = cur_i(v)}` at age `i` inside cell `C`. -/
def prefixGroup (C : Finset ℕ) (v i : ℕ) : Finset ℕ :=
  C.filter fun u => trajSignature u i = trajSignature v i

/-- Prefix groups grow monotonically with age `i ≤ j` (`W1713` §2: assigned groups are nested
or disjoint because agreement continues with its count). -/
theorem prefixGroup_mono (C : Finset ℕ) (v : ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefixGroup C v i ⊆ prefixGroup C v j := by
  intro u hu
  simp only [prefixGroup, Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, trajSignature_congr_of_le hij hu.2⟩

/-- **Full-Cell Stabilization (`W1726` §2 line 24):**
*"Once the prefix group equals the full cell it stays equal."* -/
theorem prefixGroup_stabilizes_of_eq_cell {C : Finset ℕ} {v i : ℕ}
    (heq : prefixGroup C v i = C) {j : ℕ} (hij : i ≤ j) :
    prefixGroup C v j = C := by
  refine Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
  calc
    C = prefixGroup C v i := heq.symm
    _ ⊆ prefixGroup C v j := prefixGroup_mono C v hij

/-- Disjointness or containment of prefix groups at ages `i ≤ j`: if `prefixGroup C v₁ i` and
`prefixGroup C v₂ j` intersect, then `prefixGroup C v₁ i ⊆ prefixGroup C v₂ j`. -/
theorem prefixGroup_nested_of_inter {C : Finset ℕ} {v₁ v₂ i j : ℕ} (hij : i ≤ j)
    {w : ℕ} (hw1 : w ∈ prefixGroup C v₁ i) (hw2 : w ∈ prefixGroup C v₂ j) :
    prefixGroup C v₁ i ⊆ prefixGroup C v₂ j := by
  intro u hu
  simp only [prefixGroup, Finset.mem_filter] at hw1 hw2 hu ⊢
  have huw_j : trajSignature u j = trajSignature w j :=
    trajSignature_congr_of_le hij (hu.2.trans hw1.2.symm)
  exact ⟨hu.1, huw_j.trans hw2.2⟩

/-- **Guaranteed Full-Cell Agreement at Cell Horizon `n = H - e - 1` (`W1726` §2 lines 115–123):**
Since every member `u ∈ C` reaches `(y, h)` at step `n`, `prefixGroup C v n = C` whenever `v ∈ C`.
Because `n = H - e - 1 < H - e`, the loop `for i in range(H - e)` in `W1726` `local(e, k, v)`
always terminates at or before `i = n` and never reaches `raise AssertionError`. -/
theorem prefixGroup_eq_cell_at_horizon {C : Finset ℕ} {v n y h : ℕ}
    (hv : v ∈ C) (hall : ∀ u ∈ C, trajSignature u n = (y, h)) :
    prefixGroup C v n = C := by
  ext u
  simp only [prefixGroup, Finset.mem_filter, and_iff_left_iff_imp]
  intro hu
  rw [hall u hu, hall v hv]

/-- Full `n`-step cell eligibility predicate: `M ≤ u ≤ R`, all iterates `0..n` stay `≥ M`,
`T₁^[n] u = y`, and `oddCount u n = h`. -/
def EligibleCellStart (M R y n h u : ℕ) : Prop :=
  M ≤ u ∧ u ≤ R ∧ (∀ t ≤ n, M ≤ Collatz.T₁^[t] u) ∧
    Collatz.T₁^[n] u = y ∧ Collatz.Cycles.oddCount u n = h

/-- **Prefix Continuation Closure (`W1726` §2 lines 24–25, `W1713` §1 item 1):**
*"The prefix of a cell member only uses other members of the full cell, by continuation."*
Any listed candidate `M ≤ u ≤ R` that survives `i ≤ n` steps at or above `M` and agrees with an
eligible cell member `v` in `(T₁^[i], oddCount · i)` automatically survives all `n` steps at or
above `M` and reaches `(y, h)`, so `u` is itself an eligible member of the full cell. -/
theorem cell_continuation_closure {M R y n h v u i : ℕ}
    (hv : EligibleCellStart M R y n h v) (hin : i ≤ n)
    (huM : M ≤ u) (huR : u ≤ R)
    (hfloor_i : ∀ t ≤ i, M ≤ Collatz.T₁^[t] u)
    (hsig : trajSignature u i = trajSignature v i) :
    EligibleCellStart M R y n h u := by
  obtain ⟨_, _, hv_floor, hv_y, hv_h⟩ := hv
  obtain ⟨hz_eq, _⟩ := Prod.mk.inj hsig
  have hsig_n : trajSignature u n = trajSignature v n :=
    trajSignature_congr_of_le hin hsig
  obtain ⟨hy_eq, hh_eq⟩ := Prod.mk.inj hsig_n
  refine ⟨huM, huR, ?_, hy_eq.trans hv_y, hh_eq.trans hv_h⟩
  intro t htn
  by_cases hti : t ≤ i
  · exact hfloor_i t hti
  · have hit : i ≤ t := by omega
    have hdecomp : t = (t - i) + i := by omega
    rw [hdecomp, Function.iterate_add_apply, hz_eq, ← Function.iterate_add_apply, ← hdecomp]
    exact hv_floor t htn

/-- Unique `w ≡ 2 (mod 3)` triple middle adjacent to `u` (`W1726` line 63:
`w = u + (3 - u) % 3 - 1`). -/
def tripleMiddle (u : ℕ) : ℕ :=
  u + (3 - u % 3) % 3 - 1

/-- **`W1726` Line 64 Assertion (`w % 3 == 2 and abs(w - u) <= 1`):**
For every `u ≥ 1`, `tripleMiddle u ≡ 2 (mod 3)` and `|(tripleMiddle u : ℤ) - u| ≤ 1`. -/
theorem tripleMiddle_spec {u : ℕ} (hu : 1 ≤ u) :
    tripleMiddle u % 3 = 2 ∧ |(tripleMiddle u : ℤ) - (u : ℤ)| ≤ 1 := by
  have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hw : tripleMiddle u = u - 1 := by
      unfold tripleMiddle
      omega
    have hu3 : 3 ≤ u := by omega
    rw [hw]
    refine ⟨by omega, ?_⟩
    have hsub : ((u - 1 : ℕ) : ℤ) - (u : ℤ) = -1 := by omega
    rw [hsub]
    norm_num
  · have hw : tripleMiddle u = u + 1 := by
      unfold tripleMiddle
      omega
    rw [hw]
    refine ⟨by omega, ?_⟩
    have hsub : ((u + 1 : ℕ) : ℤ) - (u : ℤ) = 1 := by omega
    rw [hsub]
    norm_num
  · have hw : tripleMiddle u = u := by
      unfold tripleMiddle
      omega
    rw [hw]
    exact ⟨h2, by simp⟩

/-- Uniqueness of the triple middle `w ≡ 2 (mod 3)` within distance `1` of `u`. -/
theorem tripleMiddle_unique {u w : ℕ} (hu : 1 ≤ u) (hw3 : w % 3 = 2)
    (hdist : |(w : ℤ) - (u : ℤ)| ≤ 1) :
    w = tripleMiddle u := by
  obtain ⟨htm3, htm_dist⟩ := tripleMiddle_spec hu
  rw [abs_le] at hdist htm_dist
  omega

theorem tripleMiddle_eq_self_iff {u : ℕ} (hu : 1 ≤ u) :
    tripleMiddle u = u ↔ u % 3 = 2 := by
  unfold tripleMiddle
  omega

/-- **Odd `T₁`-Preimage of Every Listed Triple Middle (`W1713` §1 / `W1726` line 65):**
When `w % 3 = 2` and `3 * M ≤ 2 * w - 1`, `t := (2 * w - 1) / 3` is an odd integer `t ≥ M`
satisfying `Collatz.T₁ t = w`. -/
theorem tripleMiddle_odd_preimage {M w : ℕ} (hw3 : w % 3 = 2) (hfloor : 3 * M ≤ 2 * w - 1) :
    let t := (2 * w - 1) / 3
    M ≤ t ∧ t % 2 = 1 ∧ Collatz.T₁ t = w := by
  dsimp
  refine ⟨by omega, by omega, ?_⟩
  unfold Collatz.T₁
  rw [if_neg (by omega)]
  omega

/-- Dyadic `Nat.sqrt` doubling loop of `W1726` `cost(u)` (lines 66–70). -/
def dyadicSqrtLoop (M w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, k, z => (z, k)
  | fuel + 1, k, z =>
      if z < 1024 then
        let k' := 2 * k
        let z' := Nat.sqrt ((3 * M * k' * k') / (w + 1))
        dyadicSqrtLoop M w fuel k' z'
      else
        (z, k)

/-- Computes `(z, k)` on the `W1666` grid starting at `k₀ = 2048` (`W1726` lines 66–70). -/
def dyadicSqrtGrid (M w : ℕ) : ℕ × ℕ :=
  let k₀ := 2048
  let z₀ := min k₀ (Nat.sqrt ((3 * M * k₀ * k₀) / (w + 1)))
  dyadicSqrtLoop M w (w + 1) k₀ z₀

private lemma dyadicSqrtLoop_spec {M w : ℕ} (hM : 1 ≤ M) :
    ∀ fuel m z,
      2 ≤ m →
      w + 1 ≤ m + fuel →
      z ≤ 1024 * m →
      (z = 1024 * m ∨ z = Nat.sqrt ((3 * M * (1024 * m) * (1024 * m)) / (w + 1))) →
      let zk := dyadicSqrtLoop M w fuel (1024 * m) z
      2048 ≤ zk.2 ∧ 1024 ≤ zk.1 ∧ zk.1 ≤ zk.2 ∧
        (zk.1 = zk.2 ∨
          (zk.1 * zk.1 ≤ (3 * M * zk.2 * zk.2) / (w + 1) ∧
            (3 * M * zk.2 * zk.2) / (w + 1) < (zk.1 + 1) * (zk.1 + 1))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m z hm hwf hzk hz_form
    simp only [dyadicSqrtLoop]
    have hge1024 : 1024 ≤ z := by
      rcases hz_form with hleft | hright
      · omega
      · rw [hright]
        have hwm : w + 1 ≤ m := by omega
        have hmul : 1024 * 1024 * (w + 1) ≤ 3 * M * (1024 * m) * (1024 * m) := by
          calc
            1024 * 1024 * (w + 1) ≤ 1024 * 1024 * m := Nat.mul_le_mul_left _ hwm
            _ ≤ 1024 * 1024 * (3 * M * m * m) := by
                refine Nat.mul_le_mul_left _ ?_
                have h1 : 1 * m ≤ (3 * M) * m := Nat.mul_le_mul_right m (by omega)
                have h2 : (3 * M * m) * 1 ≤ (3 * M * m) * m := Nat.mul_le_mul_left _ (by omega)
                omega
            _ = 3 * M * (1024 * m) * (1024 * m) := by ring
        exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos w)).mpr hmul)
    refine ⟨by omega, hge1024, hzk, ?_⟩
    rcases hz_form with hleft | hright
    · exact Or.inl hleft
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hright]
        exact Nat.sqrt_le _
      · rw [hright]
        exact Nat.lt_succ_sqrt _
  | succ f ih =>
    intro m z hm hwf hzk hz_form
    simp only [dyadicSqrtLoop]
    split_ifs with hlt
    · have hz_eq : z = Nat.sqrt ((3 * M * (1024 * m) * (1024 * m)) / (w + 1)) := by
        rcases hz_form with hleft | hright
        · omega
        · exact hright
      have hdiv_lt : (3 * M * (1024 * m) * (1024 * m)) / (w + 1) < 1024 * 1024 :=
        Nat.sqrt_lt.mp (hz_eq ▸ hlt)
      have hmul_lt : 3 * M * (1024 * m) * (1024 * m) < 1024 * 1024 * (w + 1) :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos w)).mp hdiv_lt
      have hk_rew : 2 * (1024 * m) = 1024 * (2 * m) := by ring
      rw [hk_rew]
      set z' := Nat.sqrt ((3 * M * (1024 * (2 * m)) * (1024 * (2 * m))) / (w + 1))
      have hz'_le : z' ≤ 1024 * (2 * m) := by
        have hmul4 :
            3 * M * (1024 * (2 * m)) * (1024 * (2 * m)) <
              (1024 * (2 * m)) * (1024 * (2 * m)) * (w + 1) := by
          calc
            3 * M * (1024 * (2 * m)) * (1024 * (2 * m))
                = 4 * (3 * M * (1024 * m) * (1024 * m)) := by ring
            _ < 4 * (1024 * 1024 * (w + 1)) := Nat.mul_lt_mul_of_pos_left hmul_lt (by decide)
            _ = 1024 * 1024 * 4 * (w + 1) := by ring
            _ ≤ (1024 * (2 * m)) * (1024 * (2 * m)) * (w + 1) := by
                refine Nat.mul_le_mul_right (w + 1) ?_
                have hm2 : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
                nlinarith
        have hdiv4 :
            (3 * M * (1024 * (2 * m)) * (1024 * (2 * m))) / (w + 1) <
              (1024 * (2 * m)) * (1024 * (2 * m)) :=
          Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm, Nat.mul_left_comm] using hmul4)
        exact Nat.le_of_lt (Nat.sqrt_lt.mpr hdiv4)
      exact ih (2 * m) z' (by omega) (by omega) hz'_le (Or.inr rfl)
    · have hge1024 : 1024 ≤ z := by omega
      refine ⟨by omega, hge1024, hzk, ?_⟩
      rcases hz_form with hleft | hright
      · exact Or.inl hleft
      · refine Or.inr ⟨?_, ?_⟩
        · rw [hright]
          exact Nat.sqrt_le _
        · rw [hright]
          exact Nat.lt_succ_sqrt _

/-- **`W1666` / `W1726` Dyadic `Nat.sqrt` Grid Invariants (`W1726` lines 66–70, `W1713` §1):**
For any floor `M ≥ 1` and middle `w`, `(z, k) := dyadicSqrtGrid M w` satisfies `2048 ≤ k`,
`1024 ≤ z ≤ k` (retaining precision `≥ 1023 / 1024`), and either `z = k` (clamped at `1`) or
`z ^ 2 ≤ (3 * M * k ^ 2) / (w + 1) < (z + 1) ^ 2`. -/
theorem dyadicSqrtGrid_spec {M w : ℕ} (hM : 1 ≤ M) :
    let zk := dyadicSqrtGrid M w
    2048 ≤ zk.2 ∧ 1024 ≤ zk.1 ∧ zk.1 ≤ zk.2 ∧
      (zk.1 = zk.2 ∨
        (zk.1 * zk.1 ≤ (3 * M * zk.2 * zk.2) / (w + 1) ∧
          (3 * M * zk.2 * zk.2) / (w + 1) < (zk.1 + 1) * (zk.1 + 1))) := by
  unfold dyadicSqrtGrid
  set s := Nat.sqrt ((3 * M * 2048 * 2048) / (w + 1))
  have h2048 : (2048 : ℕ) = 1024 * 2 := by decide
  have hform : min 2048 s = 1024 * 2 ∨
      min 2048 s = Nat.sqrt ((3 * M * (1024 * 2) * (1024 * 2)) / (w + 1)) := by
    by_cases hle : 2048 ≤ s
    · exact Or.inl ((min_eq_left hle).trans h2048)
    · have hlt : s < 2048 := lt_of_not_ge hle
      exact Or.inr ((min_eq_right (le_of_lt hlt)).trans (by rw [← h2048]))
  have hmin_le : min 2048 s ≤ 1024 * 2 := by
    rw [← h2048]
    exact min_le_left 2048 s
  simpa [← h2048] using dyadicSqrtLoop_spec hM (w + 1) 2 (min 2048 s) (by decide) (by omega)
    hmin_le hform

/-- Rounded `W1666` / `W1726` signed triple score `cost(u)` (`W1726` lines 62–71):
`Q(M * z, 2 * (w + 1) * k) * (Q(35, 12) * 1_{w = u} - 1)`. -/
def w1666Cost (M R u : ℕ) : ℚ :=
  let w := tripleMiddle u
  if R ≤ w ∨ 2 * w - 1 < 3 * M then
    0
  else
    let zk := dyadicSqrtGrid M w
    (((M : ℚ) * (zk.1 : ℚ)) / (2 * ((w : ℚ) + 1) * (zk.2 : ℚ))) *
      (if w = u then (35 : ℚ) / 12 - 1 else -1)

/-- Sign separation of `w1666Cost`: listed middles (`u % 3 = 2`) have strictly positive score
(`C[v] > 0`, `W1726` line 113) and listed nonmiddles (`u % 3 ≠ 2`) have strictly negative score
(`C[u] < 0`, `W1726` lines 119, 121). -/
theorem w1666Cost_sign_separation {M R u : ℕ} (hM : 1 ≤ M) (hu : 1 ≤ u)
    (hwR : tripleMiddle u < R) (hwM : 3 * M ≤ 2 * tripleMiddle u - 1) :
    (u % 3 = 2 → 0 < w1666Cost M R u) ∧ (u % 3 ≠ 2 → w1666Cost M R u < 0) := by
  have hcond : ¬ (R ≤ tripleMiddle u ∨ 2 * tripleMiddle u - 1 < 3 * M) := by omega
  obtain ⟨hk_ge, hz_ge, _, _⟩ := dyadicSqrtGrid_spec (M := M) (w := tripleMiddle u) hM
  set zk := dyadicSqrtGrid M (tripleMiddle u)
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hz_pos : (0 : ℚ) < (zk.1 : ℚ) := by
    have : 0 < zk.1 := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℚ) < (zk.2 : ℚ) := by
    have : 0 < zk.2 := by omega
    exact_mod_cast this
  have hw1_pos : (0 : ℚ) < 2 * ((tripleMiddle u : ℚ) + 1) * (zk.2 : ℚ) := by positivity
  have hbase_pos :
      0 < ((M : ℚ) * (zk.1 : ℚ)) / (2 * ((tripleMiddle u : ℚ) + 1) * (zk.2 : ℚ)) :=
    div_pos (mul_pos hM_pos hz_pos) hw1_pos
  constructor
  · intro hu2
    have hweq : tripleMiddle u = u := (tripleMiddle_eq_self_iff hu).mpr hu2
    unfold w1666Cost
    rw [if_neg hcond, if_pos hweq]
    have hmult : (0 : ℚ) < (35 : ℚ) / 12 - 1 := by norm_num
    exact mul_pos hbase_pos hmult
  · intro hu_ne
    have hwne : tripleMiddle u ≠ u := fun h => hu_ne ((tripleMiddle_eq_self_iff hu).mp h)
    unfold w1666Cost
    rw [if_neg hcond, if_neg hwne]
    linarith



/-! ## §5. End-to-End `W1726` Executable Engine & In-Kernel `decide +kernel` Certificates -/

/-- Pure `Nat` tail-recursive 2-adic valuation & odd-part extractor (`u = 2 ^ j * odd`),
matching `j = (u & -u).bit_length() - 1` and `u >> j` in `W1726` lines 133–134. -/
def stripTwosAux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, cur, j => (j, cur)
  | fuel + 1, cur, j =>
      if 0 < cur ∧ cur % 2 = 0 then
        stripTwosAux fuel (cur / 2) (j + 1)
      else
        (j, cur)

def stripTwos (u : ℕ) : ℕ × ℕ :=
  stripTwosAux u u 0

private lemma stripTwosAux_spec :
    ∀ fuel cur j,
      0 < cur → cur ≤ fuel + 1 →
      let res := stripTwosAux fuel cur j
      res.2 % 2 = 1 ∧ 2 ^ res.1 * res.2 = 2 ^ j * cur := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur j hpos hle
    have hcur : cur = 1 := by omega
    subst hcur
    simp [stripTwosAux]
  | succ f ih =>
    intro cur j hpos hle
    simp only [stripTwosAux]
    split_ifs with heven
    · have hcur2 : 2 ≤ cur := by omega
      have hdiv_pos : 0 < cur / 2 := by omega
      have hdiv_le : cur / 2 ≤ f + 1 := by omega
      obtain ⟨hodd, hmul⟩ := ih (cur / 2) (j + 1) hdiv_pos hdiv_le
      refine ⟨hodd, ?_⟩
      rw [hmul, pow_succ]
      have htwo : 2 * (cur / 2) = cur := by omega
      calc
        2 ^ j * 2 * (cur / 2) = 2 ^ j * (2 * (cur / 2)) := by ring
        _ = 2 ^ j * cur := by rw [htwo]
    · have hodd : cur % 2 = 1 := by omega
      exact ⟨hodd, rfl⟩

/-- For every `u > 0`, `stripTwos u = (j, odd)` satisfies `odd % 2 = 1` and `2 ^ j * odd = u`. -/
theorem stripTwos_spec {u : ℕ} (hu : 0 < u) :
    (stripTwos u).2 % 2 = 1 ∧ 2 ^ (stripTwos u).1 * (stripTwos u).2 = u := by
  simpa [stripTwos] using stripTwosAux_spec u u 0 hu (Nat.le_succ u)

/-- Pure `Nat` tail-recursive checker verifying `(∀ t ≤ n, M ≤ T₁^[t] z) ∧ T₁^[n] z = y ∧
c + oddCount z n = h` without `Finset.sum` dictionary overhead in `decide +kernel`. -/
def survivesToTarget (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, z, c, y, h => decide (M ≤ z) && (z == y) && (c == h)
  | n + 1, z, c, y, h =>
      decide (M ≤ z) && survivesToTarget M n (Collatz.T₁ z) (c + z % 2) y h

lemma survivesToTarget_eq_true_iff_aux (M : ℕ) :
    ∀ n z c y h,
      survivesToTarget M n z c y h = true ↔
        (∀ t ≤ n, M ≤ Collatz.T₁^[t] z) ∧
          Collatz.T₁^[n] z = y ∧
          c + Collatz.Cycles.oddCount z n = h := by
  intro n
  induction n with
  | zero =>
    intro z c y h
    simp only [survivesToTarget, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, oddCount_zero,
      Nat.add_zero, Function.iterate_zero_apply]
    constructor
    · rintro ⟨⟨hMz, hzy⟩, hch⟩
      refine ⟨?_, hzy, hch⟩
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact hMz
    · rintro ⟨hfl, hzy, hch⟩
      exact ⟨⟨hfl 0 le_rfl, hzy⟩, hch⟩
  | succ n ih =>
    intro z c y h
    simp only [survivesToTarget, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hMz, hfl, hzy, hch⟩
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact hMz
        | succ t' =>
          rw [Function.iterate_succ_apply]
          exact hfl t' (Nat.le_of_succ_le_succ ht)
      · rw [Function.iterate_succ_apply]
        exact hzy
      · rw [oddCount_succ_left, ← Nat.add_assoc]
        exact hch
    · rintro ⟨hfl, hzy, hch⟩
      refine ⟨hfl 0 (Nat.zero_le _), ?_, ?_, ?_⟩
      · intro t' ht'
        have := hfl (t' + 1) (Nat.succ_le_succ ht')
        rwa [Function.iterate_succ_apply] at this
      · rwa [Function.iterate_succ_apply] at hzy
      · rw [oddCount_succ_left, ← Nat.add_assoc] at hch
        exact hch

theorem survivesToTarget_eq_true_iff (M n u y h : ℕ) :
    survivesToTarget M n u 0 y h = true ↔
      (∀ t ≤ n, M ≤ Collatz.T₁^[t] u) ∧
        Collatz.T₁^[n] u = y ∧
        Collatz.Cycles.oddCount u n = h := by
  simpa using survivesToTarget_eq_true_iff_aux M n u 0 y h

/-- Enumerates all `u ∈ [lo, lo + count)` surviving `n` steps `≥ M` to `(y, h)`. -/
def collectSurvivors (M n y h : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | count + 1, u =>
      if survivesToTarget M n u 0 y h then
        u :: collectSurvivors M n y h count (u + 1)
      else
        collectSurvivors M n y h count (u + 1)

lemma mem_collectSurvivors_iff (M n y h : ℕ) :
    ∀ count lo v,
      v ∈ collectSurvivors M n y h count lo ↔
        lo ≤ v ∧ v < lo + count ∧ survivesToTarget M n v 0 y h = true := by
  intro count
  induction count with
  | zero =>
    intro lo v
    simp only [collectSurvivors, List.not_mem_nil, false_iff]
    omega
  | succ count ih =>
    intro lo v
    simp only [collectSurvivors]
    split_ifs with hsurv
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨le_rfl, by omega, hsurv⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : v = lo
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, by omega, h3⟩
    · rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hne : v ≠ lo := by
          rintro rfl
          exact hsurv h3
        exact ⟨by omega, by omega, h3⟩

/-- **Complete In-Kernel Characterization of `EligibleCellStart` via `collectSurvivors`:**
Combining `§2` (`cellLo_le_and_le_cellHi`) with `survivesToTarget_eq_true_iff`, when `1 ≤ M`,
`n ≤ 3 * M`, and `lo := cellLo M y n h`, `hi := cellHi R y n h` satisfy `M ≤ lo` and `hi ≤ R`,
`EligibleCellStart M R y n h u` holds **if and only if**
`u ∈ collectSurvivors M n y h (hi + 1 - lo) lo`! -/
theorem eligibleCellStart_iff_mem_collectSurvivors {M R y n h : ℕ}
    (hM : 1 ≤ M) (hn : n ≤ 3 * M)
    (hloM : M ≤ cellLo M y n h) (hhiR : cellHi R y n h ≤ R)
    (hlo_hi : cellLo M y n h ≤ cellHi R y n h) (u : ℕ) :
    EligibleCellStart M R y n h u ↔
      u ∈ collectSurvivors M n y h (cellHi R y n h + 1 - cellLo M y n h) (cellLo M y n h) := by
  rw [mem_collectSurvivors_iff, survivesToTarget_eq_true_iff]
  set lo := cellLo M y n h
  set hi := cellHi R y n h
  have hspan : lo + (hi + 1 - lo) = hi + 1 := by omega
  rw [hspan]
  constructor
  · rintro ⟨huM, huR, hfl, hy, hh⟩
    have hbounds := cellLo_le_and_le_cellHi hM huR (fun i hi' => hfl i (Nat.le_of_lt hi')) hn hy hh
    exact ⟨hbounds.1, Nat.lt_succ_of_le hbounds.2, hfl, hy, hh⟩
  · rintro ⟨hlo_u, hu_lt, hfl, hy, hh⟩
    have hu_hi : u ≤ hi := Nat.le_of_lt_succ hu_lt
    exact ⟨le_trans hloM hlo_u, le_trans hu_hi hhiR, hfl, hy, hh⟩

/-- Builds the `W1726` cell entry list `[(u, cost(u))]` (`cost(u) ≠ 0`) on `[lo, hi]`
(`W1726` lines 85–108). -/
def buildCellEntries (M R n y h lo hi : ℕ) : List (ℕ × ℚ) :=
  if hi < lo then
    []
  else
    (collectSurvivors M n y h (hi + 1 - lo) lo).filterMap fun u =>
      let a := w1666Cost M R u
      if a = 0 then none else some (u, a)

/-- `W1726` `local(e, k, v)` prefix-group test loop (`W1726` lines 114–123). -/
def w1726LocalLoop (v : ℕ) (entries : List (ℕ × ℚ)) :
    ℕ → List (ℕ × ℕ × ℕ) → ℕ × ℚ × List ℕ
  | 0, _ => (1, 0, [])
  | fuel + 1, cur =>
      let vCur := (cur.find? fun p => p.1 == v).map Prod.snd
      let targets := entries.filter fun e =>
        ((cur.find? fun p => p.1 == e.1).map Prod.snd) == vCur
      let score : ℚ := (targets.map Prod.snd).foldr (· + ·) 0
      let negs : List ℕ := (targets.filter fun e => decide (e.2 < 0)).map Prod.fst
      if score ≤ 0 then
        (1, score, negs)
      else if targets.length == entries.length then
        (2, score, negs)
      else
        let nextCur := cur.map fun p => (p.1, Collatz.T₁ p.2.1, p.2.2 + p.2.1 % 2)
        w1726LocalLoop v entries fuel nextCur

def w1726LocalFromEntries (maxSteps v : ℕ) (entries : List (ℕ × ℚ)) : ℕ × ℚ × List ℕ :=
  let initCur := entries.map fun e => (e.1, e.1, 0)
  w1726LocalLoop v entries maxSteps initCur

/-- Changing absolute threshold `.0001214 * (176 / 175)^e * (12 / 35)^r` of `W1726` line 129. -/
def w1726Threshold (e r : ℕ) : ℚ :=
  ((1214 : ℚ) / 10000000) * ((176 : ℚ) / 175) ^ e * ((12 : ℚ) / 35) ^ r

/-- Successor jump node `(E, k + 1, w, r + hit)` or normal stop `r + hit` (`W1726` lines 133–136). -/
def w1726JumpNode (R D : ℕ) (s : DecisionState) (hit : Bool) (u : ℕ) : DecisionNode :=
  let (j, oddPart) := stripTwos u
  let w := Collatz.T₁ oddPart
  let E := s.e + j + 1
  let r' := s.r + (if hit then 1 else 0)
  if E < D ∧ w < R then
    DecisionNode.state ⟨E, s.k + 1, w, r'⟩
  else
    DecisionNode.stop r'

lemma w1726JumpNode_validTransition (R D : ℕ) (s : DecisionState) (hit : Bool) (u : ℕ) :
    ValidTransition D s (if hit then 1 else 0) (w1726JumpNode R D s hit u) := by
  unfold w1726JumpNode
  dsimp only
  by_cases hcont : s.e + (stripTwos u).1 + 1 < D ∧ Collatz.T₁ (stripTwos u).2 < R
  · rw [if_pos hcont]
    simp only [ValidTransition]
    exact ⟨by omega, hcont.1, le_rfl⟩
  · rw [if_neg hcont]
    simp only [ValidTransition]
    exact le_rfl

/-- Builds a `StepOutcome` from resolved `entries` (`W1726` `branches`, lines 125–137). -/
def w1726OutcomeFromEntries (R H D : ℕ) (s : DecisionState) (entries : List (ℕ × ℚ)) :
    StepOutcome :=
  let (rule, score, targets) := w1726LocalFromEntries (H - s.e) s.v entries
  let hit : Bool := (rule == 2) && decide (w1726Threshold s.e s.r < score)
  if hit then
    StepOutcome.mark (w1726JumpNode R D s true s.v)
  else
    StepOutcome.fail (w1726JumpNode R D s false s.v)
      (targets.map (w1726JumpNode R D s false))

lemma w1726OutcomeFromEntries_validStep (R H D : ℕ) (s : DecisionState)
    (entries : List (ℕ × ℚ)) :
    ValidStep D s (w1726OutcomeFromEntries R H D s entries) := by
  unfold w1726OutcomeFromEntries
  dsimp
  split_ifs with hhit
  · simpa [ValidStep] using w1726JumpNode_validTransition R D s true s.v
  · simp only [ValidStep]
    refine ⟨?_, ?_⟩
    · simpa using w1726JumpNode_validTransition R D s false s.v
    · intro nd hnd
      rcases List.mem_map.mp hnd with ⟨u, _, rfl⟩
      simpa using w1726JumpNode_validTransition R D s false u

/-- Complete un-capped `W1726` branch oracle (no cell width cap). -/
def w1726TrueOracle (M R y H K D : ℕ) (s : DecisionState) : StepOutcome :=
  let n := H - s.e - 1
  let h := K - s.k - 1
  let lo := cellLo M y n h
  let hi := cellHi R y n h
  w1726OutcomeFromEntries R H D s (buildCellEntries M R n y h lo hi)

/-- Width-capped `W1726` partial branch oracle (`if hi - lo + 1 > cap: return None`,
`W1726` lines 74–81, 125–137). -/
def w1726PartialOracle (M R y H K D cap : ℕ) (s : DecisionState) : Option StepOutcome :=
  let n := H - s.e - 1
  let h := K - s.k - 1
  let lo := cellLo M y n h
  let hi := cellHi R y n h
  if lo ≤ hi ∧ cap < hi - lo + 1 then
    none
  else
    some (w1726OutcomeFromEntries R H D s (buildCellEntries M R n y h lo hi))

theorem w1726TrueOracle_validStep (M R y H K D : ℕ) (s : DecisionState) (_hs : s.e < D) :
    ValidStep D s (w1726TrueOracle M R y H K D s) :=
  w1726OutcomeFromEntries_validStep R H D s _

theorem w1726PartialOracle_sound (M R y H K D cap : ℕ) :
    SoundPartialOracle (w1726TrueOracle M R y H K D)
      (w1726PartialOracle M R y H K D cap) := by
  intro s out hpo
  unfold w1726PartialOracle at hpo
  dsimp at hpo
  split_ifs at hpo
  simp only [Option.some.injEq] at hpo
  exact hpo.symm

/-- Top-level `W1726` interval-enclosure solver `best(L)` for start `x`, bit index `b`,
horizon `H`, deadline `D`, cell cap `cap`, and mark threshold `L` (`W1726` lines 54–159). -/
def w1726BestEnclosure (x b H D cap L : ℕ) : ℚ × ℚ :=
  let M := 2 ^ b
  let R := 2 ^ (18 + 3 * b)
  let y := Collatz.T₁^[H] x
  let K := Collatz.Cycles.oddCount x H
  let root := DecisionNode.state ⟨0, 0, Collatz.T₁ x, 0⟩
  evalEnclosure gainW1726 D L (w1726PartialOracle M R y H K D cap) root

/-- Top-level `W1726` pure-stay solver `no_change()` (`W1726` lines 139–145). -/
def w1726NoChange (x b H D cap : ℕ) : Option ℕ :=
  let M := 2 ^ b
  let R := 2 ^ (18 + 3 * b)
  let y := Collatz.T₁^[H] x
  let K := Collatz.Cycles.oddCount x H
  let root := DecisionNode.state ⟨0, 0, Collatz.T₁ x, 0⟩
  evalPartialNoChange D (w1726PartialOracle M R y H K D cap) root

/-- **End-to-End `W1726` Shortened-Deadline Enclosure Theorem (`W1726` §§1–2):**
For any parameters `(x, b, H, D, cap, L)` with `1 ≤ D`, let
`(lo, hi) := w1726BestEnclosure x b H D cap L`, `M := 2 ^ b`, `R := 2 ^ (18 + 3 * b)`,
`y := T₁^[H] x`, `K := oddCount x H`, `trueOracle := w1726TrueOracle M R y H K D`, and
`root := DecisionNode.state ⟨0, 0, T₁ x, 0⟩`. Then:
1. `0 ≤ lo ≤ evalTrue gainW1726 D L trueOracle root ≤ hi ≤ 1`.
2. Every history-dependent non-anticipating controller policy `π` succeeds with probability `≤ hi`.
3. If `0 < lo`, then a legal chain reaching `> L` marks exists AND a deterministic Markovian
   switch policy succeeds with probability `≥ lo`.
4. Whenever `w1726NoChange x b H D cap = some num`, the un-capped deterministic stay trajectory
   stops with `num` marks and forms a legal chain. -/
theorem w1726BestEnclosure_master_sound {x b H D cap L : ℕ} (hD : 1 ≤ D) :
    let M := 2 ^ b
    let R := 2 ^ (18 + 3 * b)
    let y := Collatz.T₁^[H] x
    let K := Collatz.Cycles.oddCount x H
    let trueOracle := w1726TrueOracle M R y H K D
    let root := DecisionNode.state ⟨0, 0, Collatz.T₁ x, 0⟩
    let res := w1726BestEnclosure x b H D cap L
    (0 ≤ res.1 ∧ res.1 ≤ evalTrue gainW1726 D L trueOracle root ∧
      evalTrue gainW1726 D L trueOracle root ≤ res.2 ∧ res.2 ≤ 1) ∧
    (∀ (π : ControllerPolicy) (hist : List HistoryEntry),
      policyProb gainW1726 D L trueOracle π hist root ≤ res.2) ∧
    (0 < res.1 →
      (∃ m : ℕ, L < m ∧ LegalChain trueOracle root m) ∧
      ∃ π_opt : ControllerPolicy, ∀ hist : List HistoryEntry,
        res.1 ≤ policyProb gainW1726 D L trueOracle π_opt hist root) ∧
    (∀ num : ℕ, w1726NoChange x b H D cap = some num →
      evalTrueNoChange D trueOracle root = num ∧ LegalChain trueOracle root num) := by
  intro M R y K trueOracle root res
  have hroot : ValidNode D root := by
    simp only [ValidNode, root]
    omega
  have hvalid : ∀ s, s.e < D → ValidStep D s (trueOracle s) :=
    w1726TrueOracle_validStep M R y H K D
  have hsound : SoundPartialOracle trueOracle (w1726PartialOracle M R y H K D cap) :=
    w1726PartialOracle_sound M R y H K D cap
  have henc := evalEnclosure_sound one_lt_gainW1726 hvalid hsound hroot (L := L)
  have hsand := enclosure_policy_and_chain_sandwich one_lt_gainW1726 hvalid hsound hroot (L := L)
  refine ⟨henc, hsand.1, hsand.2, ?_⟩
  intro num hnc
  exact evalPartialNoChange_sound hsound hnc


/-! ### Concrete In-Kernel `decide +kernel` Certificates for `x = 7733014687, b = 32` (`W1726` §§1–2) -/

/-- The `W1726` §1 test start `x = 7733014687` at bit index `b = 32`. -/
def startX : ℕ := 7733014687

/-- Floor `M = 2 ^ 32` for `b = 32`. -/
def floorM32 : ℕ := 2 ^ 32

/-- Height ceiling `R = 2 ^ (18 + 3 * 32) = 2 ^ 114` for `b = 32`. -/
def capR32 : ℕ := 2 ^ (18 + 3 * 32)

/-- Pure `Nat` tail-recursive floor-survival checker for `decide +kernel`. -/
def allStepsAtLeast (M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, z => decide (M ≤ z) && allStepsAtLeast M k (Collatz.T₁ z)

lemma allStepsAtLeast_eq_true_iff (M : ℕ) :
    ∀ k z, allStepsAtLeast M k z = true ↔ ∀ t < k, M ≤ Collatz.T₁^[t] z := by
  intro k
  induction k with
  | zero =>
    intro z
    simp [allStepsAtLeast]
  | succ k ih =>
    intro z
    simp only [allStepsAtLeast, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hMz, hrest⟩ t ht
      cases t with
      | zero => exact hMz
      | succ t' =>
        rw [Function.iterate_succ_apply]
        exact hrest t' (Nat.lt_of_succ_lt_succ ht)
    · intro hall
      refine ⟨hall 0 (Nat.zero_lt_succ k), fun t' ht' => ?_⟩
      have := hall (t' + 1) (Nat.succ_lt_succ ht')
      rwa [Function.iterate_succ_apply] at this

private lemma endpoint_of_singleStepIter_fst {x H y : ℕ}
    (h : (singleStepIter H x 0).1 = y) :
    Collatz.T₁^[H] x = y := by
  rw [singleStepIter_eq] at h
  exact h

/-- **`W1726` §1 Start & First-Exit Certificate (`decide +kernel`):**
`x = 7733014687` lies in `[2^32, 2^33)`, is odd with `T₁ x = 11599522031`, stays `≥ 2^32` for
all `0 ≤ t < 188`, and first drops below `2^32` at date `188` to `3935661220 < 2^32`. -/
theorem startX_band_and_first_drop_188 :
    floorM32 ≤ startX ∧
      startX < 2 * floorM32 ∧
      startX % 2 = 1 ∧
      Collatz.T₁ startX = 11599522031 ∧
      (∀ t < 188, floorM32 ≤ Collatz.T₁^[t] startX) ∧
      Collatz.T₁^[188] startX = 3935661220 ∧
      3935661220 < floorM32 := by
  have hband :
      floorM32 ≤ startX ∧ startX < 2 * floorM32 ∧
        startX % 2 = 1 ∧ Collatz.T₁ startX = 11599522031 ∧
        3935661220 < floorM32 := by
    decide +kernel
  have hsurv : allStepsAtLeast floorM32 188 startX = true := by
    decide +kernel
  have h188 : Collatz.T₁^[188] startX = 3935661220 :=
    endpoint_of_singleStepIter_fst (by decide +kernel)
  exact ⟨hband.1, hband.2.1, hband.2.2.1, hband.2.2.2.1,
    (allStepsAtLeast_eq_true_iff floorM32 188 startX).mp hsurv, h188, hband.2.2.2.2⟩

private lemma endpoint_and_oddCount_of_singleStepIter {x H y K : ℕ}
    (h : singleStepIter H x 0 = (y, K)) :
    Collatz.T₁^[H] x = y ∧ Collatz.Cycles.oddCount x H = K := by
  rw [singleStepIter_eq, Nat.zero_add] at h
  exact Prod.mk.inj h

/-- **`W1726` §§1–2 Exact Horizon Endpoints & Odd Counts for `H ∈ {110, 112, 114, 116, 118, 120}`
(`decide +kernel`):**
Certifies all six `(T₁^[H] 7733014687, oddCount 7733014687 H)` pairs used in `W1726`'s table. -/
theorem startX_shortened_horizon_table :
    (Collatz.T₁^[110] startX = 1207875469756 ∧ Collatz.Cycles.oddCount startX 110 = 74) ∧
    (Collatz.T₁^[112] startX = 301968867439 ∧ Collatz.Cycles.oddCount startX 112 = 74) ∧
    (Collatz.T₁^[114] startX = 679429951739 ∧ Collatz.Cycles.oddCount startX 114 = 76) ∧
    (Collatz.T₁^[116] startX = 1528717391414 ∧ Collatz.Cycles.oddCount startX 116 = 78) ∧
    (Collatz.T₁^[118] startX = 1146538043561 ∧ Collatz.Cycles.oddCount startX 118 = 79) ∧
    (Collatz.T₁^[120] startX = 859903532671 ∧ Collatz.Cycles.oddCount startX 120 = 80) := by
  refine ⟨endpoint_and_oddCount_of_singleStepIter (by decide +kernel),
    endpoint_and_oddCount_of_singleStepIter (by decide +kernel),
    endpoint_and_oddCount_of_singleStepIter (by decide +kernel),
    endpoint_and_oddCount_of_singleStepIter (by decide +kernel),
    endpoint_and_oddCount_of_singleStepIter (by decide +kernel),
    endpoint_and_oddCount_of_singleStepIter (by decide +kernel)⟩

/-- **Complete Unconditional Root-Cell Singleton Certificate at `H = 112` (`decide +kernel`):**
Across ALL `u : ℕ` (with `2^32 ≤ u ≤ 2^114`), `u = 11599522031 = T₁ 7733014687` is the UNIQUE
start surviving `111` steps `≥ 2^32` to `(301968867439, 73)`! -/
theorem root_cell_H112_unique_singleton (u : ℕ) :
    EligibleCellStart floorM32 capR32 301968867439 111 73 u ↔ u = 11599522031 := by
  have hlo_eq : cellLo floorM32 301968867439 111 73 = 11599521937 := by decide +kernel
  have hhi_eq : cellHi capR32 301968867439 111 73 = 11599522036 := by decide +kernel
  have hiff := eligibleCellStart_iff_mem_collectSurvivors
    (M := floorM32) (R := capR32) (y := 301968867439) (n := 111) (h := 73)
    (by decide +kernel) (by decide +kernel)
    (by rw [hlo_eq]; decide +kernel)
    (by rw [hhi_eq]; decide +kernel)
    (by rw [hlo_eq, hhi_eq]; decide +kernel) u
  have hscan :
      collectSurvivors floorM32 111 301968867439 73 (11599522036 + 1 - 11599521937) 11599521937 =
        [11599522031] := by
    decide +kernel
  rw [hiff, hlo_eq, hhi_eq, hscan, List.mem_singleton]

/-- **Complete Unconditional Root-Cell Singleton Certificate at `H = 120` (`decide +kernel`):**
Across ALL `u : ℕ` (with `2^32 ≤ u ≤ 2^114`), `u = 11599522031 = T₁ 7733014687` is the UNIQUE
start surviving `119` steps `≥ 2^32` to `(859903532671, 79)`! -/
theorem root_cell_H120_unique_singleton (u : ℕ) :
    EligibleCellStart floorM32 capR32 859903532671 119 79 u ↔ u = 11599522031 := by
  have hlo_eq : cellLo floorM32 859903532671 119 79 = 11599521930 := by decide +kernel
  have hhi_eq : cellHi capR32 859903532671 119 79 = 11599522036 := by decide +kernel
  have hiff := eligibleCellStart_iff_mem_collectSurvivors
    (M := floorM32) (R := capR32) (y := 859903532671) (n := 119) (h := 79)
    (by decide +kernel) (by decide +kernel)
    (by rw [hlo_eq]; decide +kernel)
    (by rw [hhi_eq]; decide +kernel)
    (by rw [hlo_eq, hhi_eq]; decide +kernel) u
  have hscan :
      collectSurvivors floorM32 119 859903532671 79 (11599522036 + 1 - 11599521930) 11599521930 =
        [11599522031] := by
    decide +kernel
  rw [hiff, hlo_eq, hhi_eq, hscan, List.mem_singleton]

/-- **In-Kernel Root `W1666` Score & First-Mark Transition Certificate at `H = 112` (`decide +kernel`):**
Certifies the exact rounded `W1666` weight `771751936 / 2174910381 > 1214 / 10000000` of
`T₁ 7733014687 = 11599522031` and verifies that `w1726PartialOracle` at `H = 112, D = 56,
cap = 21000` resolves the root state `(0, 0, 11599522031, 0)` to a deterministic `mark` transition
into `(1, 1, 17399283047, 1)`. -/
theorem root_H112_exact_cost_and_mark_transition :
    w1666Cost floorM32 capR32 11599522031 = 771751936 / 2174910381 ∧
      w1726Threshold 0 0 < w1666Cost floorM32 capR32 11599522031 ∧
      w1726PartialOracle floorM32 capR32 301968867439 112 74 56 21000
        ⟨0, 0, 11599522031, 0⟩ =
        some (StepOutcome.mark (DecisionNode.state ⟨1, 1, 17399283047, 1⟩)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **In-Kernel Multi-Member `mark` & First `fail`/Switch Branching Certificate at `H = 112`
(`decide +kernel`):**
Certifies the non-singleton `|C| = 2` deterministic `mark` transition at `(2, 2, 26098924571, 2)`
and the first nonpositive-prefix `fail` branching transition at `(4, 4, 58722580286, 4)` (`|C| = 6`,
width `488`), where `local(4, 4, 58722580286)` fires Rule 1 (`score ≤ 0`) and exposes the stay
branch `(6, 5, 44041935215, 4)` together with four permitted negative nonmiddle switches. -/
theorem first_nonsingleton_and_fail_branch_H112 :
    w1726PartialOracle floorM32 capR32 301968867439 112 74 56 21000
      ⟨2, 2, 26098924571, 2⟩ =
      some (StepOutcome.mark (DecisionNode.state ⟨3, 3, 39148386857, 3⟩)) ∧
    w1726PartialOracle floorM32 capR32 301968867439 112 74 56 21000
      ⟨4, 4, 58722580286, 4⟩ =
      some (StepOutcome.fail
        (DecisionNode.state ⟨6, 5, 44041935215, 4⟩)
        [DecisionNode.state ⟨6, 5, 44041935212, 4⟩,
         DecisionNode.state ⟨7, 5, 22020967607, 4⟩,
         DecisionNode.state ⟨5, 5, 88083870428, 4⟩,
         DecisionNode.state ⟨5, 5, 88083870431, 4⟩]) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end Collatz.ShortenedDeadlineEnclosure
