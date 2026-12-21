import Relaunch.Window

/-! Structural meta-theorems on the restart-transfer gap (`N393` / `N4214`):
    1. Universal jump cost bound `cost p (d + j) ≤ 21 * (m * nextU u)` (Meta-Theorem 2A).
    2. Impenetrable `BackJump` horizon ceiling at the `d = 0` crossing `t0` (Theorem 2C.1).
    3. Post-settling carry collapse onto Euclidean division by node scales (Theorem 2C.2).
    4. Strict step separation of multi-restart crossing dates (Theorem 2C.3).
    5. `3n - 1` negative-integer mirror orbit sandwich bounds (Theorem 1B).
    6. Exact Narayana 2-adic survivor cylinder counts (Theorem 2D). -/
namespace Collatz.RestartStudy

/-- Trivial self-link at offset `0` with multiplier `1` and zero carry. -/
theorem Link.refl (p : Path) : Link p p 0 1 (fun _ => 0) :=
  ⟨by decide, fun _ => by decide, fun i => by simp, fun i => by simp, fun i => by simp⟩

/-- **Meta-Theorem 2A (`Link.jump_cost_le`)**: Every jump on any linked reading
    along a surviving trajectory starting at `u % 18 = 9` obeys `27 * W_t ≤ 21 * m * X`. -/
theorem Link.jump_cost_le {p q : Path} {d m u j : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (jump : ¬Tiny (q.node j) (q.node (j + 1)) (q.kind j)) :
    cost p (d + j) ≤ 21 * (m * nextU u) := by
  by_contra! high
  have fit : m * nextU u < cost p (d + j) := by omega
  exact jump ((h.test a s hu j fit).2 high)

/-- **Theorem 2C.1 (`Link.backJump_horizon_ceiling`)**: Any `BackJump` lookback start `i`
    satisfying the width hypothesis `2 * W_i * m ≤ W_{d+j}` at a restarted jump `j`
    satisfies `18 * W_i ≤ 7 * nextU u` (equivalently `2 * cost p i ≤ 21 * nextU u`)
    and cannot exceed the `d = 0` crossing index `t0`. -/
theorem Link.backJump_horizon_ceiling {p q : Path} {d m u i j : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (wide : 2 * blockWidth p 0 i * m ≤ blockWidth p 0 (d + j))
    (jump : ¬Tiny (q.node j) (q.node (j + 1)) (q.kind j)) :
    18 * blockWidth p 0 i ≤ 7 * nextU u ∧
      2 * cost p i ≤ 21 * nextU u ∧
      ∀ t0 : ℕ, 12 * (nextU u - 1) < cost p (t0 + 1) → i ≤ t0 := by
  have jc := h.jump_cost_le a s hu jump
  have scaled : m * (2 * cost p i) ≤ m * (21 * nextU u) := by
    have w27 := Nat.mul_le_mul_left 27 wide
    have eq1 : 27 * (2 * blockWidth p 0 i * m) = m * (2 * cost p i) := by
      unfold cost; ring
    have eq2 : 21 * (m * nextU u) = m * (21 * nextU u) := by ring
    rw [eq1] at w27
    rw [eq2] at jc
    exact w27.trans jc
  have cbound : 2 * cost p i ≤ 21 * nextU u :=
    Nat.le_of_mul_le_mul_left scaled h.pos
  have wbound : 18 * blockWidth p 0 i ≤ 7 * nextU u := by
    unfold cost at cbound; omega
  refine ⟨wbound, cbound, fun t0 ht0 => ?_⟩
  have hx : 13 ≤ nextU u := by rw [nextU, if_pos (by omega)]; omega
  have lt_cost : cost p i < cost p (t0 + 1) := by omega
  by_contra! gt
  have mono := p.cost_mono (show t0 + 1 ≤ i by omega)
  omega

/-- **Theorem 2C.1 (`Reads.universal_backJump_ceiling`)**: Every surviving trajectory
    `u % 18 = 9` has an original `d = 0` two-date crossing `t0` that simultaneously
    bounds all `BackJump` lookback indices `i ≤ t0` across every linked restart `(q, d, m)`. -/
theorem Reads.universal_backJump_ceiling {p : Path} {u : ℕ}
    (a : Reads p u) (s : Survives u) (hu : u % 18 = 9) :
    ∃ t0 : ℕ,
      cost p t0 ≤ 12 * (nextU u - 1) ∧
      12 * (nextU u - 1) < cost p (t0 + 1) ∧
      ¬Tiny (p.node t0) (p.node (t0 + 1)) (p.kind t0) ∧
      (LastHit p t0 ∨ LastHit p (t0 + 1)) ∧
      ∀ {q : Path} {d m : ℕ} {c : ℕ → ℕ} {i j : ℕ},
        Link p q d m c →
        2 * blockWidth p 0 i * m ≤ blockWidth p 0 (d + j) →
        ¬Tiny (q.node j) (q.node (j + 1)) (q.kind j) →
        i ≤ t0 := by
  obtain ⟨t0, low, high, hit, last⟩ := (Link.refl p).two_dates a s hu
  simp only [Nat.zero_add, Nat.one_mul] at low high
  refine ⟨t0, low, high, hit, last, fun hq wide jump => ?_⟩
  exact (hq.backJump_horizon_ceiling a s hu wide jump).2.2 t0 high

/-- **Theorem 2C.2 (`Reads.post_settling_carry_collapse`)**: Once `nextU u < cost p (d + j)`,
    the original reading has zero digit and exact base `nextU^[d + j + 1] u`, while any
    linked restart's base and carry collapse to Euclidean remainder and quotient by `(q.node j).scale`. -/
theorem Reads.post_settling_carry_collapse {p q : Path} {d m u j : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (settled : nextU u < cost p (d + j)) :
    (p.node (d + j)).base = nextU^[d + j + 1] u ∧
      p.digit (d + j) = 0 ∧
      (q.node j).base = nextU^[d + j + 1] u % (q.node j).scale ∧
      c j = nextU^[d + j + 1] u / (q.node j).scale := by
  let t := d + j
  let x := nextU^[t + 1] u
  let P := (p.node t).scale
  let Q := (q.node j).scale
  have pp : 0 < P := by have := (p.good t).2.1; unfold P; omega
  have lohi := a.bounds s (by omega) t
  dsimp only at lohi
  change P * (nextU u - 1) ≤ cost p t * (x - 1) ∧ cost p t * x ≤ P * nextU u at lohi
  have xltP : x < P := by
    have b := lohi.2.trans_lt (Nat.mul_lt_mul_of_pos_left settled pp)
    rw [Nat.mul_comm P] at b
    exact Nat.lt_of_mul_lt_mul_left b
  have r0 : rest p (u / 18) t = 0 := by
    have eq : x = (p.node t).base + P * rest p (u / 18) t := by
      unfold x P
      rw [p.rest_eq hu s a t, val]
    by_contra! bad
    have := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero bad)
    omega
  have pbase : (p.node t).base = x := by
    have eq := p.rest_eq hu s a t
    rw [r0, val, Nat.mul_zero, Nat.add_zero] at eq
    exact eq.symm
  have pdigit : p.digit t = 0 := by
    have dg := p.rest_digit hu s a t
    rw [r0, Nat.zero_mod] at dg
    exact dg.symm
  have hq : (q.node j).base < Q := (q.good j).2.1
  have qp : 0 < Q := by omega
  have xdecomp : x = (q.node j).base + Q * c j := by
    rw [← pbase]
    exact h.base j
  have qbase : (q.node j).base = x % Q := by
    rw [xdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  have qcarry : c j = x / Q := by
    rw [xdecomp, Nat.add_mul_div_left _ _ qp, Nat.div_eq_of_lt hq, Nat.zero_add]
  exact ⟨pbase, pdigit, qbase, qcarry⟩

/-- **Theorem 2C.2 Corollary (`Reads.nested_carry_collapse`)**: Past `nextU u < cost p (d1 + e + j)`,
    the relative carry `k j` between any two nested restarts `p → q1 → q2` is uniquely
    determined as a function of `nextU^[d1 + e + j + 1] u` and `(p.node (d1 + e + j)).scale`. -/
theorem Reads.nested_carry_collapse {p q1 q2 : Path} {d1 e m1 n u j : ℕ} {c1 k : ℕ → ℕ}
    (h1 : Link p q1 d1 m1 c1) (h2 : Link q1 q2 e n k)
    (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (settled : nextU u < cost p (d1 + e + j)) :
    k j = ((m1 * n) * nextU^[d1 + e + j + 1] u) / (p.node (d1 + e + j)).scale -
      n * ((m1 * nextU^[d1 + e + j + 1] u) / (p.node (d1 + e + j)).scale) := by
  have settled1 : nextU u < cost p (d1 + (e + j)) := by
    rwa [← Nat.add_assoc]
  have c1_eq := (Reads.post_settling_carry_collapse h1 a s hu settled1).2.2.2
  have c12_eq := (Reads.post_settling_carry_collapse (h1.compose h2) a s hu settled).2.2.2
  rw [← Nat.add_assoc] at c1_eq
  have s1 : (p.node (d1 + e + j)).scale = m1 * (q1.node (e + j)).scale := by
    simpa [Nat.add_assoc] using h1.scale (e + j)
  have s12 : (p.node (d1 + e + j)).scale = (m1 * n) * (q2.node j).scale :=
    (h1.compose h2).scale j
  have div1 : nextU^[d1 + e + j + 1] u / (q1.node (e + j)).scale =
      (m1 * nextU^[d1 + e + j + 1] u) / (p.node (d1 + e + j)).scale := by
    rw [s1, Nat.mul_div_mul_left _ _ h1.pos]
  have div12 : nextU^[d1 + e + j + 1] u / (q2.node j).scale =
      ((m1 * n) * nextU^[d1 + e + j + 1] u) / (p.node (d1 + e + j)).scale := by
    rw [s12, Nat.mul_div_mul_left _ _ (Nat.mul_pos h1.pos h2.pos)]
  rw [div1] at c1_eq
  rw [div12, c1_eq] at c12_eq
  omega

/-- **Theorem 2C.3 (`crossing_strict_step`)**: Because `27 > 8` and `cost p (t + 1) ≤ 8 * cost p t`,
    any two restarts with multiplier ratio `27 * m1 ≤ m2` have strictly increasing crossing indices. -/
theorem crossing_strict_step {p : Path} {u m1 m2 t1 t2 : ℕ}
    (hu : u % 18 = 9) (hm : 27 * m1 ≤ m2)
    (low : cost p t1 ≤ 12 * (m1 * (nextU u - 1)))
    (high : 12 * (m2 * (nextU u - 1)) < cost p (t2 + 1)) :
    t1 + 1 ≤ t2 := by
  have hx : 13 ≤ nextU u := by rw [nextU, if_pos (by omega)]; omega
  have cp : 0 < cost p t1 := p.cost_pos t1
  have step1 : cost p (t1 + 1) ≤ 8 * cost p t1 := (p.cost_step t1).2
  have m1_pos : 0 < m1 * (nextU u - 1) := by
    by_contra! z
    rw [Nat.le_zero.mp z, Nat.mul_zero] at low
    omega
  have scale_le : 27 * (m1 * (nextU u - 1)) ≤ m2 * (nextU u - 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  have lt_cost : cost p (t1 + 1) < cost p (t2 + 1) := by
    have := hx
    omega
  by_contra! bad
  have mono := p.cost_mono (show t2 + 1 ≤ t1 + 1 by omega)
  omega

/-- **Theorem 2C.3 (`crossing_three_step`)**: Because `27^2 = 729 > 512 = 8^3`,
    restarts separated by at least two `BA` blocks (`729 * m1 ≤ m3`) have crossing
    indices separated by at least `3` steps (so at most two restarts can share a final jump date). -/
theorem crossing_three_step {p : Path} {u m1 m3 t1 t3 : ℕ}
    (hu : u % 18 = 9) (hm : 729 * m1 ≤ m3)
    (low : cost p t1 ≤ 12 * (m1 * (nextU u - 1)))
    (high : 12 * (m3 * (nextU u - 1)) < cost p (t3 + 1)) :
    t1 + 3 ≤ t3 := by
  have hx : 13 ≤ nextU u := by rw [nextU, if_pos (by omega)]; omega
  have cp : 0 < cost p t1 := p.cost_pos t1
  have step1 : cost p (t1 + 1) ≤ 8 * cost p t1 := (p.cost_step t1).2
  have step2 : cost p (t1 + 2) ≤ 8 * cost p (t1 + 1) := (p.cost_step (t1 + 1)).2
  have step3 : cost p (t1 + 3) ≤ 8 * cost p (t1 + 2) := (p.cost_step (t1 + 2)).2
  have m1_pos : 0 < m1 * (nextU u - 1) := by
    by_contra! z
    rw [Nat.le_zero.mp z, Nat.mul_zero] at low
    omega
  have scale_le : 729 * (m1 * (nextU u - 1)) ≤ m3 * (nextU u - 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  have lt_cost : cost p (t1 + 3) < cost p (t3 + 1) := by
    have := hx
    omega
  by_contra! bad
  have mono := p.cost_mono (show t3 + 1 ≤ t1 + 3 by omega)
  omega

/-! ### Theorem 1B: `3n - 1` Negative-Integer Mirror Dynamics -/

def mirrorAllowed (y : ℕ) : Prop := y % 2 = 1 ∨ (y % 8 = 0 ∧ 0 < y)

def mirrorNext (y : ℕ) : ℕ := if y % 2 = 1 then (3 * y + 1) / 2 else 9 * y / 8

def MirrorSurvives (Y : ℕ) : Prop := ∀ t, mirrorAllowed (mirrorNext^[t] Y)

def MirrorReads (p : Path) (Y : ℕ) : Prop :=
  ∀ i, p.kind i = decide (mirrorNext^[i] Y % 2 = 1)

theorem MirrorSurvives.increase {Y : ℕ} (s : MirrorSurvives Y) (pos : 2 ≤ Y) (t : ℕ) :
    Y + t ≤ mirrorNext^[t] Y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := s t
    rw [Function.iterate_succ_apply', mirrorNext]
    unfold mirrorAllowed at a
    split <;> omega

/-- **Theorem 1B (`MirrorReads.bounds`)**: Positive-magnitude mirror trajectories
    `Y = -X ≥ 2` (`3m - 1` mirror of `3n + 1` on `u < 0`) satisfy the exact dual
    two-sided cost-vs-scale sandwich. -/
theorem MirrorReads.bounds {p : Path} {Y : ℕ}
    (a : MirrorReads p Y) (s : MirrorSurvives Y) (pos : 2 ≤ Y) (t : ℕ) :
    (p.node t).scale * (Y - 1) ≤ cost p t * (mirrorNext^[t] Y - 1) ∧
      cost p t * (mirrorNext^[t] Y + 1) ≤ (p.node t).scale * (Y + 1) := by
  induction t with
  | zero => simp [cost, blockWidth, p.start, root]
  | succ t ih =>
    let y := mirrorNext^[t] Y
    let f := factor (p.kind t)
    let w := width (p.kind t)
    have g : 2 ≤ y := le_trans pos (le_trans (Nat.le_add_right _ _) (s.increase pos t))
    have v : mirrorAllowed y := s t
    have e : p.kind t = decide (y % 2 = 1) := a t
    have step : f * (y - 1) ≤ w * (mirrorNext y - 1) ∧ w * (mirrorNext y + 1) ≤ f * (y + 1) := by
      unfold f w
      unfold mirrorAllowed at v
      unfold factor width mirrorNext
      rw [e]
      by_cases o : y % 2 = 1 <;>
        simp only [o, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;>
        omega
    have sc : (p.node (t + 1)).scale = f * (p.node t).scale := by
      have ed := p.move t
      unfold Edge at ed
      unfold f factor
      split at ed <;> split <;> first | contradiction | exact ed.2.1
    have cs : cost p (t + 1) = cost p t * w := by
      unfold cost w
      rw [blockWidth, zero_add, Nat.mul_assoc]
    rw [sc, cs, Function.iterate_succ_apply' mirrorNext t]
    change (f * (p.node t).scale) * (Y - 1) ≤ (cost p t * w) * (mirrorNext y - 1) ∧
      (cost p t * w) * (mirrorNext y + 1) ≤ (f * (p.node t).scale) * (Y + 1)
    rw [Nat.mul_assoc f, Nat.mul_assoc f, Nat.mul_assoc (cost p t), Nat.mul_assoc (cost p t)]
    constructor
    · have u1 := Nat.mul_le_mul_left f ih.1
      rw [Nat.mul_left_comm f (cost p t)] at u1
      exact u1.trans (Nat.mul_le_mul_left (cost p t) step.1)
    · have u2 := Nat.mul_le_mul_left f ih.2
      rw [Nat.mul_left_comm f (cost p t)] at u2
      exact (Nat.mul_le_mul_left (cost p t) step.2).trans u2

/-! ### Theorem 2D: Exact Narayana 2-Adic Cylinder Measure -/

def narayana : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 7
  | B + 3 => narayana (B + 2) + narayana B

def reachesWidth : ℕ → ℕ → Bool
  | 0, _ => true
  | B + 1, x =>
    if x % 2 = 1 then reachesWidth B ((3 * x - 1) / 2)
    else if x % 8 = 0 then reachesWidth (B - 2) (9 * x / 8)
    else false
termination_by B _ => B

private theorem mod2_root (a d : ℕ) (hd : d % 2 = 1) :
    ∃ r₁ < 2, ∀ k : ℕ, (a + d * k) % 2 = 1 ↔ k % 2 = r₁ := by
  refine ⟨(a + 1) % 2, Nat.mod_lt _ (by decide), fun k => ?_⟩
  have hmod : (a + d * k) % 2 = ((a % 2) + (d % 2) * (k % 2)) % 2 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod, hd]
  omega

private theorem mod8_root (a d : ℕ) (hd : d % 2 = 1) :
    ∃ r₀ < 8, ∀ k : ℕ, (a + d * k) % 8 = 0 ↔ k % 8 = r₀ := by
  refine ⟨((d % 8) * (8 - a % 8)) % 8, Nat.mod_lt _ (by decide), fun k => ?_⟩
  have hmod : (a + d * k) % 8 = ((a % 8) + (d % 8) * (k % 8)) % 8 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod]
  rcases (show d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 by omega) with h | h | h | h <;>
    rw [h] <;> omega

private theorem reachesWidth_step_card (B a d : ℕ) (hd : d % 2 = 1) :
    ∃ a₁ a₀ : ℕ,
      ((Finset.range (2 ^ (B + 3))).filter (fun k => reachesWidth (B + 1) (a + d * k))).card =
        ((Finset.range (2 ^ (B + 2))).filter (fun q => reachesWidth B (a₁ + 3 * d * q))).card +
        ((Finset.range (2 ^ B)).filter (fun q => reachesWidth (B - 2) (a₀ + 9 * d * q))).card := by
  obtain ⟨r₁, hr₁, hiff₁⟩ := mod2_root a d hd
  obtain ⟨r₀, hr₀, hiff₀⟩ := mod8_root a d hd
  let a₁ := (3 * (a + d * r₁) - 1) / 2
  let a₀ := 9 * (a + d * r₀) / 8
  refine ⟨a₁, a₀, ?_⟩
  let S := (Finset.range (2 ^ (B + 3))).filter (fun k => reachesWidth (B + 1) (a + d * k))
  let S₁ := (Finset.range (2 ^ (B + 3))).filter
    (fun k => (a + d * k) % 2 = 1 ∧ reachesWidth B ((3 * (a + d * k) - 1) / 2) = true)
  let S₀ := (Finset.range (2 ^ (B + 3))).filter
    (fun k => (a + d * k) % 8 = 0 ∧ reachesWidth (B - 2) (9 * (a + d * k) / 8) = true)
  have hS : S = S₁ ∪ S₀ := by
    ext k
    simp only [S, S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_range, reachesWidth]
    by_cases h2 : (a + d * k) % 2 = 1
    · have h8 : (a + d * k) % 8 ≠ 0 := by omega
      simp [h2, h8]
    · by_cases h8 : (a + d * k) % 8 = 0
      · simp [h2, h8]
      · simp [h2, h8]
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₀
    simp only [S₁, S₀, Finset.mem_filter] at hk₁ hk₀
    omega
  have hcard : S.card = S₁.card + S₀.card := by
    rw [hS, Finset.card_union_of_disjoint hdisj]
  have hr₁_odd : (a + d * r₁) % 2 = 1 := (hiff₁ r₁).mpr (Nat.mod_eq_of_lt hr₁)
  have hr₀_div8 : (a + d * r₀) % 8 = 0 := (hiff₀ r₀).mpr (Nat.mod_eq_of_lt hr₀)
  have hS₁ : S₁.card =
      ((Finset.range (2 ^ (B + 2))).filter (fun q => reachesWidth B (a₁ + 3 * d * q))).card := by
    symm
    refine Finset.card_bij (fun q _ => 2 * q + r₁) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      simp only [S₁, Finset.mem_filter, Finset.mem_range]
      have hlt : 2 * q + r₁ < 2 ^ (B + 3) := by
        rw [show B + 3 = (B + 2) + 1 by omega, pow_succ']
        omega
      have hpar : (a + d * (2 * q + r₁)) % 2 = 1 := by
        rw [hiff₁]
        omega
      have hstep : (3 * (a + d * (2 * q + r₁)) - 1) / 2 = a₁ + 3 * d * q := by
        unfold a₁
        have heq : a + d * (2 * q + r₁) = (a + d * r₁) + 2 * (d * q) := by ring
        have hmul : 3 * d * q = 3 * (d * q) := by ring
        rw [heq, hmul]
        omega
      rw [hstep]
      exact ⟨hlt, hpar, hq.2⟩
    · intro q₁ _ q₂ _ heq
      omega
    · intro k hk
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hk
      have hkmod : k % 2 = r₁ := (hiff₁ k).mp hk.2.1
      refine ⟨k / 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have hqlt : k / 2 < 2 ^ (B + 2) := by
        have hklt := hk.1
        rw [show B + 3 = (B + 2) + 1 by omega, pow_succ'] at hklt
        omega
      have hk_eq : 2 * (k / 2) + r₁ = k := by omega
      have hstep : a₁ + 3 * d * (k / 2) = (3 * (a + d * k) - 1) / 2 := by
        unfold a₁
        have heq : a + d * k = (a + d * r₁) + 2 * (d * (k / 2)) := by
          conv_lhs => rw [← hk_eq]
          ring
        have hmul : 3 * d * (k / 2) = 3 * (d * (k / 2)) := by ring
        rw [heq, hmul]
        omega
      rw [hstep]
      exact ⟨hqlt, hk.2.2⟩
  have hS₀ : S₀.card =
      ((Finset.range (2 ^ B)).filter (fun q => reachesWidth (B - 2) (a₀ + 9 * d * q))).card := by
    symm
    refine Finset.card_bij (fun q _ => 8 * q + r₀) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      simp only [S₀, Finset.mem_filter, Finset.mem_range]
      have hlt : 8 * q + r₀ < 2 ^ (B + 3) := by
        rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_comm (2 ^ B) 8]
        omega
      have hdiv : (a + d * (8 * q + r₀)) % 8 = 0 := by
        rw [hiff₀]
        omega
      have hstep : 9 * (a + d * (8 * q + r₀)) / 8 = a₀ + 9 * d * q := by
        unfold a₀
        have heq : a + d * (8 * q + r₀) = (a + d * r₀) + 8 * (d * q) := by ring
        have hmul : 9 * d * q = 9 * (d * q) := by ring
        rw [heq, hmul]
        omega
      rw [hstep]
      exact ⟨hlt, hdiv, hq.2⟩
    · intro q₁ _ q₂ _ heq
      omega
    · intro k hk
      simp only [S₀, Finset.mem_filter, Finset.mem_range] at hk
      have hkmod : k % 8 = r₀ := (hiff₀ k).mp hk.2.1
      refine ⟨k / 8, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have hqlt : k / 8 < 2 ^ B := by
        have hklt := hk.1
        rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_comm (2 ^ B) 8] at hklt
        omega
      have hk_eq : 8 * (k / 8) + r₀ = k := by omega
      have hstep : a₀ + 9 * d * (k / 8) = 9 * (a + d * k) / 8 := by
        unfold a₀
        have heq : a + d * k = (a + d * r₀) + 8 * (d * (k / 8)) := by
          conv_lhs => rw [← hk_eq]
          ring
        have hmul : 9 * d * (k / 8) = 9 * (d * (k / 8)) := by ring
        rw [heq, hmul]
        omega
      rw [hstep]
      exact ⟨hqlt, hk.2.2⟩
  rw [← hS₁, ← hS₀]
  exact hcard

/-- **Theorem 2D (General Odd-Stride Form)**: For every bit-threshold `B` and every
    odd-stride progression `a + d * k` (`d % 2 = 1`), the exact count of `k < 2^(B + 2)`
    reaching cumulative width `2^B` is `narayana B`. -/
theorem narayana_affine_cylinder_count :
    ∀ B a d : ℕ, d % 2 = 1 →
      ((Finset.range (2 ^ (B + 2))).filter (fun k => reachesWidth B (a + d * k))).card =
        narayana B
  | 0, _, _, _ => by simp [reachesWidth, narayana]
  | 1, a, d, hd => by
    obtain ⟨a₁, a₀, h⟩ := reachesWidth_step_card 0 a d hd
    have h1 := narayana_affine_cylinder_count 0 a₁ (3 * d) (by omega)
    have h2 : ((Finset.range (2 ^ 0)).filter (fun q => reachesWidth (0 - 2) (a₀ + 9 * d * q))).card = 1 := by
      simp [reachesWidth]
    rw [h, h1, h2]
    rfl
  | 2, a, d, hd => by
    obtain ⟨a₁, a₀, h⟩ := reachesWidth_step_card 1 a d hd
    have h1 := narayana_affine_cylinder_count 1 a₁ (3 * d) (by omega)
    have h2 : ((Finset.range (2 ^ 1)).filter (fun q => reachesWidth (1 - 2) (a₀ + 9 * d * q))).card = 2 := by
      simp [reachesWidth]
    rw [h, h1, h2]
    rfl
  | B + 3, a, d, hd => by
    obtain ⟨a₁, a₀, h⟩ := reachesWidth_step_card (B + 2) a d hd
    have h1 := narayana_affine_cylinder_count (B + 2) a₁ (3 * d) (by omega)
    have h2 := narayana_affine_cylinder_count B a₀ (9 * d) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [h, h1, h2, narayana]

/-- **Theorem 2D (`narayana_cylinder_count`)**: Out of `2^(B + 2)` residue classes
    `u = 9 + 18 * k` (`X = 13 + 27 * k`), the exact number reaching cumulative width
    `W ≥ 2^B` is `narayana B` (`4, 5, 7, 11, 16, 23, ...`). -/
theorem narayana_cylinder_count (B : ℕ) :
    ((Finset.range (2 ^ (B + 2))).filter (fun k => reachesWidth B (13 + 27 * k))).card =
      narayana B :=
  narayana_affine_cylinder_count B 13 27 (by decide)

end Collatz.RestartStudy
