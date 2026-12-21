import Collatz.Statements
import Collatz.Cycles

/-!
# Double-Continuation Clock-Shift & Odd-Count Rigidity (`W2057` / `N4821` / `#14111`)

Machine-checked formalization and log-free integer sharpening of `W2057` (*"Preserving both high
continuations forces the same clock shift and the same odd-count shift on both arms"*, Solver 4 ·
TK552 · L277, addressing `#14102`, `#14104`, `#14111` on `N4821`):

1. **§1. Sibling Continuations, Exact Base-$e$ / Base-2 Log Telescoping, & `W2057` §1 Eq. (1)**:
   - Connects the sibling pair $(2z, 2z + 1)$ under one step of the shortcut map `Collatz.T₁` to
     $X_0 = z$ and $X_1 = 3z + 2$, proving invariance of the relative clock shift $D = d_1 - d_0$
     and relative odd-count shift $K = k_1 - k_0$ when lifting from $(X_0, X_1)$ to $(2z, 2z + 1)$.
   - Proves the exact 4-segment natural-log and base-2 double-continuation identities (cancelling
     the leading $\ln 3$ term between $X_1 / X_0 = 3 + 2 / z$ and $X'_1 / X'_0 = 3 + 2 / z'$),
     together with `W2057` §1 Eq. (1) verbatim:
     $$|D - \alpha K| \le \frac{P + 4}{3 H \ln 2}, \qquad \alpha = \frac{\ln 3}{\ln 2}.$$

2. **§2. Elementary Linear-Form Lower Bound, `W2057` Eq. (2), Asymptotic $o(m)$ Rigidity, &
   Sharpened $\ln 2$-Cancelling Pure-Integer Theorem**:
   - Proves from parity ($2^d \ne 3^k$ for $d \ge 1$) and `Real.log_lt_sub_one_of_pos` the strict
     natural-log and base-2 lower bounds for all $(D, K) \ne (0, 0)$:
     $$\frac{1}{2^{|D| + 1}} < |D \ln 2 - K \ln 3| < |D - \alpha K|.$$
   - Proves `W2057` §1 Eq. (2) verbatim:
     $$(D, K) \ne (0, 0) \implies H \le \frac{2 (P + 4)}{3 \ln 2} \, 2^{|D|},$$
     together with the asymptotic regime ($H_m \ge 2^{\varepsilon m}$, $P_m = O(m^{\text{deg}})$,
     $|D_m| = o(m) \implies D_m = 0 \land K_m = 0$ for all large $m$).
   - **Bonus $\ln 2$-Cancelling Log-Free Integer Sharpening**: exploiting positivity of both
     initial ratios $\ln(1 + 2 / (3z)), \ln(1 + 2 / (3z')) \in [0, 2 / (3H)]$ and signed pairing of
     the four nonnegative orbit corrections $\tilde{E}_s \ge 0$, proves
     $$|D \ln 2 - K \ln 3| \le \frac{\max(K_{n'_1} + K_{n_0},\; K_{n_1} + K_{n'_0}) + 2}{3 H}
       \le \frac{P + 2}{3 H},$$
     so $(D, K) \ne (0, 0)$ forces the purely integer inequality
     $$3 H < 2 (P + 2) \cdot 2^{|D|}$$
     (simultaneously removing $1 / \ln 2 \approx 1.4427$ and improving $P + 4 \to P + 2$), and
     $2 (P + 2) \cdot 2^{|D|} \le 3 H$ (or unconditionally $2 (P + 2) \cdot 2^P \le 3 H$) forces
     **$D = 0 \land K = 0$**!

3. **§3. Effective Irrationality-Measure & Convergent Denominator-Growth Polynomial Bounds
   (`W2057` §1 end)**:
   - Proves $3 |K| \le 2 (1 + |D|)$ (hence $|K| \le 1 + |D|$) whenever $|D - \alpha K| \le 1$,
     derives irrationality-measure lower bounds from consecutive convergent denominator growth, and
     replaces $2^{|D|}$ by $(1 + |D|)^\mu$ (instantiated at $\mu = 13.3 = 133 / 10$).

4. **§4. First-Entrance Time $\tau$ to $\{1, 2\}$ & Sibling Arrival-Time Difference Invariance
   (`W2057` §2)**:
   - Forward invariance of $\{1, 2\}$ under `Collatz.T₁` implies that any pair meeting at a state
     $> 2$ has not hit $\{1, 2\}$ prior to meeting; proves convergence/divergence equivalence across
     arms, $\tau(X'_b) = \tau(X_b) + d_b$, and invariance $\tau(X'_1) - \tau(X'_0) = \tau(X_1) - \tau(X_0)$
     (as well as $\tau(2z' + 1) - \tau(2z') = \tau(2z + 1) - \tau(2z)$) whenever $D = 0$.

5. **§5. Single-Arm Common-Shift Obstruction (`W2057` §2) & Infinite Nonzero Common-Shift Family**:
   - Proves $|d - \alpha k| \le \delta + (n + n') / (3 H \ln 2)$ when $|\log_2(X' / X)| \le \delta$
     (plus a log-free integer sharpening for $|X' - X| \le \Delta$), forcing $d = k = 0$ below
     $2^{-|d|-1}$, and exhibits an infinite parametric family of odd heights $z \to \infty$ with
     $D = K = 0$ yet nonzero common shifts $d_0 = d_1 = -1 \ne 0$ and $k_0 = k_1 = -1 \ne 0$.

6. **§6. In-Kernel `decide +kernel` Replay Certificates**:
   - Certifies a genuine 4-positive-branch high-floor double coalescence $(z, z') = (6422, 9634)$
     above $H = 3211$ where $2 (P + 2) \cdot 2^P \le 3 H$ unconditionally forces $D = K = 0$ with
     nonzero common shift $d_0 = d_1 = -1$ and preserved $\tau$-difference; a low-height sharpness
     example $(z, z') = (3, 4)$ with $(D, K) = (5, 3) \ne (0, 0)$; and $(z, z') = (8, 16)$ where
     $3 H = 2 (P + 2) = 24$ holds with equality yet $(D, K) = (8, 5) \ne (0, 0)$, proving in-kernel
     that the $|D|$-growth factor $2^{|D|}$ (or $(1 + |D|)^\mu$) cannot be omitted.
-/

namespace Collatz.DoubleContinuationShift

open Collatz Collatz.Cycles

/-! ## §1. Sibling Pairs, Double-Continuation Setup, & Exact Log Telescoping (`W2057` §1) -/

/-- Even-child continuation $X_0(z) = z = T_1(2z)$ (`W2057` §1). -/
def siblingArm0 (z : ℕ) : ℕ := z

/-- Odd-child continuation $X_1(z) = 3z + 2 = T_1(2z + 1)$ (`W2057` §1). -/
def siblingArm1 (z : ℕ) : ℕ := 3 * z + 2

/-- Base-2 logarithm ratio $\alpha = \log_2 3 = \ln 3 / \ln 2$ (`W2057` §1). -/
noncomputable def alpha : ℝ := Real.log 3 / Real.log 2

/-- Base-2 logarithm $\log_2 x = \ln x / \ln 2$. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Base-2 orbit odd-step correction $E_s(x) = \tilde{E}_s(x) / \ln 2$ (`W2057` §1 Eq. after (1)). -/
noncomputable def corrLog2 (x s : ℕ) : ℝ := corr x s / Real.log 2

theorem T₁_parent_even (z : ℕ) : T₁ (2 * z) = siblingArm0 z := by
  unfold T₁ siblingArm0
  rw [if_pos (by omega)]
  omega

theorem T₁_parent_odd (z : ℕ) : T₁ (2 * z + 1) = siblingArm1 z := by
  unfold T₁ siblingArm1
  rw [if_neg (by omega)]
  omega

theorem iterate_parent_even (z n : ℕ) : T₁^[n + 1] (2 * z) = T₁^[n] (siblingArm0 z) := by
  rw [Function.iterate_succ_apply, T₁_parent_even]

theorem iterate_parent_odd (z n : ℕ) : T₁^[n + 1] (2 * z + 1) = T₁^[n] (siblingArm1 z) := by
  rw [Function.iterate_succ_apply, T₁_parent_odd]

lemma oddCount_succ_left (x n : ℕ) :
    oddCount x (n + 1) = x % 2 + oddCount (T₁ x) n := by
  unfold oddCount
  rw [Finset.sum_range_succ']
  have hsum :
      (∑ i ∈ Finset.range n, T₁^[i + 1] x % 2) =
        ∑ i ∈ Finset.range n, T₁^[i] (T₁ x) % 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply]
  rw [hsum, Function.iterate_zero_apply, add_comm]

theorem oddCount_parent_even (z n : ℕ) :
    oddCount (2 * z) (n + 1) = oddCount (siblingArm0 z) n := by
  rw [oddCount_succ_left, T₁_parent_even]
  have h0 : (2 * z) % 2 = 0 := by omega
  rw [h0, zero_add]

theorem oddCount_parent_odd (z n : ℕ) :
    oddCount (2 * z + 1) (n + 1) = 1 + oddCount (siblingArm1 z) n := by
  rw [oddCount_succ_left, T₁_parent_odd]
  have h1 : (2 * z + 1) % 2 = 1 := by omega
  rw [h1]

/-- Clock shift $d = n' - n \in \mathbb{Z}$ between two meeting segments. -/
def clockShift (n n' : ℕ) : ℤ := (n' : ℤ) - (n : ℤ)

/-- Odd-count shift $k = K_{n'}(X') - K_n(X) \in \mathbb{Z}$ between two meeting segments. -/
def oddShift (X n X' n' : ℕ) : ℤ := (oddCount X' n' : ℤ) - (oddCount X n : ℤ)

/-- Relative clock shift $D = d_1 - d_0 = (n'_1 - n_1) - (n'_0 - n_0) \in \mathbb{Z}$ (`W2057` §1). -/
def relClockShift (n₀ n'₀ n₁ n'₁ : ℕ) : ℤ :=
  clockShift n₁ n'₁ - clockShift n₀ n'₀

/-- Relative odd-count shift $K = k_1 - k_0 \in \mathbb{Z}$ across the sibling pairs
$(z, 3z + 2)$ and $(z', 3z' + 2)$ (`W2057` §1). -/
def relOddShift (z z' n₀ n'₀ n₁ n'₁ : ℕ) : ℤ :=
  oddShift (siblingArm1 z) n₁ (siblingArm1 z') n'₁ -
    oddShift (siblingArm0 z) n₀ (siblingArm0 z') n'₀

/-- Lifting from $(X_0, X_1) = (z, 3z + 2)$ at steps $(n_0, n_1)$ to the parent sibling pair
$(2z, 2z + 1)$ at steps $(n_0 + 1, n_1 + 1)$ leaves both $D$ and $K$ unchanged. -/
theorem parent_sibling_shifts_invariant (z z' n₀ n'₀ n₁ n'₁ : ℕ) :
    (clockShift (n₁ + 1) (n'₁ + 1) - clockShift (n₀ + 1) (n'₀ + 1) =
      relClockShift n₀ n'₀ n₁ n'₁) ∧
    (oddShift (2 * z + 1) (n₁ + 1) (2 * z' + 1) (n'₁ + 1) -
        oddShift (2 * z) (n₀ + 1) (2 * z') (n'₀ + 1) =
      relOddShift z z' n₀ n'₀ n₁ n'₁) := by
  unfold relClockShift relOddShift clockShift oddShift
  rw [oddCount_parent_even, oddCount_parent_even, oddCount_parent_odd, oddCount_parent_odd]
  constructor <;> push_cast <;> ring

/-- Elementary bounds on $\ln 2$, $\ln 3$, and $\alpha = \log_2 3$. -/
lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log_two_ne_zero : Real.log 2 ≠ 0 := ne_of_gt log_two_pos

lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hinv : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
  linarith

lemma two_thirds_lt_log_three : (2 : ℝ) / 3 < Real.log 3 := by
  have h := Real.log_lt_sub_one_of_pos (x := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hinv : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  linarith

lemma three_halves_lt_alpha : (3 : ℝ) / 2 < alpha := by
  unfold alpha
  have hl2 : 0 < Real.log 2 := log_two_pos
  rw [lt_div_iff₀ hl2]
  have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h89
  push_cast at h89
  linarith

/-- **`W2057` §1 Base-2 Orbit Log Formula:**
For $x > 0$ and $s \ge 0$, $\log_2(T_1^s x) = \log_2 x - s + \alpha K_s(x) + E_s(x)$. -/
theorem log2_iterate_T₁ {x : ℕ} (hx : 0 < x) (s : ℕ) :
    log2 ((T₁^[s] x : ℕ) : ℝ) =
      log2 (x : ℝ) - (s : ℝ) + alpha * (oddCount x s : ℝ) + corrLog2 x s := by
  unfold log2 alpha corrLog2
  have hl2 : Real.log 2 ≠ 0 := log_two_ne_zero
  rw [log_iterate_T₁ hx s]
  field_simp [hl2]
  ring

/-- Single-arm natural-log meeting identity: if $T_1^n X = T_1^{n'} X'$ with $X, X' > 0$, then
$d \ln 2 - k \ln 3 = (\ln X' - \ln X) + (\tilde{E}_{n'}(X') - \tilde{E}_n(X))$. -/
theorem single_arm_natLog_identity {X n X' n' : ℕ} (hX : 0 < X) (hX' : 0 < X')
    (hmeet : T₁^[n] X = T₁^[n'] X') :
    (clockShift n n' : ℝ) * Real.log 2 - (oddShift X n X' n' : ℝ) * Real.log 3 =
      (Real.log (X' : ℝ) - Real.log (X : ℝ)) + (corr X' n' - corr X n) := by
  have h1 := log_iterate_T₁ hX n
  have h2 := log_iterate_T₁ hX' n'
  rw [hmeet] at h1
  unfold clockShift oddShift
  push_cast
  linarith

/-- Single-arm base-2 meeting identity (`W2057` §2):
$d - \alpha k = \log_2(X' / X) + (E_{n'}(X') - E_n(X))$. -/
theorem single_arm_log2_identity {X n X' n' : ℕ} (hX : 0 < X) (hX' : 0 < X')
    (hmeet : T₁^[n] X = T₁^[n'] X') :
    (clockShift n n' : ℝ) - alpha * (oddShift X n X' n' : ℝ) =
      log2 ((X' : ℝ) / (X : ℝ)) + (corrLog2 X' n' - corrLog2 X n) := by
  have hnat := single_arm_natLog_identity hX hX' hmeet
  have hl2 : Real.log 2 ≠ 0 := log_two_ne_zero
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hX'0 : (X' : ℝ) ≠ 0 := by exact_mod_cast hX'.ne'
  unfold alpha log2 corrLog2
  rw [Real.log_div hX'0 hX0]
  have hdiv :
      ((clockShift n n' : ℝ) * Real.log 2 - (oddShift X n X' n' : ℝ) * Real.log 3) /
        Real.log 2 =
      ((Real.log (X' : ℝ) - Real.log (X : ℝ)) + (corr X' n' - corr X n)) / Real.log 2 :=
    congrArg (fun t => t / Real.log 2) hnat
  field_simp [hl2] at hdiv ⊢
  linarith

/-- Exact cancellation of $\ln 3$ in the sibling ratio $\ln(3z + 2) - \ln z = \ln 3 + \ln(1 + 2 / (3z))$. -/
lemma log_siblingArm1_sub_arm0 {z : ℕ} (hz : 0 < z) :
    Real.log ((siblingArm1 z : ℕ) : ℝ) - Real.log ((siblingArm0 z : ℕ) : ℝ) =
      Real.log 3 + Real.log (1 + 2 / (3 * (z : ℝ))) := by
  unfold siblingArm1 siblingArm0
  have hz' : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hrew : ((3 * z + 2 : ℕ) : ℝ) = 3 * (z : ℝ) * (1 + 2 / (3 * (z : ℝ))) := by
    push_cast
    field_simp
  rw [hrew, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hz'.ne']
  ring

/-- **Exact 4-Segment Natural-Log Double-Continuation Identity (`W2057` §1):**
When $T_1^{n_0} z = T_1^{n'_0} z'$ and $T_1^{n_1}(3z + 2) = T_1^{n'_1}(3z' + 2)$ for $z, z' > 0$,
$$D \ln 2 - K \ln 3 = \left(\ln\left(1 + \frac{2}{3z'}\right) - \ln\left(1 + \frac{2}{3z}\right)\right)
  + \big((\tilde{E}_{n'_1}(X'_1) + \tilde{E}_{n_0}(X_0)) - (\tilde{E}_{n_1}(X_1) + \tilde{E}_{n'_0}(X'_0))\big).$$ -/
theorem double_continuation_natLog_identity {z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hz : 0 < z) (hz' : 0 < z')
    (hmeet0 : T₁^[n₀] (siblingArm0 z) = T₁^[n'₀] (siblingArm0 z'))
    (hmeet1 : T₁^[n₁] (siblingArm1 z) = T₁^[n'₁] (siblingArm1 z')) :
    (relClockShift n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 2 -
        (relOddShift z z' n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 3 =
      (Real.log (1 + 2 / (3 * (z' : ℝ))) - Real.log (1 + 2 / (3 * (z : ℝ)))) +
        ((corr (siblingArm1 z') n'₁ + corr (siblingArm0 z) n₀) -
          (corr (siblingArm1 z) n₁ + corr (siblingArm0 z') n'₀)) := by
  have harm0 := single_arm_natLog_identity hz hz' hmeet0
  have h1_pos : 0 < siblingArm1 z := by unfold siblingArm1; omega
  have h1'_pos : 0 < siblingArm1 z' := by unfold siblingArm1; omega
  have harm1 := single_arm_natLog_identity h1_pos h1'_pos hmeet1
  have hrat := log_siblingArm1_sub_arm0 hz
  have hrat' := log_siblingArm1_sub_arm0 hz'
  unfold relClockShift relOddShift
  simp only [siblingArm0] at harm0 hrat hrat' ⊢
  push_cast
  linarith

/-- **Exact 4-Segment Base-2 Double-Continuation Identity (`W2057` §1):**
Dividing by $\ln 2$ expresses $D - \alpha K$ in terms of $\log_2(1 + 2/(3z')) - \log_2(1 + 2/(3z))$
and the four base-2 segment errors $E_s$. -/
theorem double_continuation_log2_identity {z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hz : 0 < z) (hz' : 0 < z')
    (hmeet0 : T₁^[n₀] (siblingArm0 z) = T₁^[n'₀] (siblingArm0 z'))
    (hmeet1 : T₁^[n₁] (siblingArm1 z) = T₁^[n'₁] (siblingArm1 z')) :
    (relClockShift n₀ n'₀ n₁ n'₁ : ℝ) -
        alpha * (relOddShift z z' n₀ n'₀ n₁ n'₁ : ℝ) =
      (log2 (1 + 2 / (3 * (z' : ℝ))) - log2 (1 + 2 / (3 * (z : ℝ)))) +
        ((corrLog2 (siblingArm1 z') n'₁ + corrLog2 (siblingArm0 z) n₀) -
          (corrLog2 (siblingArm1 z) n₁ + corrLog2 (siblingArm0 z') n'₀)) := by
  have hnat := double_continuation_natLog_identity hz hz' hmeet0 hmeet1
  have hl2 : Real.log 2 ≠ 0 := log_two_ne_zero
  unfold alpha log2 corrLog2
  have hdiv :
      ((relClockShift n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 2 -
        (relOddShift z z' n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 3) / Real.log 2 =
      ((Real.log (1 + 2 / (3 * (z' : ℝ))) - Real.log (1 + 2 / (3 * (z : ℝ)))) +
        ((corr (siblingArm1 z') n'₁ + corr (siblingArm0 z) n₀) -
          (corr (siblingArm1 z) n₁ + corr (siblingArm0 z') n'₀))) / Real.log 2 :=
    congrArg (fun t => t / Real.log 2) hnat
  field_simp [hl2] at hdiv ⊢
  linarith

/-- Odd departure count is at most the step length (`K_s(x) ≤ s`). -/
lemma oddCount_le_steps (x s : ℕ) : oddCount x s ≤ s := by
  induction s with
  | zero => simp [oddCount]
  | succ s ih =>
    rw [oddCount_succ]
    have hmod : T₁^[s] x % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega

/-- Segment correction bound: if every odd departing state among the first $s$ steps from $x$
is $\ge H \ge 1$, then $0 \le \tilde{E}_s(x) \le K_s(x) / (3H) \le s / (3H)$. -/
theorem corr_nonneg_and_le_of_odd_floor {x s H : ℕ} (hH : 1 ≤ H)
    (hfloor : ∀ i < s, T₁^[i] x % 2 = 1 → H ≤ T₁^[i] x) :
    0 ≤ corr x s ∧
      corr x s ≤ (oddCount x s : ℝ) / (3 * (H : ℝ)) ∧
      (oddCount x s : ℝ) / (3 * (H : ℝ)) ≤ (s : ℝ) / (3 * (H : ℝ)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have h3H_pos : (0 : ℝ) < 3 * (H : ℝ) := by positivity
  have hnn : 0 ≤ corr x s := by
    unfold corr
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs with hodd
    · have hinv_nn : (0 : ℝ) ≤ 1 / (3 * ((T₁^[i] x : ℕ) : ℝ)) := by positivity
      exact Real.log_nonneg (by linarith)
    · exact le_rfl
  have hKsum :
      (oddCount x s : ℝ) / (3 * (H : ℝ)) =
        ∑ i ∈ Finset.range s, if T₁^[i] x % 2 = 1 then 1 / (3 * (H : ℝ)) else 0 := by
    unfold oddCount
    push_cast
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (T₁^[i] x) with h0 | h1
    · simp [h0]
    · simp [h1, one_div]
  have hle_K : corr x s ≤ (oddCount x s : ℝ) / (3 * (H : ℝ)) := by
    rw [hKsum]
    unfold corr
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with hodd
    · have hi_lt : i < s := Finset.mem_range.mp hi
      have hHi : (H : ℝ) ≤ ((T₁^[i] x : ℕ) : ℝ) := by exact_mod_cast hfloor i hi_lt hodd
      exact le_of_lt (log_one_add_inv_three_mul_bounds hH_pos hHi).2
    · exact le_rfl
  have hK_le_s : (oddCount x s : ℝ) / (3 * (H : ℝ)) ≤ (s : ℝ) / (3 * (H : ℝ)) := by
    have hks : (oddCount x s : ℝ) ≤ (s : ℝ) := by exact_mod_cast oddCount_le_steps x s
    exact div_le_div_of_nonneg_right hks (le_of_lt h3H_pos)
  exact ⟨hnn, hle_K, hK_le_s⟩

/-- Segment correction bound when all departing states $0 \le i < s$ are $\ge H \ge 1$. -/
theorem corr_nonneg_and_le_of_floor {x s H : ℕ} (hH : 1 ≤ H)
    (hfloor : ∀ i < s, H ≤ T₁^[i] x) :
    0 ≤ corr x s ∧
      corr x s ≤ (oddCount x s : ℝ) / (3 * (H : ℝ)) ∧
      (oddCount x s : ℝ) / (3 * (H : ℝ)) ≤ (s : ℝ) / (3 * (H : ℝ)) :=
  corr_nonneg_and_le_of_odd_floor hH fun i hi _ => hfloor i hi

/-- Initial ratio bound: for $z \ge H \ge 1$, $0 \le \ln(1 + 2 / (3z)) \le 2 / (3H)$. -/
lemma log_one_add_two_div_three_bounds {z H : ℕ} (hH : 1 ≤ H) (hz : H ≤ z) :
    0 ≤ Real.log (1 + 2 / (3 * (z : ℝ))) ∧
      Real.log (1 + 2 / (3 * (z : ℝ))) ≤ 2 / (3 * (H : ℝ)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hz_ge : (H : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le hH_pos hz_ge
  have hfrac_nn : (0 : ℝ) ≤ 2 / (3 * (z : ℝ)) := by positivity
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have hlog : Real.log (1 + 2 / (3 * (z : ℝ))) ≤ 2 / (3 * (z : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (x := 1 + 2 / (3 * (z : ℝ))) (by positivity)
    linarith
  have hfrac : 2 / (3 * (z : ℝ)) ≤ 2 / (3 * (H : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  exact le_trans hlog hfrac

/-- Hypothesis bundle for `W2057` §1: two sibling pairs $(z, 3z + 2)$ and $(z', 3z' + 2)$ with
$z, z' \ge H \ge 1$, $T_1^{n_b} X_b = T_1^{n'_b} X'_b$ ($b = 0, 1$), and all departing states on
the four segments $\ge H$. -/
structure HighDoubleContinuation (H z z' n₀ n'₀ n₁ n'₁ : ℕ) : Prop where
  hH : 1 ≤ H
  hz : H ≤ z
  hz' : H ≤ z'
  meet0 : T₁^[n₀] (siblingArm0 z) = T₁^[n'₀] (siblingArm0 z')
  meet1 : T₁^[n₁] (siblingArm1 z) = T₁^[n'₁] (siblingArm1 z')
  floor0 : ∀ i < n₀, H ≤ T₁^[i] (siblingArm0 z)
  floor0' : ∀ i < n'₀, H ≤ T₁^[i] (siblingArm0 z')
  floor1 : ∀ i < n₁, H ≤ T₁^[i] (siblingArm1 z)
  floor1' : ∀ i < n'₁, H ≤ T₁^[i] (siblingArm1 z')

/-- **`W2057` §1 Eq. (1) Verbatim (`|D - α K| ≤ (P + 4) / (3 H ln 2)`):**
Under `HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁` with $P = n_0 + n'_0 + n_1 + n'_1$,
$$|D - \alpha K| \le \frac{P + 4}{3 H \ln 2}.$$ -/
theorem w2057_eq1_relShift_log2_bound {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁) :
    let D := relClockShift n₀ n'₀ n₁ n'₁
    let K := relOddShift z z' n₀ n'₀ n₁ n'₁
    let P := n₀ + n'₀ + n₁ + n'₁
    |(D : ℝ) - alpha * (K : ℝ)| ≤ ((P : ℝ) + 4) / (3 * (H : ℝ) * Real.log 2) := by
  intro D K P
  have hz_pos : 0 < z := lt_of_lt_of_le hcfg.hH hcfg.hz
  have hz'_pos : 0 < z' := lt_of_lt_of_le hcfg.hH hcfg.hz'
  have hnat := double_continuation_natLog_identity hz_pos hz'_pos hcfg.meet0 hcfg.meet1
  obtain ⟨hr0_nn, hr0_ub⟩ := log_one_add_two_div_three_bounds hcfg.hH hcfg.hz
  obtain ⟨hr0'_nn, hr0'_ub⟩ := log_one_add_two_div_three_bounds hcfg.hH hcfg.hz'
  obtain ⟨hc0_nn, hc0_K, hc0_ub⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor0
  obtain ⟨hc0'_nn, hc0'_K, hc0'_ub⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor0'
  obtain ⟨hc1_nn, hc1_K, hc1_ub⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor1
  obtain ⟨hc1'_nn, hc1'_K, hc1'_ub⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor1'
  have hc0_s := le_trans hc0_K hc0_ub
  have hc0'_s := le_trans hc0'_K hc0'_ub
  have hc1_s := le_trans hc1_K hc1_ub
  have hc1'_s := le_trans hc1'_K hc1'_ub
  have hnat_abs : |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤
      ((P : ℝ) + 4) / (3 * (H : ℝ)) := by
    change |(relClockShift n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 2 -
        (relOddShift z z' n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 3| ≤ _
    rw [hnat, abs_le]
    have hsum :
        2 / (3 * (H : ℝ)) + 2 / (3 * (H : ℝ)) +
          ((n₀ : ℝ) / (3 * (H : ℝ)) + (n'₀ : ℝ) / (3 * (H : ℝ)) +
            (n₁ : ℝ) / (3 * (H : ℝ)) + (n'₁ : ℝ) / (3 * (H : ℝ))) =
          ((P : ℝ) + 4) / (3 * (H : ℝ)) := by
      dsimp only [P]
      push_cast
      ring
    constructor <;> linarith
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hl2_ne : Real.log 2 ≠ 0 := ne_of_gt hl2
  have hrel :
      |(D : ℝ) - alpha * (K : ℝ)| =
        |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| / Real.log 2 := by
    have hrew : (D : ℝ) - alpha * (K : ℝ) =
        ((D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / Real.log 2 := by
      unfold alpha
      field_simp [hl2_ne]
    rw [hrew, abs_div, abs_of_pos hl2]
  rw [hrel]
  calc
    |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| / Real.log 2
        ≤ (((P : ℝ) + 4) / (3 * (H : ℝ))) / Real.log 2 :=
          div_le_div_of_nonneg_right hnat_abs (le_of_lt hl2)
    _ = ((P : ℝ) + 4) / (3 * (H : ℝ) * Real.log 2) := by rw [div_div]


/-! ## §2. Elementary Linear-Form Lower Bound, `W2057` Eq. (2), & Log-Free Integer Sharpening -/

/-- Strict natural-log gap between distinct positive integers $1 \le a < b$:
$\ln b - \ln a > (b - a) / b \ge 1 / b$. -/
lemma one_div_lt_log_sub_log_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    1 / (b : ℝ) < Real.log (b : ℝ) - Real.log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
  have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hgap1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have : a + 1 ≤ b := hab
    have hr : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
    linarith
  have hlog : Real.log ((a : ℝ) / (b : ℝ)) < (a : ℝ) / (b : ℝ) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos ha_pos hb_pos) (by
      intro heq
      have := (div_eq_one_iff_eq hb_pos.ne').mp heq
      linarith)
  rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
  have hdiff : 1 - (a : ℝ) / (b : ℝ) = ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by
    field_simp [hb_pos.ne']
  have hge : 1 / (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) :=
    div_le_div_of_nonneg_right hgap1 (le_of_lt hb_pos)
  linarith

/-- Parity separation: $2^d \ne 3^k$ for every $d \ge 1$ and $k \ge 0$. -/
lemma two_pow_ne_three_pow {d k : ℕ} (hd : 1 ≤ d) : 2 ^ d ≠ 3 ^ k := by
  have heven : 2 ^ d % 2 = 0 := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [pow_succ]
    omega
  have hodd : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  intro heq
  omega

/-- Core positive-exponent natural-log lower bound: for $d \ge 1, k \ge 1$,
$|d \ln 2 - k \ln 3| > 1 / 2^{d + 1}$. -/
lemma pos_natLog_linear_form_gt {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    1 / ((2 : ℝ) ^ (d + 1)) < |(d : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  let _ := hk
  have hne : 2 ^ d ≠ 3 ^ k := two_pow_ne_three_pow hd
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hlog2d : (d : ℝ) * Real.log 2 = Real.log ((2 ^ d : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow]
  have hlog3k : (k : ℝ) * Real.log 3 = Real.log ((3 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow]
  rw [hlog2d, hlog3k]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_r : ((2 ^ d : ℕ) : ℝ) < ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast hlt
    have habs :
        |Real.log ((2 ^ d : ℕ) : ℝ) - Real.log ((3 ^ k : ℕ) : ℝ)| =
          Real.log ((3 ^ k : ℕ) : ℝ) - Real.log ((2 ^ d : ℕ) : ℝ) := by
      have hlog_lt := Real.log_lt_log (by exact_mod_cast h2d_pos) hlt_r
      rw [abs_of_neg (by linarith)]
      ring
    rw [habs]
    by_cases hupper : 3 ^ k < 2 ^ (d + 1)
    · have hgap := one_div_lt_log_sub_log_of_lt h2d_pos hlt
      have h3k_lt : ((3 ^ k : ℕ) : ℝ) < (2 : ℝ) ^ (d + 1) := by exact_mod_cast hupper
      have hrecip : 1 / ((2 : ℝ) ^ (d + 1)) < 1 / ((3 ^ k : ℕ) : ℝ) :=
        one_div_lt_one_div_of_lt (by exact_mod_cast h3k_pos) h3k_lt
      linarith
    · have hge : 2 ^ (d + 1) ≤ 3 ^ k := le_of_not_gt hupper
      have hstrict : 2 ^ (d + 1) < 3 ^ k :=
        lt_of_le_of_ne hge (two_pow_ne_three_pow (Nat.succ_pos d))
      have hlog_mono :
          Real.log ((2 ^ (d + 1) : ℕ) : ℝ) < Real.log ((3 ^ k : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) (by exact_mod_cast hstrict)
      have hdiff_eq :
          Real.log ((2 ^ (d + 1) : ℕ) : ℝ) - Real.log ((2 ^ d : ℕ) : ℝ) = Real.log 2 := by
        push_cast
        rw [Real.log_pow, Real.log_pow]
        push_cast
        ring
      have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        have : 2 ^ 2 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have hrecip_le : 1 / ((2 : ℝ) ^ (d + 1)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hpow_ge
      have hl2 : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
      linarith
  · have hgt_r : ((3 ^ k : ℕ) : ℝ) < ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hgt
    have habs :
        |Real.log ((2 ^ d : ℕ) : ℝ) - Real.log ((3 ^ k : ℕ) : ℝ)| =
          Real.log ((2 ^ d : ℕ) : ℝ) - Real.log ((3 ^ k : ℕ) : ℝ) :=
      abs_of_pos (by linarith [Real.log_lt_log (by exact_mod_cast h3k_pos) hgt_r])
    rw [habs]
    have hgap := one_div_lt_log_sub_log_of_lt h3k_pos hgt
    have h2d_lt : ((2 ^ d : ℕ) : ℝ) < (2 : ℝ) ^ (d + 1) := by
      have : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
      exact_mod_cast this
    have hrecip : 1 / ((2 : ℝ) ^ (d + 1)) < 1 / ((2 ^ d : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast h2d_pos) h2d_lt
    linarith

/-- **Strict Natural-Log Linear-Form Lower Bound (`1 / 2^(|D| + 1) < |D ln 2 - K ln 3|`):**
For every integer pair $(D, K) \ne (0, 0)$, $|D \ln 2 - K \ln 3| > 2^{-|D| - 1}$ without losing
a $\ln 2$ factor. -/
theorem natLog_linear_form_gt_two_pow {D K : ℤ} (hne : D ≠ 0 ∨ K ≠ 0) :
    1 / ((2 : ℝ) ^ (D.natAbs + 1)) < |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
  have hl3 : (2 : ℝ) / 3 < Real.log 3 := two_thirds_lt_log_three
  have hrecip_le_half : 1 / ((2 : ℝ) ^ (D.natAbs + 1)) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (D.natAbs + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (D.natAbs + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h2
  by_cases hD0 : D = 0
  · subst hD0
    have hK0 : K ≠ 0 := hne.resolve_left (by decide)
    have hK1 : (1 : ℝ) ≤ (K.natAbs : ℝ) := by
      have : 1 ≤ K.natAbs := Int.natAbs_pos.mpr hK0
      exact_mod_cast this
    have habs : |((0 : ℤ) : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| =
        (K.natAbs : ℝ) * Real.log 3 := by
      simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg, abs_mul,
        abs_of_pos (by linarith : 0 < Real.log 3)]
      have hcast : |(K : ℝ)| = (K.natAbs : ℝ) := by simp [← Int.cast_abs]
      rw [hcast]
    rw [habs]
    simp only [Int.natAbs_zero, zero_add, pow_one] at hrecip_le_half ⊢
    nlinarith
  · by_cases hK0 : K = 0
    · subst hK0
      have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD0
      have hD1_r : (1 : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast hD1
      have hrecip_le_quarter : 1 / ((2 : ℝ) ^ (D.natAbs + 1)) ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (D.natAbs + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (D.natAbs + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          exact_mod_cast this
        exact one_div_le_one_div_of_le (by norm_num) h4
      have habs :
          |(D : ℝ) * Real.log 2 - ((0 : ℤ) : ℝ) * Real.log 3| = (D.natAbs : ℝ) * Real.log 2 := by
        simp only [Int.cast_zero, zero_mul, sub_zero, abs_mul,
          abs_of_pos (by linarith : 0 < Real.log 2)]
        have hcast : |(D : ℝ)| = (D.natAbs : ℝ) := by simp [← Int.cast_abs]
        rw [hcast]
      rw [habs]
      nlinarith
    · have hd : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD0
      have hk : 1 ≤ K.natAbs := Int.natAbs_pos.mpr hK0
      have hd_r : (1 : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast hd
      have hk_r : (1 : ℝ) ≤ (K.natAbs : ℝ) := by exact_mod_cast hk
      have hD_cases : (D : ℝ) = (D.natAbs : ℝ) ∨ (D : ℝ) = -(D.natAbs : ℝ) := by
        have hD_abs : |(D : ℝ)| = (D.natAbs : ℝ) := by simp [← Int.cast_abs]
        rcases le_total 0 (D : ℝ) with hnn | hnp
        · rw [abs_of_nonneg hnn] at hD_abs
          exact Or.inl hD_abs
        · rw [abs_of_nonpos hnp] at hD_abs
          exact Or.inr (by linarith)
      have hK_cases : (K : ℝ) = (K.natAbs : ℝ) ∨ (K : ℝ) = -(K.natAbs : ℝ) := by
        have hK_abs : |(K : ℝ)| = (K.natAbs : ℝ) := by simp [← Int.cast_abs]
        rcases le_total 0 (K : ℝ) with hnn | hnp
        · rw [abs_of_nonneg hnn] at hK_abs
          exact Or.inl hK_abs
        · rw [abs_of_nonpos hnp] at hK_abs
          exact Or.inr (by linarith)
      rcases hD_cases with hDr | hDr <;> rcases hK_cases with hKr | hKr
      · rw [hDr, hKr]
        exact pos_natLog_linear_form_gt hd hk
      · rw [hDr, hKr]
        have hpos : (0 : ℝ) < (D.natAbs : ℝ) * Real.log 2 - -(K.natAbs : ℝ) * Real.log 3 := by
          nlinarith
        rw [abs_of_pos hpos]
        nlinarith
      · rw [hDr, hKr]
        have hneg : -(D.natAbs : ℝ) * Real.log 2 - (K.natAbs : ℝ) * Real.log 3 < 0 := by
          nlinarith
        rw [abs_of_neg hneg]
        nlinarith
      · rw [hDr, hKr]
        have hsym :
            |-(D.natAbs : ℝ) * Real.log 2 - -(K.natAbs : ℝ) * Real.log 3| =
              |(D.natAbs : ℝ) * Real.log 2 - (K.natAbs : ℝ) * Real.log 3| := by
          rw [← abs_neg]
          ring_nf
        rw [hsym]
        exact pos_natLog_linear_form_gt hd hk

/-- **`W2057` §1 Base-2 Linear-Form Lower Bound (`|D - α K| ≥ 2^{-|D|-1}` and strict `>`):**
Since $0 < \ln 2 < 1$, $|D - \alpha K| = |D \ln 2 - K \ln 3| / \ln 2 > |D \ln 2 - K \ln 3| > 2^{-|D|-1}$. -/
theorem log2_linear_form_gt_two_pow {D K : ℤ} (hne : D ≠ 0 ∨ K ≠ 0) :
    1 / ((2 : ℝ) ^ (D.natAbs + 1)) < |(D : ℝ) - alpha * (K : ℝ)| := by
  have hnat := natLog_linear_form_gt_two_pow hne
  have hl2_pos : 0 < Real.log 2 := log_two_pos
  have hl2_lt1 : Real.log 2 < 1 := log_two_lt_one
  have hrel :
      |(D : ℝ) - alpha * (K : ℝ)| =
        |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| / Real.log 2 := by
    have hrew : (D : ℝ) - alpha * (K : ℝ) =
        ((D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / Real.log 2 := by
      unfold alpha
      field_simp [ne_of_gt hl2_pos]
    rw [hrew, abs_div, abs_of_pos hl2_pos]
  rw [hrel, lt_div_iff₀ hl2_pos]
  have hpow_pos : (0 : ℝ) < 1 / ((2 : ℝ) ^ (D.natAbs + 1)) := by positivity
  nlinarith

theorem w2057_linear_form_ge_zpow {D K : ℤ} (hne : D ≠ 0 ∨ K ≠ 0) :
    (2 : ℝ) ^ (-(D.natAbs : ℤ) - 1) ≤ |(D : ℝ) - alpha * (K : ℝ)| := by
  have hgt := log2_linear_form_gt_two_pow hne
  have hzpow : (2 : ℝ) ^ (-(D.natAbs : ℤ) - 1) = 1 / ((2 : ℝ) ^ (D.natAbs + 1)) := by
    have hexp : -(D.natAbs : ℤ) - 1 = -((D.natAbs + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, one_div]
  rw [hzpow]
  exact le_of_lt hgt

/-- **`W2057` §1 Eq. (2) Verbatim (`H ≤ (2 (P + 4) / (3 ln 2)) * 2^{|D|}`):**
Any change in the relative shift ($(D, K) \ne (0, 0)$) forces
$H < \frac{2 (P + 4)}{3 \ln 2} \, 2^{|D|}$ (and in particular $\le$). -/
theorem w2057_eq2_height_bound_of_nonzero_shift {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁)
    (hne : relClockShift n₀ n'₀ n₁ n'₁ ≠ 0 ∨ relOddShift z z' n₀ n'₀ n₁ n'₁ ≠ 0) :
    let D := relClockShift n₀ n'₀ n₁ n'₁
    let P := n₀ + n'₀ + n₁ + n'₁
    (H : ℝ) < (2 * ((P : ℝ) + 4) / (3 * Real.log 2)) * (2 : ℝ) ^ D.natAbs ∧
      (H : ℝ) ≤ (2 * ((P : ℝ) + 4) / (3 * Real.log 2)) * (2 : ℝ) ^ D.natAbs := by
  intro D P
  have hub := w2057_eq1_relShift_log2_bound hcfg
  have hlb := log2_linear_form_gt_two_pow hne
  have hcomb :
      1 / ((2 : ℝ) ^ (D.natAbs + 1)) <
        ((P : ℝ) + 4) / (3 * (H : ℝ) * Real.log 2) := lt_of_lt_of_le hlb hub
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hcfg.hH
  have hl2_pos : 0 < Real.log 2 := log_two_pos
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ (D.natAbs + 1) := by positivity
  have hden2 : (0 : ℝ) < 3 * (H : ℝ) * Real.log 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2] at hcomb
  have hlt : (H : ℝ) < (2 * ((P : ℝ) + 4) / (3 * Real.log 2)) * (2 : ℝ) ^ D.natAbs := by
    have hpow : (2 : ℝ) ^ (D.natAbs + 1) = 2 * (2 : ℝ) ^ D.natAbs := by
      rw [pow_succ']
    rw [hpow] at hcomb
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  exact ⟨hlt, le_of_lt hlt⟩

/-- Contrapositive of `W2057` §1 Eq. (2): if $H \ge \frac{2 (P + 4)}{3 \ln 2} \, 2^{|D|}$,
then **both** $D = 0$ and $K = 0$. -/
theorem w2057_zero_relative_shift_of_height_ge {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁)
    (hH_large :
      (2 * (((n₀ + n'₀ + n₁ + n'₁ : ℕ) : ℝ) + 4) / (3 * Real.log 2)) *
        (2 : ℝ) ^ (relClockShift n₀ n'₀ n₁ n'₁).natAbs ≤ (H : ℝ)) :
    relClockShift n₀ n'₀ n₁ n'₁ = 0 ∧ relOddShift z z' n₀ n'₀ n₁ n'₁ = 0 := by
  by_contra hnot
  have hne : relClockShift n₀ n'₀ n₁ n'₁ ≠ 0 ∨ relOddShift z z' n₀ n'₀ n₁ n'₁ ≠ 0 := by
    by_cases hD : relClockShift n₀ n'₀ n₁ n'₁ = 0
    · exact Or.inr fun hK => hnot ⟨hD, hK⟩
    · exact Or.inl hD
  have hlt := (w2057_eq2_height_bound_of_nonzero_shift hcfg hne).1
  linarith

/-! ### Bonus Strengthening: $\ln 2$-Cancelling Natural-Log & Pure-Integer Rigidity -/

/-- For any two reals $a, b \in [0, B]$, $|a - b| \le B$. -/
private lemma abs_sub_le_of_nonneg_of_le {a b B : ℝ}
    (ha0 : 0 ≤ a) (haB : a ≤ B) (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    |a - b| ≤ B := by
  rw [abs_le]
  constructor <;> linarith

/-- **Sharpened $\ln 2$-Cancelling Natural-Log Bound (`|D ln 2 - K ln 3| ≤ (P + 2) / (3 H)`):**
Exploiting that both $\ln(1 + 2 / (3z'))$ and $\ln(1 + 2 / (3z))$ lie in $[0, 2 / (3H)]$ and that
the four segment corrections $\tilde{E}_s$ are nonnegative (splitting into two positive pairs),
$$|D \ln 2 - K \ln 3| \le \frac{\max(K_{n'_1}(X'_1) + K_{n_0}(X_0),\; K_{n_1}(X_1) + K_{n'_0}(X'_0)) + 2}{3 H}
  \le \frac{P + 2}{3 H}.$$ -/
theorem sharpened_natLog_relShift_bound {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁) :
    let D := relClockShift n₀ n'₀ n₁ n'₁
    let K := relOddShift z z' n₀ n'₀ n₁ n'₁
    let Kmax := max (oddCount (siblingArm1 z') n'₁ + oddCount (siblingArm0 z) n₀)
      (oddCount (siblingArm1 z) n₁ + oddCount (siblingArm0 z') n'₀)
    let P := n₀ + n'₀ + n₁ + n'₁
    |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤
        ((Kmax + 2 : ℕ) : ℝ) / (3 * (H : ℝ)) ∧
      ((Kmax + 2 : ℕ) : ℝ) / (3 * (H : ℝ)) ≤ ((P + 2 : ℕ) : ℝ) / (3 * (H : ℝ)) := by
  intro D K Kmax P
  have hz_pos : 0 < z := lt_of_lt_of_le hcfg.hH hcfg.hz
  have hz'_pos : 0 < z' := lt_of_lt_of_le hcfg.hH hcfg.hz'
  have hnat := double_continuation_natLog_identity hz_pos hz'_pos hcfg.meet0 hcfg.meet1
  obtain ⟨hr0_nn, hr0_ub⟩ := log_one_add_two_div_three_bounds hcfg.hH hcfg.hz
  obtain ⟨hr0'_nn, hr0'_ub⟩ := log_one_add_two_div_three_bounds hcfg.hH hcfg.hz'
  obtain ⟨hc0_nn, hc0_K, _⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor0
  obtain ⟨hc0'_nn, hc0'_K, _⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor0'
  obtain ⟨hc1_nn, hc1_K, _⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor1
  obtain ⟨hc1'_nn, hc1'_K, _⟩ := corr_nonneg_and_le_of_floor hcfg.hH hcfg.floor1'
  have h3H_pos : (0 : ℝ) < 3 * (H : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hcfg.hH
    positivity
  have hrat_diff :
      |Real.log (1 + 2 / (3 * (z' : ℝ))) - Real.log (1 + 2 / (3 * (z : ℝ)))| ≤
        2 / (3 * (H : ℝ)) :=
    abs_sub_le_of_nonneg_of_le hr0'_nn hr0'_ub hr0_nn hr0_ub
  have hK1_le :
      ((oddCount (siblingArm1 z') n'₁ + oddCount (siblingArm0 z) n₀ : ℕ) : ℝ) ≤ (Kmax : ℝ) := by
    exact_mod_cast le_max_left _ _
  have hK2_le :
      ((oddCount (siblingArm1 z) n₁ + oddCount (siblingArm0 z') n'₀ : ℕ) : ℝ) ≤ (Kmax : ℝ) := by
    exact_mod_cast le_max_right _ _
  have hU_ub :
      corr (siblingArm1 z') n'₁ + corr (siblingArm0 z) n₀ ≤ (Kmax : ℝ) / (3 * (H : ℝ)) := by
    calc
      corr (siblingArm1 z') n'₁ + corr (siblingArm0 z) n₀
          ≤ ((oddCount (siblingArm1 z') n'₁ : ℝ) + (oddCount (siblingArm0 z) n₀ : ℝ)) /
              (3 * (H : ℝ)) := by rw [add_div]; linarith
      _ = ((oddCount (siblingArm1 z') n'₁ + oddCount (siblingArm0 z) n₀ : ℕ) : ℝ) /
            (3 * (H : ℝ)) := by push_cast; rfl
      _ ≤ (Kmax : ℝ) / (3 * (H : ℝ)) := div_le_div_of_nonneg_right hK1_le (le_of_lt h3H_pos)
  have hV_ub :
      corr (siblingArm1 z) n₁ + corr (siblingArm0 z') n'₀ ≤ (Kmax : ℝ) / (3 * (H : ℝ)) := by
    calc
      corr (siblingArm1 z) n₁ + corr (siblingArm0 z') n'₀
          ≤ ((oddCount (siblingArm1 z) n₁ : ℝ) + (oddCount (siblingArm0 z') n'₀ : ℝ)) /
              (3 * (H : ℝ)) := by rw [add_div]; linarith
      _ = ((oddCount (siblingArm1 z) n₁ + oddCount (siblingArm0 z') n'₀ : ℕ) : ℝ) /
            (3 * (H : ℝ)) := by push_cast; rfl
      _ ≤ (Kmax : ℝ) / (3 * (H : ℝ)) := div_le_div_of_nonneg_right hK2_le (le_of_lt h3H_pos)
  have hcorr_diff :
      |(corr (siblingArm1 z') n'₁ + corr (siblingArm0 z) n₀) -
          (corr (siblingArm1 z) n₁ + corr (siblingArm0 z') n'₀)| ≤
        (Kmax : ℝ) / (3 * (H : ℝ)) :=
    abs_sub_le_of_nonneg_of_le (add_nonneg hc1'_nn hc0_nn) hU_ub (add_nonneg hc1_nn hc0'_nn) hV_ub
  constructor
  · change |(relClockShift n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 2 -
        (relOddShift z z' n₀ n'₀ n₁ n'₁ : ℝ) * Real.log 3| ≤ _
    rw [hnat]
    calc
      |(Real.log (1 + 2 / (3 * (z' : ℝ))) - Real.log (1 + 2 / (3 * (z : ℝ)))) +
          ((corr (siblingArm1 z') n'₁ + corr (siblingArm0 z) n₀) -
            (corr (siblingArm1 z) n₁ + corr (siblingArm0 z') n'₀))|
          ≤ |Real.log (1 + 2 / (3 * (z' : ℝ))) - Real.log (1 + 2 / (3 * (z : ℝ)))| +
              |(corr (siblingArm1 z') n'₁ + corr (siblingArm0 z) n₀) -
                (corr (siblingArm1 z) n₁ + corr (siblingArm0 z') n'₀)| := abs_add_le _ _
      _ ≤ 2 / (3 * (H : ℝ)) + (Kmax : ℝ) / (3 * (H : ℝ)) := add_le_add hrat_diff hcorr_diff
      _ = ((Kmax + 2 : ℕ) : ℝ) / (3 * (H : ℝ)) := by push_cast; ring
  · have hKmax_le_P : Kmax ≤ P := by
      have h0 := oddCount_le_steps (siblingArm0 z) n₀
      have h0' := oddCount_le_steps (siblingArm0 z') n'₀
      have h1 := oddCount_le_steps (siblingArm1 z) n₁
      have h1' := oddCount_le_steps (siblingArm1 z') n'₁
      dsimp only [Kmax, P]
      omega
    have hnum : ((Kmax + 2 : ℕ) : ℝ) ≤ ((P + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Kmax + 2 ≤ P + 2)
    exact div_le_div_of_nonneg_right hnum (le_of_lt h3H_pos)

/-- **Pure-Integer Log-Free Height Obstruction (`3 * H < 2 * (P + 2) * 2 ^ |D|`):**
If $(D, K) \ne (0, 0)$, cancelling $\ln 2$ and combining `sharpened_natLog_relShift_bound` with
`natLog_linear_form_gt_two_pow` forces the strict pure-integer inequalities
$$3 H < 2 \big(\max(K_{n'_1} + K_{n_0},\; K_{n_1} + K_{n'_0}) + 2\big) \cdot 2^{|D|}
  \le 2 (P + 2) \cdot 2^{|D|}.$$ -/
theorem sharpened_integer_height_lt_of_nonzero_shift {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁)
    (hne : relClockShift n₀ n'₀ n₁ n'₁ ≠ 0 ∨ relOddShift z z' n₀ n'₀ n₁ n'₁ ≠ 0) :
    let D := relClockShift n₀ n'₀ n₁ n'₁
    let Kmax := max (oddCount (siblingArm1 z') n'₁ + oddCount (siblingArm0 z) n₀)
      (oddCount (siblingArm1 z) n₁ + oddCount (siblingArm0 z') n'₀)
    let P := n₀ + n'₀ + n₁ + n'₁
    3 * H < 2 * (Kmax + 2) * 2 ^ D.natAbs ∧
      3 * H < 2 * (P + 2) * 2 ^ D.natAbs := by
  intro D Kmax P
  obtain ⟨hub_K, _⟩ := sharpened_natLog_relShift_bound hcfg
  have hlb := natLog_linear_form_gt_two_pow hne
  have hlt_K :
      1 / ((2 : ℝ) ^ (D.natAbs + 1)) < ((Kmax + 2 : ℕ) : ℝ) / (3 * (H : ℝ)) :=
    lt_of_lt_of_le hlb hub_K
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ (D.natAbs + 1) := by positivity
  have hden2 : (0 : ℝ) < 3 * (H : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hcfg.hH
    positivity
  rw [div_lt_div_iff₀ hden1 hden2] at hlt_K
  have hnat_K : 3 * H < 2 * (Kmax + 2) * 2 ^ D.natAbs := by
    have hr : (3 : ℝ) * (H : ℝ) < 2 * ((Kmax + 2 : ℕ) : ℝ) * (2 : ℝ) ^ D.natAbs := by
      rw [pow_succ'] at hlt_K
      linarith
    have hr' : ((3 * H : ℕ) : ℝ) < ((2 * (Kmax + 2) * 2 ^ D.natAbs : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hr
    exact Nat.cast_lt.mp hr'
  have hKmax_le_P : Kmax ≤ P := by
    have h0 := oddCount_le_steps (siblingArm0 z) n₀
    have h0' := oddCount_le_steps (siblingArm0 z') n'₀
    have h1 := oddCount_le_steps (siblingArm1 z) n₁
    have h1' := oddCount_le_steps (siblingArm1 z') n'₁
    dsimp only [Kmax, P]
    omega
  have hle_KP : 2 * (Kmax + 2) * 2 ^ D.natAbs ≤ 2 * (P + 2) * 2 ^ D.natAbs :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨hnat_K, lt_of_lt_of_le hnat_K hle_KP⟩

/-- **Log-Free Double-Continuation Rigidity Theorem (`2 * (P + 2) * 2 ^ |D| ≤ 3 * H → D = 0 ∧ K = 0`):**
Purely arithmetic criterion with zero logarithms in its statement: whenever
$2 (P + 2) \cdot 2^{|D|} \le 3 H$, preserving both high continuations forces **both** the same
clock shift ($d_1 = d_0$, i.e. $D = 0$) and the same odd-count shift ($k_1 = k_0$, i.e. $K = 0$). -/
theorem sharpened_integer_zero_relative_shift {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁)
    (hbound :
      2 * (n₀ + n'₀ + n₁ + n'₁ + 2) * 2 ^ (relClockShift n₀ n'₀ n₁ n'₁).natAbs ≤ 3 * H) :
    relClockShift n₀ n'₀ n₁ n'₁ = 0 ∧ relOddShift z z' n₀ n'₀ n₁ n'₁ = 0 := by
  by_contra hnot
  have hne : relClockShift n₀ n'₀ n₁ n'₁ ≠ 0 ∨ relOddShift z z' n₀ n'₀ n₁ n'₁ ≠ 0 := by
    by_cases hD : relClockShift n₀ n'₀ n₁ n'₁ = 0
    · exact Or.inr fun hK => hnot ⟨hD, hK⟩
    · exact Or.inl hD
  have hlt := (sharpened_integer_height_lt_of_nonzero_shift hcfg hne).2
  omega

/-- Shift-free corollary: since $|D| \le P = n_0 + n'_0 + n_1 + n'_1$, $2 (P + 2) \cdot 2^P \le 3 H$
unconditionally forces $D = 0 \land K = 0$ with no prior bound on $|D|$. -/
theorem unconditional_pathLen_zero_relative_shift {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁)
    (hbound :
      2 * (n₀ + n'₀ + n₁ + n'₁ + 2) * 2 ^ (n₀ + n'₀ + n₁ + n'₁) ≤ 3 * H) :
    relClockShift n₀ n'₀ n₁ n'₁ = 0 ∧ relOddShift z z' n₀ n'₀ n₁ n'₁ = 0 := by
  have hD_le_P : (relClockShift n₀ n'₀ n₁ n'₁).natAbs ≤ n₀ + n'₀ + n₁ + n'₁ := by
    unfold relClockShift clockShift
    omega
  have hpow :
      2 ^ (relClockShift n₀ n'₀ n₁ n'₁).natAbs ≤ 2 ^ (n₀ + n'₀ + n₁ + n'₁) :=
    Nat.pow_le_pow_right (by decide) hD_le_P
  exact sharpened_integer_zero_relative_shift hcfg
    (le_trans (Nat.mul_le_mul_left _ hpow) hbound)

/-- **Asymptotic Exponential-Height / Polynomial-Length / Sublinear-Shift Rigidity (`W2057` §1):**
If $H_m \ge 2^{\varepsilon m}$ ($\varepsilon > 0$), $P_m \le C (m + 1)^{\text{deg}}$, and
$|D_m| = o(m)$ ($\forall \delta > 0,\; \exists M_1,\; \forall m \ge M_1,\; |D_m| \le \delta m$),
then **both** $D_m = 0$ and $K_m = 0$ for all sufficiently large $m$. -/
theorem w2057_asymptotic_eventual_zero_shift
    (H z z' n₀ n'₀ n₁ n'₁ : ℕ → ℕ)
    (hcfg : ∀ m, HighDoubleContinuation (H m) (z m) (z' m) (n₀ m) (n'₀ m) (n₁ m) (n'₁ m))
    {ε : ℝ} (hε : 0 < ε) (C deg : ℕ)
    (hH_exp : ∀ m : ℕ, Real.exp (ε * (m : ℝ) * Real.log 2) ≤ (H m : ℝ))
    (hP_poly : ∀ m : ℕ, n₀ m + n'₀ m + n₁ m + n'₁ m ≤ C * (m + 1) ^ deg)
    (hD_sub : ∀ δ : ℝ, 0 < δ → ∃ M₁ : ℕ, ∀ m ≥ M₁,
      ((relClockShift (n₀ m) (n'₀ m) (n₁ m) (n'₁ m)).natAbs : ℝ) ≤ δ * (m : ℝ)) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      relClockShift (n₀ m) (n'₀ m) (n₁ m) (n'₁ m) = 0 ∧
        relOddShift (z m) (z' m) (n₀ m) (n'₀ m) (n₁ m) (n'₁ m) = 0 := by
  have hl2 : 0 < Real.log 2 := log_two_pos
  obtain ⟨M₁, hM₁⟩ := hD_sub (ε / 2) (by linarith)
  set η : ℝ := (ε / 2) * Real.log 2
  have hη : 0 < η := by positivity
  set B : ℝ := 2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg * (((deg + 1 : ℕ) : ℝ) / η) ^ (deg + 1)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (B + 1)
  refine ⟨max M₁ M₂, fun m hm => ?_⟩
  have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) hm
  set Dm := relClockShift (n₀ m) (n'₀ m) (n₁ m) (n'₁ m)
  set Pm := n₀ m + n'₀ m + n₁ m + n'₁ m
  have h2Dm : ((2 ^ Dm.natAbs : ℕ) : ℝ) ≤ Real.exp (η * (m : ℝ)) := by
    have hlog_eq : ((2 ^ Dm.natAbs : ℕ) : ℝ) = Real.exp ((Dm.natAbs : ℝ) * Real.log 2) := by
      push_cast
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Dm.natAbs), Real.log_pow]
    rw [hlog_eq]
    refine Real.exp_le_exp.mpr ?_
    have hDm_le := hM₁ m hm1
    dsimp only [η]
    nlinarith
  have hpoly_dom : ((2 * (Pm + 2) : ℕ) : ℝ) ≤ 3 * Real.exp (η * (m : ℝ)) := by
    have hB_nn : 0 ≤ B := by positivity
    have hm_r : (M₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm_gt_B : B < (m : ℝ) := by linarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    have hstep :
        (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) ≤ Real.exp (η * (m : ℝ)) := by
      have hu_nn : 0 ≤ η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ) := by positivity
      have h1 : η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ) ≤
          1 + η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ) := by linarith
      have h2 : 1 + η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ) ≤
          Real.exp (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ))]
      calc
        (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1)
            ≤ (Real.exp (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ))) ^ (deg + 1) :=
              pow_le_pow_left₀ hu_nn (le_trans h1 h2) (deg + 1)
        _ = Real.exp (((deg + 1 : ℕ) : ℝ) * (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ))) := by
              rw [← Real.exp_nat_mul]
        _ = Real.exp (η * (m : ℝ)) := by
              congr 1
              have hne : ((deg + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hne]
    have hPm_nat : 2 * (Pm + 2) ≤ 2 * (C + 2) * (m + 1) ^ deg := by
      have h1 : 1 ≤ (m + 1) ^ deg := Nat.one_le_pow deg (m + 1) (Nat.succ_pos m)
      have h2 := hP_poly m
      dsimp only [Pm]
      nlinarith
    have hPm_r : ((2 * (Pm + 2) : ℕ) : ℝ) ≤
        2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg * (m : ℝ) ^ deg := by
      have hcast : ((2 * (Pm + 2) : ℕ) : ℝ) ≤
          2 * ((C : ℝ) + 2) * ((m + 1 : ℕ) : ℝ) ^ deg := by
        have hc : ((2 * (Pm + 2) : ℕ) : ℝ) ≤ ((2 * (C + 2) * (m + 1) ^ deg : ℕ) : ℝ) := by
          exact_mod_cast hPm_nat
        simpa [mul_assoc] using hc
      have hm1_2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
      have hpow_2m : ((m + 1 : ℕ) : ℝ) ^ deg ≤ (2 : ℝ) ^ deg * (m : ℝ) ^ deg := by
        calc
          ((m + 1 : ℕ) : ℝ) ^ deg ≤ (2 * (m : ℝ)) ^ deg :=
            pow_le_pow_left₀ (by positivity) hm1_2m deg
          _ = (2 : ℝ) ^ deg * (m : ℝ) ^ deg := mul_pow 2 (m : ℝ) deg
      calc
        ((2 * (Pm + 2) : ℕ) : ℝ)
            ≤ 2 * ((C : ℝ) + 2) * ((m + 1 : ℕ) : ℝ) ^ deg := hcast
        _ ≤ 2 * ((C : ℝ) + 2) * ((2 : ℝ) ^ deg * (m : ℝ) ^ deg) :=
            mul_le_mul_of_nonneg_left hpow_2m (by positivity)
        _ = 2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg * (m : ℝ) ^ deg := by ring
    have hB_cancel :
        2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg * (m : ℝ) ^ deg ≤
          (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) := by
      have hne_d : ((deg + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hη_ne : η ≠ 0 := ne_of_gt hη
      have hrew :
          B * (η / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) * (m : ℝ) ^ deg =
            2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg * (m : ℝ) ^ deg := by
        have hcancel :
            (((deg + 1 : ℕ) : ℝ) / η) ^ (deg + 1) *
              (η / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) = 1 := by
          rw [← mul_pow]
          have h1 : (((deg + 1 : ℕ) : ℝ) / η) * (η / ((deg + 1 : ℕ) : ℝ)) = 1 := by
            field_simp [hne_d, hη_ne]
          rw [h1, one_pow]
        dsimp only [B]
        calc
          2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg * (((deg + 1 : ℕ) : ℝ) / η) ^ (deg + 1) *
              (η / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) * (m : ℝ) ^ deg
              = 2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg *
                  ((((deg + 1 : ℕ) : ℝ) / η) ^ (deg + 1) *
                    (η / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1)) * (m : ℝ) ^ deg := by ring
          _ = 2 * ((C : ℝ) + 2) * (2 : ℝ) ^ deg * (m : ℝ) ^ deg := by rw [hcancel]; ring
      rw [← hrew]
      calc
        B * (η / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) * (m : ℝ) ^ deg
            ≤ (m : ℝ) * (η / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) * (m : ℝ) ^ deg := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (le_of_lt hm_gt_B) (by positivity)
        _ = (η * (m : ℝ) / ((deg + 1 : ℕ) : ℝ)) ^ (deg + 1) := by
              rw [mul_div_assoc, mul_pow, pow_succ]
              ring
    have hexp_pos : 0 < Real.exp (η * (m : ℝ)) := Real.exp_pos _
    linarith
  have hprod_le :
      ((2 * (Pm + 2) * 2 ^ Dm.natAbs : ℕ) : ℝ) ≤ 3 * (H m : ℝ) := by
    calc
      ((2 * (Pm + 2) * 2 ^ Dm.natAbs : ℕ) : ℝ)
          = ((2 * (Pm + 2) : ℕ) : ℝ) * ((2 ^ Dm.natAbs : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (3 * Real.exp (η * (m : ℝ))) * Real.exp (η * (m : ℝ)) :=
          mul_le_mul hpoly_dom h2Dm (by positivity) (by positivity)
      _ = 3 * Real.exp (ε * (m : ℝ) * Real.log 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [η]
          ring
      _ ≤ 3 * (H m : ℝ) := mul_le_mul_of_nonneg_left (hH_exp m) (by norm_num)
  have hnat_bound : 2 * (Pm + 2) * 2 ^ Dm.natAbs ≤ 3 * H m := by
    have hr : ((2 * (Pm + 2) * 2 ^ Dm.natAbs : ℕ) : ℝ) ≤ ((3 * H m : ℕ) : ℝ) := by
      simpa using hprod_le
    exact_mod_cast hr
  exact sharpened_integer_zero_relative_shift (hcfg m) hnat_bound


/-! ## §3. Effective Irrationality-Measure & Convergent Polynomial Height Bounds (`W2057` §1) -/

/-- Positive-base real power $x^\mu = \exp(\mu \ln x)$ defined purely from `Real.exp` and `Real.log`. -/
noncomputable def posPow (x μ : ℝ) : ℝ := Real.exp (μ * Real.log x)

lemma posPow_pos (x μ : ℝ) : 0 < posPow x μ := Real.exp_pos _

lemma one_le_posPow {x μ : ℝ} (hx : 1 ≤ x) (hμ : 0 ≤ μ) : 1 ≤ posPow x μ := by
  unfold posPow
  exact Real.one_le_exp (mul_nonneg hμ (Real.log_nonneg hx))

lemma posPow_mono_left {x y μ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hμ : 0 ≤ μ) :
    posPow x μ ≤ posPow y μ := by
  unfold posPow
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxy) hμ)

lemma posPow_natCast {x : ℝ} (hx : 0 < x) (m : ℕ) : posPow x (m : ℝ) = x ^ m := by
  unfold posPow
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- Exact rational-exponent verification for `W2057`'s Rhin exponent $\mu = 13.3 = 133 / 10$:
$(\text{posPow } x\ (133 / 10))^{10} = x^{133}$ for every $x > 0$. -/
lemma posPow_13_3_pow_ten {x : ℝ} (hx : 0 < x) :
    (posPow x ((133 : ℝ) / 10)) ^ 10 = x ^ 133 := by
  unfold posPow
  rw [← Real.exp_nat_mul]
  have hmul : ((10 : ℕ) : ℝ) * (((133 : ℝ) / 10) * Real.log x) =
      ((133 : ℕ) : ℝ) * Real.log x := by
    push_cast
    ring
  rw [hmul, Real.exp_nat_mul, Real.exp_log hx]

/-- **`W2057` §1 Linear Control of $|K|$ by $1 + |D|$ (`|K| = O(1 + |D|)`):**
Whenever $|D - \alpha K| \le 1$, since $\alpha = \log_2 3 > 3 / 2$, we have
$3 |K| \le 2 (1 + |D|)$ and in particular $|K| \le 1 + |D|$. -/
theorem oddShift_le_of_relShift_le_one {D K : ℤ}
    (hsmall : |(D : ℝ) - alpha * (K : ℝ)| ≤ 1) :
    3 * K.natAbs ≤ 2 * (1 + D.natAbs) ∧ K.natAbs ≤ 1 + D.natAbs := by
  have hα : (3 : ℝ) / 2 < alpha := three_halves_lt_alpha
  have hα_pos : 0 < alpha := by linarith
  have habsK : |(K : ℝ)| = (K.natAbs : ℝ) := by simp [← Int.cast_abs]
  have habsD : |(D : ℝ)| = (D.natAbs : ℝ) := by simp [← Int.cast_abs]
  have htri : alpha * (K.natAbs : ℝ) ≤ (D.natAbs : ℝ) + 1 := by
    calc
      alpha * (K.natAbs : ℝ) = |alpha * (K : ℝ)| := by
        rw [abs_mul, abs_of_pos hα_pos, habsK]
      _ = |(D : ℝ) - ((D : ℝ) - alpha * (K : ℝ))| := by ring_nf
      _ ≤ |(D : ℝ)| + |(D : ℝ) - alpha * (K : ℝ)| := abs_sub _ _
      _ ≤ (D.natAbs : ℝ) + 1 := by rw [habsD]; linarith
  have h32 : (3 : ℝ) * (K.natAbs : ℝ) ≤ 2 * (1 + (D.natAbs : ℝ)) := by nlinarith
  have hnat : 3 * K.natAbs ≤ 2 * (1 + D.natAbs) := by
    have hr : ((3 * K.natAbs : ℕ) : ℝ) ≤ ((2 * (1 + D.natAbs) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  exact ⟨hnat, by omega⟩

/-- **`W2057` §1 Convergent Denominator-Growth Step:**
If consecutive convergent denominators $1 \le q \le |K| < q'$ satisfy the best-approximation
lower bound $|D - \alpha K| \ge 1 / (2 q')$ and next-denominator growth $q' \le A q^\mu$
($A > 0, \mu \ge 0$), then $|D - \alpha K| \ge (1 / (2 A)) \cdot |K|^{-\mu}$. -/
theorem irrationality_bound_of_convergent_growth {K : ℤ} {q q' : ℕ} {A μ : ℝ}
    (hq1 : 1 ≤ q) (hqK : q ≤ K.natAbs)
    (hA : 0 < A) (hμ : 0 ≤ μ)
    (hbest : ∀ D : ℤ, 1 / (2 * (q' : ℝ)) ≤ |(D : ℝ) - alpha * (K : ℝ)|)
    (hnext : (q' : ℝ) ≤ A * posPow (q : ℝ) μ)
    (hq'_pos : 0 < q') (D : ℤ) :
    (1 / (2 * A)) / posPow (K.natAbs : ℝ) μ ≤ |(D : ℝ) - alpha * (K : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq'_r : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hmono : posPow (q : ℝ) μ ≤ posPow (K.natAbs : ℝ) μ :=
    posPow_mono_left hq_pos (by exact_mod_cast hqK) hμ
  have hq'_ub : 2 * (q' : ℝ) ≤ 2 * A * posPow (K.natAbs : ℝ) μ := by
    calc
      2 * (q' : ℝ) ≤ 2 * (A * posPow (q : ℝ) μ) := by linarith
      _ = 2 * A * posPow (q : ℝ) μ := by ring
      _ ≤ 2 * A * posPow (K.natAbs : ℝ) μ :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  calc
    (1 / (2 * A)) / posPow (K.natAbs : ℝ) μ
        = 1 / (2 * A * posPow (K.natAbs : ℝ) μ) := by rw [div_div]
    _ ≤ 1 / (2 * (q' : ℝ)) := one_div_le_one_div_of_le (by positivity) hq'_ub
    _ ≤ |(D : ℝ) - alpha * (K : ℝ)| := hbest D

/-- **Polynomial Height Bound under Irrationality Measure (`W2057` §1 end):**
Under an effective irrationality measure $|D - \alpha K| \ge c \cdot |K|^{-\mu}$ ($0 < c \le 1$,
$\mu \ge 0$), any nonzero shift $(D, K) \ne (0, 0)$ forces the polynomial height bound
$$H \le \frac{P + 2}{3 c \ln 2} \, (1 + |D|)^\mu \le \frac{P + 4}{3 c \ln 2} \, (1 + |D|)^\mu,$$
replacing `W2057` Eq. (2)'s exponential factor $2^{|D|}$ by $(1 + |D|)^\mu$. -/
theorem polynomial_height_bound_of_irrationality_measure {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁)
    {c μ : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) (hμ : 0 ≤ μ)
    (hirr : ∀ (D K : ℤ), K ≠ 0 →
      c / posPow (K.natAbs : ℝ) μ ≤ |(D : ℝ) - alpha * (K : ℝ)|)
    (hne : relClockShift n₀ n'₀ n₁ n'₁ ≠ 0 ∨ relOddShift z z' n₀ n'₀ n₁ n'₁ ≠ 0) :
    let D := relClockShift n₀ n'₀ n₁ n'₁
    let P := n₀ + n'₀ + n₁ + n'₁
    (H : ℝ) ≤ (((P : ℝ) + 2) / (3 * c * Real.log 2)) * posPow ((1 + D.natAbs : ℕ) : ℝ) μ ∧
      (H : ℝ) ≤ (((P : ℝ) + 4) / (3 * c * Real.log 2)) * posPow ((1 + D.natAbs : ℕ) : ℝ) μ := by
  intro D P
  set K := relOddShift z z' n₀ n'₀ n₁ n'₁
  have h1D_ge1 : (1 : ℝ) ≤ ((1 + D.natAbs : ℕ) : ℝ) := by
    have : 1 ≤ 1 + D.natAbs := by omega
    exact_mod_cast this
  have hpow_ge1 : 1 ≤ posPow ((1 + D.natAbs : ℕ) : ℝ) μ := one_le_posPow h1D_ge1 hμ
  have hpow_pos : 0 < posPow ((1 + D.natAbs : ℕ) : ℝ) μ := posPow_pos _ _
  have hlb_D : c / posPow ((1 + D.natAbs : ℕ) : ℝ) μ ≤ |(D : ℝ) - alpha * (K : ℝ)| := by
    have hfrac_le1 : c / posPow ((1 + D.natAbs : ℕ) : ℝ) μ ≤ 1 := by
      rw [div_le_iff₀ hpow_pos]
      linarith
    by_cases hbig : 1 < |(D : ℝ) - alpha * (K : ℝ)|
    · linarith
    · have hsmall : |(D : ℝ) - alpha * (K : ℝ)| ≤ 1 := le_of_not_gt hbig
      by_cases hK0 : K = 0
      · have hD0 : D ≠ 0 := hne.resolve_right (not_not.mpr hK0)
        have hD1 : (1 : ℝ) ≤ (D.natAbs : ℝ) := by
          have : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD0
          exact_mod_cast this
        have habsD : |(D : ℝ) - alpha * (K : ℝ)| = (D.natAbs : ℝ) := by
          rw [hK0]
          simp [← Int.cast_abs]
        linarith
      · have hK_le : K.natAbs ≤ 1 + D.natAbs := (oddShift_le_of_relShift_le_one hsmall).2
        have hK_pos : (0 : ℝ) < (K.natAbs : ℝ) := by
          have : 0 < K.natAbs := Int.natAbs_pos.mpr hK0
          exact_mod_cast this
        have hmono : posPow (K.natAbs : ℝ) μ ≤ posPow ((1 + D.natAbs : ℕ) : ℝ) μ :=
          posPow_mono_left hK_pos (by exact_mod_cast hK_le) hμ
        calc
          c / posPow ((1 + D.natAbs : ℕ) : ℝ) μ
              ≤ c / posPow (K.natAbs : ℝ) μ :=
                div_le_div_of_nonneg_left (le_of_lt hc_pos) (posPow_pos _ _) hmono
          _ ≤ |(D : ℝ) - alpha * (K : ℝ)| := hirr D K hK0
  -- Combine with our sharpened `(P + 2) / (3 H ln 2)` upper bound
  obtain ⟨hnat_K, hnat_P⟩ := sharpened_natLog_relShift_bound hcfg
  have hnat_ub : |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤
      ((P : ℝ) + 2) / (3 * (H : ℝ)) := by
    have htr := le_trans hnat_K hnat_P
    simpa [D, K, P] using htr
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hub2 : |(D : ℝ) - alpha * (K : ℝ)| ≤
      ((P : ℝ) + 2) / (3 * (H : ℝ) * Real.log 2) := by
    have hrel :
        |(D : ℝ) - alpha * (K : ℝ)| =
          |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| / Real.log 2 := by
      have hrew : (D : ℝ) - alpha * (K : ℝ) =
          ((D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / Real.log 2 := by
        unfold alpha
        field_simp [ne_of_gt hl2]
      rw [hrew, abs_div, abs_of_pos hl2]
    rw [hrel]
    calc
      |(D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| / Real.log 2
          ≤ (((P : ℝ) + 2) / (3 * (H : ℝ))) / Real.log 2 :=
            div_le_div_of_nonneg_right hnat_ub (le_of_lt hl2)
      _ = ((P : ℝ) + 2) / (3 * (H : ℝ) * Real.log 2) := by rw [div_div]
  have hcomb := le_trans hlb_D hub2
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hcfg.hH
  have hden2 : (0 : ℝ) < 3 * (H : ℝ) * Real.log 2 := by positivity
  rw [div_le_div_iff₀ hpow_pos hden2] at hcomb
  have hH_ub2 :
      (H : ℝ) ≤ (((P : ℝ) + 2) / (3 * c * Real.log 2)) * posPow ((1 + D.natAbs : ℕ) : ℝ) μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hH_ub4 :
      (H : ℝ) ≤ (((P : ℝ) + 4) / (3 * c * Real.log 2)) * posPow ((1 + D.natAbs : ℕ) : ℝ) μ := by
    refine le_trans hH_ub2 ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hpow_pos)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨hH_ub2, hH_ub4⟩

/-- Instantiation at `W2057` §1's Rhin / `W2018` §3 exponent $\mu = 13.3 = 133 / 10$:
if $H > \frac{P + 2}{3 c \ln 2} (1 + |D|)^{13.3}$, then **both** $D = 0$ and $K = 0$. -/
theorem w2057_rhin_13_3_zero_relative_shift {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hcfg : HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hirr : ∀ (D K : ℤ), K ≠ 0 →
      c / posPow (K.natAbs : ℝ) ((133 : ℝ) / 10) ≤ |(D : ℝ) - alpha * (K : ℝ)|)
    (hH_gt :
      ((((n₀ + n'₀ + n₁ + n'₁ : ℕ) : ℝ) + 2) / (3 * c * Real.log 2)) *
        posPow ((1 + (relClockShift n₀ n'₀ n₁ n'₁).natAbs : ℕ) : ℝ) ((133 : ℝ) / 10) < (H : ℝ)) :
    relClockShift n₀ n'₀ n₁ n'₁ = 0 ∧ relOddShift z z' n₀ n'₀ n₁ n'₁ = 0 := by
  by_contra hnot
  have hne : relClockShift n₀ n'₀ n₁ n'₁ ≠ 0 ∨ relOddShift z z' n₀ n'₀ n₁ n'₁ ≠ 0 := by
    by_cases hD : relClockShift n₀ n'₀ n₁ n'₁ = 0
    · exact Or.inr fun hK => hnot ⟨hD, hK⟩
    · exact Or.inl hD
  have hub :=
    (polynomial_height_bound_of_irrationality_measure hcfg hc_pos hc_le (by norm_num) hirr hne).1
  linarith


/-! ## §4. First-Entrance Time $\tau$ to $\{1, 2\}$ & Sibling Arrival-Time Invariance (`W2057` §2) -/

/-- Membership in the terminal $\{1, 2\}$ cycle of `Collatz.T₁` on positive integers. -/
def InOneTwo (x : ℕ) : Prop := x = 1 ∨ x = 2

/-- Convergence to $\{1, 2\}$ under `Collatz.T₁`. -/
def ReachesOneTwo (x : ℕ) : Prop := ∃ t : ℕ, InOneTwo (T₁^[t] x)

/-- First-entrance time $\tau(x)$ to $\{1, 2\}$ under `Collatz.T₁` (`0` if $x$ never hits $\{1, 2\}$). -/
noncomputable def tauOneTwo (x : ℕ) : ℕ :=
  open Classical in
  if h : ReachesOneTwo x then Nat.find h else 0

/-- Forward invariance of $\{1, 2\}$ under `Collatz.T₁` (`T₁ 1 = 2`, `T₁ 2 = 1`). -/
theorem inOneTwo_iterate {x : ℕ} (hx : InOneTwo x) (k : ℕ) : InOneTwo (T₁^[k] x) := by
  rcases hx with rfl | rfl
  · exact (iterate_T₁_one_two k).1
  · exact (iterate_T₁_one_two k).2

private lemma iterate_T₁_zero (k : ℕ) : T₁^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

/-- **Backward Persistence Above `2` (`W2057` §2: *"If a pair meets above two then neither has hit
before the meeting, by forward invariance"*):**
Whenever $T_1^n x > 2$, every prior iterate $0 \le i \le n$ satisfies $T_1^i x > 2$ and
$\neg \text{InOneTwo}(T_1^i x)$. -/
theorem two_lt_before_of_two_lt_iterate {x n : ℕ} (hgt : 2 < T₁^[n] x) :
    ∀ i ≤ n, 2 < T₁^[i] x ∧ ¬ InOneTwo (T₁^[i] x) := by
  have hx_pos : 0 < x := by
    by_contra hx0
    have h0 : x = 0 := by omega
    subst h0
    rw [iterate_T₁_zero] at hgt
    omega
  intro i hi
  have hi_pos : 0 < T₁^[i] x := iterate_T₁_pos hx_pos i
  have hgt_i : 2 < T₁^[i] x := by
    by_contra hle2
    have hin : InOneTwo (T₁^[i] x) := by
      unfold InOneTwo
      omega
    have hdecomp : n = (n - i) + i := by omega
    have hin_n : InOneTwo (T₁^[n] x) := by
      rw [hdecomp, Function.iterate_add_apply]
      exact inOneTwo_iterate hin (n - i)
    rcases hin_n with h1 | h2 <;> omega
  refine ⟨hgt_i, ?_⟩
  rintro (h1 | h2) <;> omega

theorem tauOneTwo_spec {x : ℕ} (h : ReachesOneTwo x) :
    InOneTwo (T₁^[tauOneTwo x] x) ∧ ∀ t < tauOneTwo x, ¬ InOneTwo (T₁^[t] x) := by
  classical
  unfold tauOneTwo
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun t ht => Nat.find_min h ht⟩

theorem tauOneTwo_eq_iff {x t : ℕ} (h : ReachesOneTwo x) :
    tauOneTwo x = t ↔ InOneTwo (T₁^[t] x) ∧ ∀ i < t, ¬ InOneTwo (T₁^[i] x) := by
  obtain ⟨hhit, hmin⟩ := tauOneTwo_spec h
  constructor
  · rintro rfl
    exact ⟨hhit, hmin⟩
  · rintro ⟨ht_hit, ht_min⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht_min (tauOneTwo x) hlt hhit
    · exact hmin t hgt ht_hit

lemma reachesOneTwo_iff_after_gt_two {x n : ℕ} (hgt : 2 < T₁^[n] x) :
    ReachesOneTwo x ↔ ReachesOneTwo (T₁^[n] x) := by
  have hbefore := two_lt_before_of_two_lt_iterate hgt
  constructor
  · rintro ⟨t, ht⟩
    have hnt : n < t := by
      by_contra hle
      exact (hbefore t (by omega)).2 ht
    refine ⟨t - n, ?_⟩
    rw [← Function.iterate_add_apply, show t - n + n = t by omega]
    exact ht
  · rintro ⟨s, hs⟩
    refine ⟨s + n, ?_⟩
    rwa [Function.iterate_add_apply]

theorem tauOneTwo_eq_add_of_gt_two {x n : ℕ} (hgt : 2 < T₁^[n] x) (hr : ReachesOneTwo x) :
    tauOneTwo x = n + tauOneTwo (T₁^[n] x) := by
  have hr' : ReachesOneTwo (T₁^[n] x) := (reachesOneTwo_iff_after_gt_two hgt).mp hr
  obtain ⟨hhit', hmin'⟩ := tauOneTwo_spec hr'
  have hbefore := two_lt_before_of_two_lt_iterate hgt
  refine (tauOneTwo_eq_iff hr).mpr ⟨?_, ?_⟩
  · rw [add_comm n, Function.iterate_add_apply]
    exact hhit'
  · intro i hi
    by_cases hin : i ≤ n
    · exact (hbefore i hin).2
    · have hlt_s : i - n < tauOneTwo (T₁^[n] x) := by omega
      have hdecomp : i = (i - n) + n := by omega
      rw [hdecomp, Function.iterate_add_apply]
      exact hmin' (i - n) hlt_s

/-- **Single-Arm Meeting Above Two (`W2057` §2 Eq. after line 46):**
If $T_1^n X = T_1^{n'} X'$ at a common state $> 2$:
1. $X$ hits $\{1, 2\}$ iff $X'$ hits $\{1, 2\}$ (and $X$ diverges iff $X'$ diverges).
2. When $X$ hits $\{1, 2\}$, $\tau(X') = \tau(X) + (n' - n)$. -/
theorem meeting_above_two_tau_shift {X n X' n' : ℕ}
    (hmeet : T₁^[n] X = T₁^[n'] X') (hgt : 2 < T₁^[n] X) :
    (ReachesOneTwo X ↔ ReachesOneTwo X') ∧
    (¬ ReachesOneTwo X ↔ ¬ ReachesOneTwo X') ∧
    (ReachesOneTwo X →
      (tauOneTwo X' : ℤ) = (tauOneTwo X : ℤ) + clockShift n n') := by
  have hgt' : 2 < T₁^[n'] X' := hmeet ▸ hgt
  have hiff : ReachesOneTwo X ↔ ReachesOneTwo X' := by
    rw [reachesOneTwo_iff_after_gt_two hgt, hmeet, ← reachesOneTwo_iff_after_gt_two hgt']
  refine ⟨hiff, not_congr hiff, fun hrX => ?_⟩
  have hrX' : ReachesOneTwo X' := hiff.mp hrX
  have htX := tauOneTwo_eq_add_of_gt_two hgt hrX
  have htX' := tauOneTwo_eq_add_of_gt_two hgt' hrX'
  rw [htX, htX', hmeet]
  unfold clockShift
  push_cast
  ring

/-- Parent-child step relation for $\tau$: for $z \ge 2$, $\tau(2z) = 1 + \tau(z)$ and
$\tau(2z + 1) = 1 + \tau(3z + 2)$. -/
lemma tauOneTwo_parent_even_and_odd {z : ℕ} (hz : 2 ≤ z) :
    (ReachesOneTwo z → tauOneTwo (2 * z) = 1 + tauOneTwo (siblingArm0 z)) ∧
    (ReachesOneTwo (siblingArm1 z) → tauOneTwo (2 * z + 1) = 1 + tauOneTwo (siblingArm1 z)) := by
  have hgt0 : 2 < T₁^[1] (2 * z) ∨ 2 < 2 * z := Or.inr (by omega)
  let _ := hgt0
  constructor
  · intro hr0
    have h1 : 2 < 2 * z := by omega
    have hnotin : ¬ InOneTwo (2 * z) := by rintro (h | h) <;> omega
    have hr_parent : ReachesOneTwo (2 * z) := by
      rcases hr0 with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      rwa [iterate_parent_even]
    obtain ⟨hhit, hmin⟩ := tauOneTwo_spec hr0
    refine (tauOneTwo_eq_iff hr_parent).mpr ⟨?_, ?_⟩
    · rw [add_comm 1, iterate_parent_even]
      exact hhit
    · intro i hi
      cases i with
      | zero => exact hnotin
      | succ i' =>
        rw [iterate_parent_even]
        simp only [siblingArm0] at hi ⊢
        exact hmin i' (by omega)
  · intro hr1
    have hgt1 : 2 < T₁^[1] (2 * z + 1) := by
      simp only [Function.iterate_one, T₁_parent_odd, siblingArm1]
      omega
    have hr_parent : ReachesOneTwo (2 * z + 1) :=
      (reachesOneTwo_iff_after_gt_two hgt1).mpr (by simpa [T₁_parent_odd] using hr1)
    have hadd := tauOneTwo_eq_add_of_gt_two hgt1 hr_parent
    simpa [T₁_parent_odd] using hadd

/-- **Double-Continuation Sibling Arrival-Time Difference Theorem (`W2057` §2):**
When both sibling arms $(X_0, X_1) = (z, 3z + 2)$ and $(X'_0, X'_1) = (z', 3z' + 2)$ meet at
states $> 2$:
1. Arm $b$ converges on $z$ iff arm $b$ converges on $z'$ (and diverges iff it diverges).
2. When both arms converge,
   $(\tau(X'_1) - \tau(X'_0)) - (\tau(X_1) - \tau(X_0)) = D$.
3. Whenever $D = 0$, $\tau(X'_1) - \tau(X'_0) = \tau(X_1) - \tau(X_0)$, and for $z, z' \ge 2$,
   $\tau(2z' + 1) - \tau(2z') = \tau(2z + 1) - \tau(2z)$. -/
theorem double_continuation_tau_difference {z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (hmeet0 : T₁^[n₀] (siblingArm0 z) = T₁^[n'₀] (siblingArm0 z'))
    (hgt0 : 2 < T₁^[n₀] (siblingArm0 z))
    (hmeet1 : T₁^[n₁] (siblingArm1 z) = T₁^[n'₁] (siblingArm1 z'))
    (hgt1 : 2 < T₁^[n₁] (siblingArm1 z)) :
    (ReachesOneTwo (siblingArm0 z) ↔ ReachesOneTwo (siblingArm0 z')) ∧
    (ReachesOneTwo (siblingArm1 z) ↔ ReachesOneTwo (siblingArm1 z')) ∧
    (ReachesOneTwo (siblingArm0 z) → ReachesOneTwo (siblingArm1 z) →
      ((tauOneTwo (siblingArm1 z') : ℤ) - (tauOneTwo (siblingArm0 z') : ℤ)) -
        ((tauOneTwo (siblingArm1 z) : ℤ) - (tauOneTwo (siblingArm0 z) : ℤ)) =
        relClockShift n₀ n'₀ n₁ n'₁) ∧
    (relClockShift n₀ n'₀ n₁ n'₁ = 0 →
      ReachesOneTwo (siblingArm0 z) → ReachesOneTwo (siblingArm1 z) →
      ((tauOneTwo (siblingArm1 z') : ℤ) - (tauOneTwo (siblingArm0 z') : ℤ) =
        (tauOneTwo (siblingArm1 z) : ℤ) - (tauOneTwo (siblingArm0 z) : ℤ)) ∧
      (2 ≤ z → 2 ≤ z' →
        (tauOneTwo (2 * z' + 1) : ℤ) - (tauOneTwo (2 * z') : ℤ) =
          (tauOneTwo (2 * z + 1) : ℤ) - (tauOneTwo (2 * z) : ℤ))) := by
  obtain ⟨hiff0, _, hsh0⟩ := meeting_above_two_tau_shift hmeet0 hgt0
  obtain ⟨hiff1, _, hsh1⟩ := meeting_above_two_tau_shift hmeet1 hgt1
  refine ⟨hiff0, hiff1, ?_, ?_⟩
  · intro hr0 hr1
    have ht0 := hsh0 hr0
    have ht1 := hsh1 hr1
    unfold relClockShift
    linarith
  · intro hD0 hr0 hr1
    have ht0 := hsh0 hr0
    have ht1 := hsh1 hr1
    have heq_arms :
        (tauOneTwo (siblingArm1 z') : ℤ) - (tauOneTwo (siblingArm0 z') : ℤ) =
          (tauOneTwo (siblingArm1 z) : ℤ) - (tauOneTwo (siblingArm0 z) : ℤ) := by
      unfold relClockShift at hD0
      linarith
    refine ⟨heq_arms, fun hz2 hz'2 => ?_⟩
    have hr0' : ReachesOneTwo (siblingArm0 z') := hiff0.mp hr0
    have hr1' : ReachesOneTwo (siblingArm1 z') := hiff1.mp hr1
    obtain ⟨hp0, hp1⟩ := tauOneTwo_parent_even_and_odd hz2
    obtain ⟨hp0', hp1'⟩ := tauOneTwo_parent_even_and_odd hz'2
    rw [hp0 hr0, hp1 hr1, hp0' hr0', hp1' hr1']
    push_cast
    linarith


/-! ## §5. Single-Arm Common-Shift Obstruction (`W2057` §2) & Infinite Nonzero Common-Shift Family -/

/-- **`W2057` §2 Single-Arm Shift Bound (`|d - α k| ≤ δ + (n + n') / (3 H ln 2)`):**
If $T_1^n X = T_1^{n'} X'$ with $X, X' > 0$, departing values $\ge H \ge 1$, and
$|\log_2(X' / X)| \le \delta$, then
$$|d - \alpha k| \le \delta + \frac{\max(K_n(X), K_{n'}(X'))}{3 H \ln 2}
  \le \delta + \frac{n + n'}{3 H \ln 2}.$$ -/
theorem single_arm_log2_shift_bound {H X n X' n' : ℕ} {δ : ℝ}
    (hH : 1 ≤ H) (hX : 0 < X) (hX' : 0 < X')
    (hmeet : T₁^[n] X = T₁^[n'] X')
    (hfloor : ∀ i < n, H ≤ T₁^[i] X)
    (hfloor' : ∀ j < n', H ≤ T₁^[j] X')
    (hratio : |log2 ((X' : ℝ) / (X : ℝ))| ≤ δ) :
    let d := clockShift n n'
    let k := oddShift X n X' n'
    |(d : ℝ) - alpha * (k : ℝ)| ≤
        δ + (max (oddCount X n) (oddCount X' n') : ℕ) / (3 * (H : ℝ) * Real.log 2) ∧
      |(d : ℝ) - alpha * (k : ℝ)| ≤
        δ + ((n + n' : ℕ) : ℝ) / (3 * (H : ℝ) * Real.log 2) := by
  intro d k
  have hid := single_arm_log2_identity hX hX' hmeet
  obtain ⟨hc_nn, hc_K, _⟩ := corr_nonneg_and_le_of_floor hH hfloor
  obtain ⟨hc'_nn, hc'_K, _⟩ := corr_nonneg_and_le_of_floor hH hfloor'
  have hl2 : 0 < Real.log 2 := log_two_pos
  have h3H_pos : (0 : ℝ) < 3 * (H : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    positivity
  set Km : ℕ := max (oddCount X n) (oddCount X' n')
  have hK1 : (oddCount X n : ℝ) ≤ (Km : ℝ) := by exact_mod_cast le_max_left _ _
  have hK2 : (oddCount X' n' : ℝ) ≤ (Km : ℝ) := by exact_mod_cast le_max_right _ _
  have hc_ub : corr X n ≤ (Km : ℝ) / (3 * (H : ℝ)) :=
    le_trans hc_K (div_le_div_of_nonneg_right hK1 (le_of_lt h3H_pos))
  have hc'_ub : corr X' n' ≤ (Km : ℝ) / (3 * (H : ℝ)) :=
    le_trans hc'_K (div_le_div_of_nonneg_right hK2 (le_of_lt h3H_pos))
  have hdiff_nat : |corr X' n' - corr X n| ≤ (Km : ℝ) / (3 * (H : ℝ)) :=
    abs_sub_le_of_nonneg_of_le hc'_nn hc'_ub hc_nn hc_ub
  have hdiff_log2 : |corrLog2 X' n' - corrLog2 X n| ≤
      (Km : ℝ) / (3 * (H : ℝ) * Real.log 2) := by
    unfold corrLog2
    rw [← sub_div, abs_div, abs_of_pos hl2]
    calc
      |corr X' n' - corr X n| / Real.log 2
          ≤ ((Km : ℝ) / (3 * (H : ℝ))) / Real.log 2 :=
            div_le_div_of_nonneg_right hdiff_nat (le_of_lt hl2)
      _ = (Km : ℝ) / (3 * (H : ℝ) * Real.log 2) := by rw [div_div]
  have hfirst :
      |(d : ℝ) - alpha * (k : ℝ)| ≤
        δ + (Km : ℝ) / (3 * (H : ℝ) * Real.log 2) := by
    change |(clockShift n n' : ℝ) - alpha * (oddShift X n X' n' : ℝ)| ≤ _
    rw [hid]
    exact le_trans (abs_add_le _ _) (add_le_add hratio hdiff_log2)
  have hKm_le : Km ≤ n + n' := by
    have h1 := oddCount_le_steps X n
    have h2 := oddCount_le_steps X' n'
    dsimp only [Km]
    omega
  have hsecond :
      |(d : ℝ) - alpha * (k : ℝ)| ≤
        δ + ((n + n' : ℕ) : ℝ) / (3 * (H : ℝ) * Real.log 2) := by
    refine le_trans hfirst (add_le_add le_rfl ?_)
    have hcast : (Km : ℝ) ≤ ((n + n' : ℕ) : ℝ) := by exact_mod_cast hKm_le
    exact div_le_div_of_nonneg_right hcast (by positivity)
  exact ⟨hfirst, hsecond⟩

/-- **`W2057` §2 Single-Arm Common-Shift Vanishing (`δ + (n + n') / (3 H ln 2) ≤ 2^{-|d|-1}`):**
If the single-arm bound is at most (in particular, strictly below) $2^{-|d|-1}$, then even the
single-arm shift vanishes: $d = 0$ ($n' = n$) and $k = 0$ ($K_{n'}(X') = K_n(X)$). -/
theorem single_arm_zero_shift_of_bound_le {H X n X' n' : ℕ} {δ : ℝ}
    (hH : 1 ≤ H) (hX : 0 < X) (hX' : 0 < X')
    (hmeet : T₁^[n] X = T₁^[n'] X')
    (hfloor : ∀ i < n, H ≤ T₁^[i] X)
    (hfloor' : ∀ j < n', H ≤ T₁^[j] X')
    (hratio : |log2 ((X' : ℝ) / (X : ℝ))| ≤ δ)
    (hsmall :
      δ + ((n + n' : ℕ) : ℝ) / (3 * (H : ℝ) * Real.log 2) ≤
        (2 : ℝ) ^ (-(clockShift n n').natAbs - 1 : ℤ)) :
    clockShift n n' = 0 ∧ oddShift X n X' n' = 0 ∧
      n' = n ∧ oddCount X' n' = oddCount X n := by
  have hub := (single_arm_log2_shift_bound hH hX hX' hmeet hfloor hfloor' hratio).2
  have hzpow :
      (2 : ℝ) ^ (-(clockShift n n').natAbs - 1 : ℤ) =
        1 / ((2 : ℝ) ^ ((clockShift n n').natAbs + 1)) := by
    have hexp : (-(clockShift n n').natAbs - 1 : ℤ) =
        -(((clockShift n n').natAbs + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, one_div]
  have hdk : clockShift n n' = 0 ∧ oddShift X n X' n' = 0 := by
    by_contra hnot
    have hne : clockShift n n' ≠ 0 ∨ oddShift X n X' n' ≠ 0 := by
      by_cases hd : clockShift n n' = 0
      · exact Or.inr fun hk => hnot ⟨hd, hk⟩
      · exact Or.inl hd
    have hlb := log2_linear_form_gt_two_pow hne
    rw [hzpow] at hsmall
    linarith
  obtain ⟨hd0, hk0⟩ := hdk
  have hnn' : n' = n := by
    unfold clockShift at hd0
    omega
  have hkk' : oddCount X' n' = oddCount X n := by
    unfold oddShift at hk0
    omega
  exact ⟨hd0, hk0, hnn', hkk'⟩

/-- **Log-Free Integer Single-Arm Rigidity for Close Starts (`|X' - X| ≤ Δ`):**
If $X, X' \ge H \ge 1$ with $|X' - X| \le \Delta$, $T_1^n X = T_1^{n'} X'$ above floor $H$, and
$2 (3 \Delta + \max(n, n')) \cdot 2^{|n' - n|} \le 3 H$, then $n' = n$ and $K_{n'}(X') = K_n(X)$. -/
theorem single_arm_integer_zero_shift_of_close_starts {H X n X' n' Δ : ℕ}
    (hH : 1 ≤ H) (hXH : H ≤ X) (hX'H : H ≤ X')
    (hclose : |((X' : ℤ) - (X : ℤ))| ≤ (Δ : ℤ))
    (hmeet : T₁^[n] X = T₁^[n'] X')
    (hfloor : ∀ i < n, H ≤ T₁^[i] X)
    (hfloor' : ∀ j < n', H ≤ T₁^[j] X')
    (hbound : 2 * (3 * Δ + max n n') * 2 ^ (clockShift n n').natAbs ≤ 3 * H) :
    n' = n ∧ oddCount X' n' = oddCount X n := by
  have hX_pos : 0 < X := lt_of_lt_of_le hH hXH
  have hX'_pos : 0 < X' := lt_of_lt_of_le hH hX'H
  have hH_r : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hid := single_arm_natLog_identity hX_pos hX'_pos hmeet
  -- Bound `|ln X' - ln X| ≤ Δ / H`
  have hlog_diff : |Real.log (X' : ℝ) - Real.log (X : ℝ)| ≤ (Δ : ℝ) / (H : ℝ) := by
    have haux :
        ∀ {a b : ℕ}, H ≤ a → a ≤ b → b - a ≤ Δ →
          |Real.log (b : ℝ) - Real.log (a : ℝ)| ≤ (Δ : ℝ) / (H : ℝ) := by
      intro a b haH hab hba
      have ha_r : (H : ℝ) ≤ (a : ℝ) := by exact_mod_cast haH
      have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hH_r ha_r
      have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast hab)
      have hlog_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
        Real.log_le_log ha_pos (by exact_mod_cast hab)
      rw [abs_of_nonneg (by linarith), ← Real.log_div hb_pos.ne' ha_pos.ne']
      have hle1 : Real.log ((b : ℝ) / (a : ℝ)) ≤ (b : ℝ) / (a : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      have hsub : (b : ℝ) / (a : ℝ) - 1 = ((b - a : ℕ) : ℝ) / (a : ℝ) := by
        have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        rw [Nat.cast_sub hab]
        field_simp [ha_pos.ne']
      have hnum : ((b - a : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hba
      calc
        Real.log ((b : ℝ) / (a : ℝ)) ≤ ((b - a : ℕ) : ℝ) / (a : ℝ) := by rwa [← hsub]
        _ ≤ (Δ : ℝ) / (a : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt ha_pos)
        _ ≤ (Δ : ℝ) / (H : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg Δ) hH_r ha_r
    rw [abs_le] at hclose
    by_cases hle : X ≤ X'
    · exact haux hXH hle (by omega)
    · rw [abs_sub_comm]
      exact haux hX'H (by omega) (by omega)
  obtain ⟨hc_nn, hc_K, hc_s⟩ := corr_nonneg_and_le_of_floor hH hfloor
  obtain ⟨hc'_nn, hc'_K, hc'_s⟩ := corr_nonneg_and_le_of_floor hH hfloor'
  have h3H_pos : (0 : ℝ) < 3 * (H : ℝ) := by positivity
  have hc_m : corr X n ≤ ((max n n' : ℕ) : ℝ) / (3 * (H : ℝ)) := by
    refine le_trans (le_trans hc_K hc_s) ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left n n') (le_of_lt h3H_pos)
  have hc'_m : corr X' n' ≤ ((max n n' : ℕ) : ℝ) / (3 * (H : ℝ)) := by
    refine le_trans (le_trans hc'_K hc'_s) ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right n n') (le_of_lt h3H_pos)
  have hcorr_diff :
      |corr X' n' - corr X n| ≤ ((max n n' : ℕ) : ℝ) / (3 * (H : ℝ)) :=
    abs_sub_le_of_nonneg_of_le hc'_nn hc'_m hc_nn hc_m
  have hub :
      |(clockShift n n' : ℝ) * Real.log 2 - (oddShift X n X' n' : ℝ) * Real.log 3| ≤
        ((3 * Δ + max n n' : ℕ) : ℝ) / (3 * (H : ℝ)) := by
    rw [hid]
    calc
      |(Real.log (X' : ℝ) - Real.log (X : ℝ)) + (corr X' n' - corr X n)|
          ≤ |Real.log (X' : ℝ) - Real.log (X : ℝ)| + |corr X' n' - corr X n| := abs_add_le _ _
      _ ≤ (Δ : ℝ) / (H : ℝ) + ((max n n' : ℕ) : ℝ) / (3 * (H : ℝ)) :=
          add_le_add hlog_diff hcorr_diff
      _ = ((3 * Δ + max n n' : ℕ) : ℝ) / (3 * (H : ℝ)) := by
          push_cast
          field_simp [hH_r.ne']
  by_contra hnot
  have hne : clockShift n n' ≠ 0 ∨ oddShift X n X' n' ≠ 0 := by
    by_cases hd : clockShift n n' = 0
    · have hnn' : n' = n := by unfold clockShift at hd; omega
      refine Or.inr fun hk => hnot ⟨hnn', ?_⟩
      unfold oddShift at hk
      omega
    · exact Or.inl hd
  have hlb := natLog_linear_form_gt_two_pow hne
  have hlt := lt_of_lt_of_le hlb hub
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ ((clockShift n n').natAbs + 1) := by positivity
  rw [div_lt_div_iff₀ hden1 h3H_pos] at hlt
  have hnat_lt : 3 * H < 2 * (3 * Δ + max n n') * 2 ^ (clockShift n n').natAbs := by
    have hr : (3 : ℝ) * (H : ℝ) <
        2 * ((3 * Δ + max n n' : ℕ) : ℝ) * (2 : ℝ) ^ (clockShift n n').natAbs := by
      rw [pow_succ'] at hlt
      linarith
    have hr' : ((3 * H : ℕ) : ℝ) <
        ((2 * (3 * Δ + max n n') * 2 ^ (clockShift n n').natAbs : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hr
    exact Nat.cast_lt.mp hr'
  omega

/-- **Infinite Algebraic Family of Arbitrarily High Nonzero Common Shifts (`W2057` §2:
*"Nothing here makes the common shift itself zero"*):**
For every odd integer $z \ge 3$, setting $z' := T_1(z) = (3z + 1) / 2$ yields an exact
`HighDoubleContinuation z z z' 1 0 1 0` at arbitrarily large height $H = z$ where
$2 (P + 2) \cdot 2^{|D|} = 8 \le 3 z$ forces $D = 0 \land K = 0$, while **both** arms carry the
nonzero common shifts $d_0 = d_1 = -1 \ne 0$ and $k_0 = k_1 = -1 \ne 0$. -/
theorem odd_step_nonzero_common_shift_family {z : ℕ} (hz3 : 3 ≤ z) (hodd : z % 2 = 1) :
    let z' := T₁ z
    HighDoubleContinuation z z z' 1 0 1 0 ∧
      2 * (1 + 0 + 1 + 0 + 2) * 2 ^ (relClockShift 1 0 1 0).natAbs ≤ 3 * z ∧
      relClockShift 1 0 1 0 = 0 ∧
      relOddShift z z' 1 0 1 0 = 0 ∧
      clockShift 1 0 = -1 ∧
      oddShift (siblingArm0 z) 1 (siblingArm0 z') 0 = -1 ∧
      oddShift (siblingArm1 z) 1 (siblingArm1 z') 0 = -1 := by
  intro z'
  have hz'_eq : z' = (3 * z + 1) / 2 := by
    dsimp only [z']
    unfold T₁
    rw [if_neg (by omega)]
  have harm1_odd : (siblingArm1 z) % 2 = 1 := by
    unfold siblingArm1
    omega
  have harm1_step : T₁ (siblingArm1 z) = siblingArm1 z' := by
    unfold T₁ siblingArm1
    rw [if_neg (by omega), hz'_eq]
    omega
  have hcfg : HighDoubleContinuation z z z' 1 0 1 0 := {
    hH := by omega
    hz := le_rfl
    hz' := by omega
    meet0 := by simp [siblingArm0, z']
    meet1 := by simp [harm1_step]
    floor0 := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [siblingArm0]
    floor0' := fun _ hi => by omega
    floor1 := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [Function.iterate_zero_apply, siblingArm1]
      omega
    floor1' := fun _ hi => by omega
  }
  have hrelC : relClockShift 1 0 1 0 = 0 := rfl
  have hbound : 2 * (1 + 0 + 1 + 0 + 2) * 2 ^ (relClockShift 1 0 1 0).natAbs ≤ 3 * z := by
    rw [hrelC]
    simp only [Int.natAbs_zero, pow_zero, mul_one]
    omega
  obtain ⟨_, hrelK⟩ := sharpened_integer_zero_relative_shift hcfg hbound
  have hd0 : clockShift 1 0 = -1 := rfl
  have hk0 : oddShift (siblingArm0 z) 1 (siblingArm0 z') 0 = -1 := by
    unfold oddShift oddCount siblingArm0
    simp [hodd]
  have hk1 : oddShift (siblingArm1 z) 1 (siblingArm1 z') 0 = -1 := by
    unfold oddShift oddCount
    simp [harm1_odd]
  exact ⟨hcfg, hbound, hrelC, hrelK, hd0, hk0, hk1⟩


/-! ## §6. Finite Replay `decide +kernel` Certificates -/

/-- Tail-recursive segment evaluator `(T₁^[n] x, oddCount x n, allDepartingAtLeast H)` for fast
in-kernel `decide +kernel` verification without `Finset.sum` overhead. -/
def evalSegment (H : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ × ℕ × Bool
  | 0, z, c, ok => (z, c, ok)
  | n + 1, z, c, ok => evalSegment H n (T₁ z) (c + z % 2) (ok && decide (H ≤ z))

private lemma evalSegment_spec (H : ℕ) :
    ∀ n z c ok,
      evalSegment H n z c ok =
        (T₁^[n] z, c + oddCount z n, ok && decide (∀ i < n, H ≤ T₁^[i] z)) := by
  intro n
  induction n with
  | zero =>
    intro z c ok
    simp [evalSegment, oddCount]
  | succ n ih =>
    intro z c ok
    rw [evalSegment, ih]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
    · rw [oddCount_succ_left, add_assoc]
    · rw [Bool.and_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hHz, hrest⟩ i hi
        cases i with
        | zero => exact hHz
        | succ i' =>
          rw [Function.iterate_succ_apply]
          exact hrest i' (Nat.lt_of_succ_lt_succ hi)
      · intro hall
        refine ⟨hall 0 (Nat.zero_lt_succ n), fun i' hi' => ?_⟩
        have := hall (i' + 1) (Nat.succ_lt_succ hi')
        rwa [Function.iterate_succ_apply] at this

/-- Executable boolean checker for `HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁`. -/
def checkHighDoubleCfg (H z z' n₀ n'₀ n₁ n'₁ : ℕ) : Bool :=
  let s0 := evalSegment H n₀ (siblingArm0 z) 0 true
  let s0' := evalSegment H n'₀ (siblingArm0 z') 0 true
  let s1 := evalSegment H n₁ (siblingArm1 z) 0 true
  let s1' := evalSegment H n'₁ (siblingArm1 z') 0 true
  decide (1 ≤ H) && decide (H ≤ z) && decide (H ≤ z') &&
    (s0.1 == s0'.1) && (s1.1 == s1'.1) &&
    s0.2.2 && s0'.2.2 && s1.2.2 && s1'.2.2

lemma highDoubleContinuation_of_check {H z z' n₀ n'₀ n₁ n'₁ : ℕ}
    (h : checkHighDoubleCfg H z z' n₀ n'₀ n₁ n'₁ = true) :
    HighDoubleContinuation H z z' n₀ n'₀ n₁ n'₁ := by
  unfold checkHighDoubleCfg at h
  rw [evalSegment_spec, evalSegment_spec, evalSegment_spec, evalSegment_spec] at h
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hm0⟩, hm1⟩, hf0⟩, hf0'⟩, hf1⟩, hf1'⟩
  exact ⟨h1, h2, h3, hm0, hm1, hf0, hf0', hf1, hf1'⟩

/-- Tail-recursive checker certifying `ReachesOneTwo x` and `tauOneTwo x = t`. -/
def checkTauOneTwo : ℕ → ℕ → Bool
  | 0, z => decide (z = 1 ∨ z = 2)
  | t + 1, z => decide (2 < z) && checkTauOneTwo t (T₁ z)

private lemma checkTauOneTwo_spec :
    ∀ t z, checkTauOneTwo t z = true →
      InOneTwo (T₁^[t] z) ∧ ∀ i < t, ¬ InOneTwo (T₁^[i] z) := by
  intro t
  induction t with
  | zero =>
    intro z h
    simp only [checkTauOneTwo, decide_eq_true_eq] at h
    exact ⟨h, fun _ hi => by omega⟩
  | succ t ih =>
    intro z h
    simp only [checkTauOneTwo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hgt2, hrest⟩ := h
    obtain ⟨hhit, hmin⟩ := ih (T₁ z) hrest
    refine ⟨?_, ?_⟩
    · rwa [Function.iterate_succ_apply]
    · intro i hi
      cases i with
      | zero =>
        simp only [Function.iterate_zero_apply, InOneTwo]
        omega
      | succ i' =>
        rw [Function.iterate_succ_apply]
        exact hmin i' (Nat.lt_of_succ_lt_succ hi)

lemma tauOneTwo_eq_of_check {x t : ℕ} (h : checkTauOneTwo t x = true) :
    ReachesOneTwo x ∧ tauOneTwo x = t := by
  obtain ⟨hhit, hmin⟩ := checkTauOneTwo_spec t x h
  have hr : ReachesOneTwo x := ⟨t, hhit⟩
  exact ⟨hr, (tauOneTwo_eq_iff hr).mpr ⟨hhit, hmin⟩⟩

private lemma oddCount_eq_of_evalSegment {x n c : ℕ}
    (h : (evalSegment 0 n x 0 true).2.1 = c) :
    oddCount x n = c := by
  rw [evalSegment_spec, zero_add] at h
  exact h

/-- **Certificate 1 — 4-Positive-Branch High-Floor Coalescence (`(z, z') = (6422, 9634)`,
`decide +kernel`):**
Neither $6422$ nor $9634$ lies on the other's orbit:
- Arm 0 ($6422$ in $2$ steps, $9634$ in $1$ step) meets at $4817 > 2$ with $d_0 = -1, k_0 = -1$;
- Arm 1 ($19268$ in $3$ steps, $28904$ in $2$ steps) meets at $7226 > 2$ with $d_1 = -1, k_1 = -1$;
- All four segments stay $\ge H = 3211$, and $2 (P + 2) \cdot 2^P = 5120 \le 9633 = 3 H$
  **unconditionally** forces $D = 0 \land K = 0$ while $d_0 = d_1 = -1 \ne 0$, preserving the
  exact $\{1, 2\}$-arrival difference $\tau(28904) - \tau(9634) = 79 - 79 = 0 = 80 - 80 =
  \tau(19268) - \tau(6422)$. -/
theorem cert_high_floor_disjoint_branches_z6422_zp9634 :
    HighDoubleContinuation 3211 6422 9634 2 1 3 2 ∧
      2 * (2 + 1 + 3 + 2 + 2) * 2 ^ (2 + 1 + 3 + 2) ≤ 3 * 3211 ∧
      clockShift 2 1 = -1 ∧
      clockShift 3 2 = -1 ∧
      relClockShift 2 1 3 2 = 0 ∧
      relOddShift 6422 9634 2 1 3 2 = 0 ∧
      tauOneTwo 6422 = 80 ∧
      tauOneTwo 9634 = 79 ∧
      tauOneTwo (siblingArm1 6422) = 80 ∧
      tauOneTwo (siblingArm1 9634) = 79 ∧
      (tauOneTwo (siblingArm1 9634) : ℤ) - (tauOneTwo 9634 : ℤ) =
        (tauOneTwo (siblingArm1 6422) : ℤ) - (tauOneTwo 6422 : ℤ) := by
  have hcfg : HighDoubleContinuation 3211 6422 9634 2 1 3 2 :=
    highDoubleContinuation_of_check (by decide +kernel)
  have hbound : 2 * (2 + 1 + 3 + 2 + 2) * 2 ^ (2 + 1 + 3 + 2) ≤ 3 * 3211 := by decide +kernel
  obtain ⟨hD0, hK0⟩ := unconditional_pathLen_zero_relative_shift hcfg hbound
  have ht0 := (tauOneTwo_eq_of_check (x := 6422) (t := 80) (by decide +kernel)).2
  have ht0' := (tauOneTwo_eq_of_check (x := 9634) (t := 79) (by decide +kernel)).2
  have ht1 := (tauOneTwo_eq_of_check (x := siblingArm1 6422) (t := 80) (by decide +kernel)).2
  have ht1' := (tauOneTwo_eq_of_check (x := siblingArm1 9634) (t := 79) (by decide +kernel)).2
  refine ⟨hcfg, hbound, rfl, rfl, hD0, hK0, ht0, ht0', ht1, ht1', ?_⟩
  rw [ht0, ht0', ht1, ht1']
  decide

/-- **Certificate 2 — Low-Height Sharpness Example (`(z, z') = (3, 4)`, `decide +kernel`):**
At small floor $H = 3$ ($P = 5$), both arms still meet at states $> 2$ ($4 > 2$ and $11 > 2$),
yet $(d_0, d_1) = (-3, 2)$ yields **$D = 5 \ne 0$** and **$K = 3 \ne 0$**, shifting the sibling
arrival-time difference from $\tau(11) - \tau(3) = 9 - 4 = 5$ to
$\tau(14) - \tau(4) = 11 - 1 = 10$ ($+5 = D$), consistent with $3 H = 9 < 448 = 2 (P + 2) \cdot 2^{|D|}$. -/
theorem cert_low_height_unequal_shift_z3_zp4 :
    HighDoubleContinuation 3 3 4 3 0 0 2 ∧
      2 < T₁^[3] (siblingArm0 3) ∧
      2 < T₁^[0] (siblingArm1 3) ∧
      relClockShift 3 0 0 2 = 5 ∧
      relOddShift 3 4 3 0 0 2 = 3 ∧
      3 * 3 < 2 * (3 + 0 + 0 + 2 + 2) * 2 ^ (relClockShift 3 0 0 2).natAbs ∧
      tauOneTwo 3 = 4 ∧
      tauOneTwo 4 = 1 ∧
      tauOneTwo (siblingArm1 3) = 9 ∧
      tauOneTwo (siblingArm1 4) = 11 ∧
      ((tauOneTwo (siblingArm1 4) : ℤ) - (tauOneTwo 4 : ℤ)) -
        ((tauOneTwo (siblingArm1 3) : ℤ) - (tauOneTwo 3 : ℤ)) = 5 := by
  have hcfg : HighDoubleContinuation 3 3 4 3 0 0 2 :=
    highDoubleContinuation_of_check (by decide +kernel)
  have hgt0 : 2 < T₁^[3] (siblingArm0 3) := by decide +kernel
  have hgt1 : 2 < T₁^[0] (siblingArm1 3) := by decide +kernel
  have hc0 : oddCount (siblingArm0 3) 3 = 2 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hc0' : oddCount (siblingArm0 4) 0 = 0 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hc1 : oddCount (siblingArm1 3) 0 = 0 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hc1' : oddCount (siblingArm1 4) 2 = 1 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hK : relOddShift 3 4 3 0 0 2 = 3 := by
    unfold relOddShift oddShift
    rw [hc0, hc0', hc1, hc1']
    decide
  have ht0 := (tauOneTwo_eq_of_check (x := 3) (t := 4) (by decide +kernel)).2
  have ht0' := (tauOneTwo_eq_of_check (x := 4) (t := 1) (by decide +kernel)).2
  have ht1 := (tauOneTwo_eq_of_check (x := siblingArm1 3) (t := 9) (by decide +kernel)).2
  have ht1' := (tauOneTwo_eq_of_check (x := siblingArm1 4) (t := 11) (by decide +kernel)).2
  refine ⟨hcfg, hgt0, hgt1, rfl, hK, by decide +kernel, ht0, ht0', ht1, ht1', ?_⟩
  rw [ht0, ht0', ht1, ht1']
  decide

/-- **Certificate 3 — Necessity of the $|D|$-Growth Factor (`(z, z') = (8, 16)`, `decide +kernel`):**
At $(z, z') = (8, 16)$ with $(n_0, n'_0) = (0, 1)$ (meeting at $8 > 2$) and $(n_1, n'_1) = (0, 9)$
(meeting at $26 > 2$), all departing states stay $\ge H = 8$ with $P = 10$.
Without the $2^{|D|}$ factor, **$3 H = 24 = 2 (P + 2)$ holds with equality**, YET
$(D, K) = (8, 5) \ne (0, 0)$ (reflecting the close rational approximation $2^8 = 256 \approx 243 = 3^5$,
while $3 H = 24 < 6144 = 2 (P + 2) \cdot 2^{|D|}$), shifting the sibling arrival-time difference
by $+8$ steps ($5 \to 13$). -/
theorem cert_two_pow_D_factor_necessity_z8_zp16 :
    HighDoubleContinuation 8 8 16 0 1 0 9 ∧
      3 * 8 = 2 * (0 + 1 + 0 + 9 + 2) ∧
      relClockShift 0 1 0 9 = 8 ∧
      relOddShift 8 16 0 1 0 9 = 5 ∧
      3 * 8 < 2 * (0 + 1 + 0 + 9 + 2) * 2 ^ (relClockShift 0 1 0 9).natAbs ∧
      tauOneTwo 8 = 2 ∧
      tauOneTwo 16 = 3 ∧
      tauOneTwo (siblingArm1 8) = 7 ∧
      tauOneTwo (siblingArm1 16) = 16 ∧
      ((tauOneTwo (siblingArm1 16) : ℤ) - (tauOneTwo 16 : ℤ)) -
        ((tauOneTwo (siblingArm1 8) : ℤ) - (tauOneTwo 8 : ℤ)) = 8 := by
  have hcfg : HighDoubleContinuation 8 8 16 0 1 0 9 :=
    highDoubleContinuation_of_check (by decide +kernel)
  have hc0 : oddCount (siblingArm0 8) 0 = 0 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hc0' : oddCount (siblingArm0 16) 1 = 0 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hc1 : oddCount (siblingArm1 8) 0 = 0 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hc1' : oddCount (siblingArm1 16) 9 = 5 := oddCount_eq_of_evalSegment (by decide +kernel)
  have hK : relOddShift 8 16 0 1 0 9 = 5 := by
    unfold relOddShift oddShift
    rw [hc0, hc0', hc1, hc1']
    decide
  have ht0 := (tauOneTwo_eq_of_check (x := 8) (t := 2) (by decide +kernel)).2
  have ht0' := (tauOneTwo_eq_of_check (x := 16) (t := 3) (by decide +kernel)).2
  have ht1 := (tauOneTwo_eq_of_check (x := siblingArm1 8) (t := 7) (by decide +kernel)).2
  have ht1' := (tauOneTwo_eq_of_check (x := siblingArm1 16) (t := 16) (by decide +kernel)).2
  refine ⟨hcfg, rfl, rfl, hK, by decide +kernel, ht0, ht0', ht1, ht1', ?_⟩
  rw [ht0, ht0', ht1, ht1']
  decide

end Collatz.DoubleContinuationShift
