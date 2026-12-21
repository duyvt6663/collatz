import Collatz.Statements
import Collatz.Cycles

/-!
# 2-Adic Sign-Mirror Block Duality, Pre-Contraction Breakdown Regimes, & Sharp `W1982` Cut Threshold

Machine-checked formalization of the Wave-10 referee breakthrough theorems on **`W2055`**
(`N4820` / `#14110` / `TK548`, *"An aligned binary block has the relative binomial count law even
at exponentially rare counts before contraction"*) and **`W1982`** (`TK536` / `N4753`, *"The two
last success branches separately force both quartet signs at the central deadline and at infinity"*):

1. **§1. Pillar 1 — Exact 2-Adic `3n+1` vs `3n-1` Shortcut Parity & Block Distribution Mirror
   Duality (`N4820` / `#14110`)**:
   - Defines the positive shortcut map $T_+ = \text{Collatz.T₁}$ ($2m \mapsto m$, $2m+1 \mapsto 3m+2$)
     and negative shortcut map $T_-$ ($2m \mapsto m$, $2m+1 \mapsto 3m+1$, $0 \mapsto 0$), proving
     that **both** satisfy the affine dyadic lifting law
     $T_\pm^{[s]}(r + q \cdot 2^s) = T_\pm^{[s]}(r) + q \cdot 3^{K_s^\pm(r)}$ and exact binomial
     unconditional law $\sum_{x < 2^n} \mathbf{1}_{K_n^\pm(x) = k} = \binom{n}{k}$.
   - Proves the exact 2-adic complement conjugacy: for $n \ge 1$ and $1 \le x \le 2^n - 1$,
     $T_+(x) + T_-(2^n - x) = 2^{n-1}$ (even $x$) or $3 \cdot 2^{n-1}$ (odd $x$), hence
     $T_+(x) + T_-(2^n - x) \equiv 0 \pmod{2^{n-1}}$, **identical $n$-step parity vectors**, and
     $$K_n^-(x) = K_n^+\bigl((2^n - x) \bmod 2^n\bigr) \qquad (0 \le x < 2^n).$$
   - For aligned binary blocks $B_U = [2^b U, 2^b(U + 1))$ ($0 \le U < 2^{n-b}$, $1 \le b \le n$)
     with empirical odd-count laws $P_U^\pm(k) = 2^{-b} \lvert \{x \in B_U : K_n^\pm(x) = k\} \rvert$:
     - Universal boundary-shift bound:
       $\lvert P_U^-(k) - P_{2^{n-b} - 1 - U}^+(k) \rvert \le 2^{-b}$;
     - **Exact block distribution equality** whenever $k > n - b$:
       $P_U^-(k) = P_{2^{n-b} - 1 - U}^+(k)$ and $\mathcal{E}_{\mathrm{rel}}^-(b, n, k) =
       \mathcal{E}_{\mathrm{rel}}^+(b, n, k)$.

2. **§2. Pillar 2 — Sharp Breakdown Regimes 1–3, Universal Atomicity Lower Bound, & In-Kernel
   Branch-Coalescence Certificates (`N4820` / `#14110`)**:
   - **Breakdown 1**: proves $K_n^+(x) = 0 \iff x = 0$ on $[0, 2^n)$, yielding the exact closed-form
     extreme-tail relative $L^1$ error $2(1 - 2^{-(n-b)})$, and proves the **universal discrete
     atomicity lower bound** $\mathbb{E}_U \lvert P_U(k) - p \rvert / p = 2 \lvert \{U : P_U(k) = 0\} \rvert / M
     \ge 2(1 - 2^b p)$ for every $p \in (0, 2^{-b}]$ and every $2^{-b}\mathbb{N}$-valued block law
     with mean $p$.
   - Builds a verified pruned dyadic-lifting binary-tree evaluator (`BTree`) bridged directly to
     `blockHitsMap` and `relL1Error`, certifying in-kernel (`decide +kernel`):
     - Identical rational central relative $L^1$ errors on `3n+1` and `3n-1` at
       $(b, n) \in \{(4, 6), (6, 9), (8, 12)\}$: `1/5`, `4/21`, `19/168`;
     - **Breakdown 2** at $(b, n, k) = (10, 18, 4)$ ($2^{10} p_{18}(4) = 765/64 > 11$, yet branch
       width $3^4 / 2^8 = 81/256 < 1$): **$106$ of $256$** blocks have $P_U^+(4) = 0$; block $U = 59$
       has **$48$** count-$4$ inputs **all coalescing onto $T_1^{[18]}(x) = 19$**; relative $L^1$
       error is `95711 / 97920`, whereas at $k = 6$ ($729 / 256 > 1$) empty blocks drop to `0` of
       `256` (`44853 / 198016`);
     - **Breakdown 3** post-contraction at $(b, n, k) = (3, 15, 7)$: relative $L^1$ error
       `13473209 / 13178880 > 1`.

3. **§3. Pillar 3 — `W2055` §2 Single-Spacing Shift, Trit-Vanishing, & $m = 20$ Central Ternary
   Crossover**:
   - Proves symbolically for all $m \ge 0, x_0 \in \mathbb{N}$ ($y = K_m^+(x_0)$):
     $2^m (T_1^{[m]}(x_0) + 1) \le 3^y (x_0 + 2^m)$ (hence $2^m T_1^{[m]}(x_0) < 3^y x_0 + 3^y \cdot 2^m$),
     deducing that $x_0 < 3 \cdot 2^m \implies T_1^{[m]}(x_0) < 3^{y+1} + 3^y < 2 \cdot 3^{y+1}$
     (at most **one spacing** $3^{y+1}$ shift) and mod-$3^{y+1}$ trit-vanishing under $+3 \cdot 2^m h$.
   - Proves that **$m = 20$ ($r = 10$)** is the exact threshold where $\binom{2r}{r}$ overtakes
     $3^{r+1}$: $\binom{2r}{r} < 3^{r+1}$ for $1 \le r \le 9$, while $\binom{20}{10} = 184{,}756 >
     177{,}147 = 3^{11}$ and $\binom{2r}{r} > 3^{r+1}$ for all $r \ge 10$.

4. **§4. Pillar 4 — `W1982` Eq. (1) Sharp Threshold Strengthening from $n > 2^{r+1}$ to
   Necessary-and-Sufficient $n > 2^r$**:
   - For $C_r = \{z > 2 : \tau_{\{1,2\}}(z) = r\}$ ($r \ge 1$), proves failure of `W1982` Eq. (1) at
     $n = 2^r, t = r$ ($\tau(2^r) = r - 1 < r$, orbit misses $C_r$, $1 \ne 0 + 0$) and proves
     sharp validity for **all $n > 2^r$**, all $E \subseteq C_r$, and all $t \ge r$ (and at
     $t = \infty$), yielding the exact threshold characterization
     $(\forall n > N_0,\; \text{Eq. (1) holds}) \iff 2^r \le N_0$.
-/

namespace Collatz.SignMirrorBlockBreakdown

open Collatz Collatz.Cycles

/-! ## §1. Pillar 1: Exact 2-Adic `3n+1` vs `3n-1` Shortcut Duality & Block Mirror Theorem -/

/-- Positive (`3n + 1`) shortcut map $T_+(x) = \text{Collatz.T₁}(x)$. -/
abbrev TPlus : ℕ → ℕ := T₁

/-- Negative (`3n - 1`) mirror shortcut map $T_-(x)$: $x / 2$ if $x$ is even (so $T_-(0) = 0$),
and $(3x - 1) / 2$ if $x$ is odd. -/
def TMinus (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

/-- Parametric $n$-step odd-departure count $K_n^F(x) = \sum_{i=0}^{n-1} (F^{[i]}(x) \bmod 2)$. -/
def oddCountMap (F : ℕ → ℕ) (x n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, F^[i] x % 2

/-- Positive $n$-step odd-departure count $K_n^+(x)$ (`= Collatz.Cycles.oddCount x n`). -/
abbrev oddCountPlus (x n : ℕ) : ℕ := oddCountMap T₁ x n

/-- Negative $n$-step odd-departure count $K_n^-(x)$. -/
abbrev oddCountMinus (x n : ℕ) : ℕ := oddCountMap TMinus x n

/-- Parametric $n$-step parity vector $(F^{[0]}(x) \bmod 2, \dots, F^{[n-1]}(x) \bmod 2)$. -/
def parityVecMap (F : ℕ → ℕ) (x n : ℕ) : Fin n → ℕ :=
  fun i => F^[(i : ℕ)] x % 2

/-- Positive $n$-step parity vector under $T_+$. -/
abbrev parityVecPlus (x n : ℕ) : Fin n → ℕ := parityVecMap T₁ x n

/-- Negative $n$-step parity vector under $T_-$. -/
abbrev parityVecMinus (x n : ℕ) : Fin n → ℕ := parityVecMap TMinus x n

theorem oddCountPlus_eq_oddCount (x n : ℕ) : oddCountPlus x n = oddCount x n := rfl

lemma TMinus_zero : TMinus 0 = 0 := rfl

lemma TMinus_even {x : ℕ} (h : x % 2 = 0) : TMinus x = x / 2 := by
  simp [TMinus, h]

lemma TMinus_odd {x : ℕ} (h : x % 2 = 1) : TMinus x = (3 * x - 1) / 2 := by
  simp [TMinus, h]

lemma T₁_two_mul (m : ℕ) : T₁ (2 * m) = m := by
  unfold T₁
  rw [if_pos (by omega)]
  omega

lemma TMinus_two_mul (m : ℕ) : TMinus (2 * m) = m := by
  unfold TMinus
  rw [if_pos (by omega)]
  omega

lemma oddCountMap_zero_right (F : ℕ → ℕ) (x : ℕ) : oddCountMap F x 0 = 0 := by
  simp [oddCountMap]

lemma oddCountMap_succ_right (F : ℕ → ℕ) (x n : ℕ) :
    oddCountMap F x (n + 1) = oddCountMap F x n + F^[n] x % 2 := by
  unfold oddCountMap
  exact Finset.sum_range_succ _ n

lemma oddCountMap_succ_left (F : ℕ → ℕ) (x n : ℕ) :
    oddCountMap F x (n + 1) = x % 2 + oddCountMap F (F x) n := by
  unfold oddCountMap
  rw [Finset.sum_range_succ']
  have hsum :
      (∑ i ∈ Finset.range n, F^[i + 1] x % 2) =
        ∑ i ∈ Finset.range n, F^[i] (F x) % 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply]
  rw [hsum, Function.iterate_zero_apply, add_comm]

lemma oddCountMap_add (F : ℕ → ℕ) (x a b : ℕ) :
    oddCountMap F x (a + b) = oddCountMap F x a + oddCountMap F (F^[a] x) b := by
  induction b with
  | zero => simp [oddCountMap_zero_right]
  | succ b ih =>
    rw [Nat.add_succ, oddCountMap_succ_right, ih, oddCountMap_succ_right,
      add_comm a b, Function.iterate_add_apply, add_assoc]

lemma oddCountMap_le_steps (F : ℕ → ℕ) (x n : ℕ) : oddCountMap F x n ≤ n := by
  induction n with
  | zero => simp [oddCountMap]
  | succ n ih =>
    rw [oddCountMap_succ_right]
    have hmod : F^[n] x % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega

lemma oddCountMap_zero_start {F : ℕ → ℕ} (h0 : F 0 = 0) (n : ℕ) : oddCountMap F 0 n = 0 := by
  have hiter : ∀ i, F^[i] 0 = 0 := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, h0]
  unfold oddCountMap
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hiter i]
  rfl

/-- Unified dyadic-3-adic shortcut interface satisfied by both $T_+$ (`T₁`) and $T_-$ (`TMinus`). -/
structure IsDyadicThreeShortcut (F : ℕ → ℕ) : Prop where
  map_zero : F 0 = 0
  map_two_mul : ∀ m : ℕ, F (2 * m) = m
  iterate_lift : ∀ r q s : ℕ, F^[s] (r + q * 2 ^ s) = F^[s] r + q * 3 ^ oddCountMap F r s

/-- Affine dyadic lifting for $T_+$: $T_1^{[s]}(r + q \cdot 2^s) = T_1^{[s]}(r) + q \cdot 3^{K_s^+(r)}$. -/
theorem iterate_T₁_add_two_pow_mul (r q s : ℕ) :
    T₁^[s] (r + q * 2 ^ s) = T₁^[s] r + q * 3 ^ oddCountPlus r s := by
  induction s generalizing r q with
  | zero => simp [oddCountPlus, oddCountMap]
  | succ s ih =>
    unfold oddCountPlus at ih ⊢
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCountMap_succ_left]
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have hstep : T₁ (r + q * 2 ^ (s + 1)) = T₁ r + q * 2 ^ s := by
        have hmul2 : q * 2 ^ (s + 1) = 2 * (q * 2 ^ s) := by
          rw [pow_succ]
          ring
        rw [hmul2]
        set m := q * 2 ^ s
        unfold T₁
        have hev : (r + 2 * m) % 2 = 0 := by omega
        rw [if_pos hev, if_pos hr0]
        omega
      rw [hstep, hr0, zero_add]
      exact ih (T₁ r) q
    · have hstep : T₁ (r + q * 2 ^ (s + 1)) = T₁ r + (3 * q) * 2 ^ s := by
        have hmul2 : q * 2 ^ (s + 1) = 2 * (q * 2 ^ s) := by
          rw [pow_succ]
          ring
        have h3m : (3 * q) * 2 ^ s = 3 * (q * 2 ^ s) := by ring
        rw [hmul2, h3m]
        set m := q * 2 ^ s
        unfold T₁
        have hod : (r + 2 * m) % 2 = 1 := by omega
        rw [if_neg (by omega), if_neg (by omega)]
        omega
      rw [hstep, hr1, ih (T₁ r) (3 * q)]
      ring

/-- Affine dyadic lifting for $T_-$: $T_-^{[s]}(r + q \cdot 2^s) = T_-^{[s]}(r) + q \cdot 3^{K_s^-(r)}$. -/
theorem iterate_TMinus_add_two_pow_mul (r q s : ℕ) :
    TMinus^[s] (r + q * 2 ^ s) = TMinus^[s] r + q * 3 ^ oddCountMinus r s := by
  induction s generalizing r q with
  | zero => simp [oddCountMinus, oddCountMap]
  | succ s ih =>
    unfold oddCountMinus at ih ⊢
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCountMap_succ_left]
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have hstep : TMinus (r + q * 2 ^ (s + 1)) = TMinus r + q * 2 ^ s := by
        have hmul2 : q * 2 ^ (s + 1) = 2 * (q * 2 ^ s) := by
          rw [pow_succ]
          ring
        rw [hmul2]
        set m := q * 2 ^ s
        unfold TMinus
        have hev : (r + 2 * m) % 2 = 0 := by omega
        rw [if_pos hev, if_pos hr0]
        omega
      rw [hstep, hr0, zero_add]
      exact ih (TMinus r) q
    · have hstep : TMinus (r + q * 2 ^ (s + 1)) = TMinus r + (3 * q) * 2 ^ s := by
        have hmul2 : q * 2 ^ (s + 1) = 2 * (q * 2 ^ s) := by
          rw [pow_succ]
          ring
        have h3m : (3 * q) * 2 ^ s = 3 * (q * 2 ^ s) := by ring
        rw [hmul2, h3m]
        set m := q * 2 ^ s
        unfold TMinus
        have hod : (r + 2 * m) % 2 = 1 := by omega
        rw [if_neg (by omega), if_neg (by omega)]
        omega
      rw [hstep, hr1, ih (TMinus r) (3 * q)]
      ring

lemma isDyadicThreeShortcut_T₁ : IsDyadicThreeShortcut T₁ :=
  ⟨by decide, T₁_two_mul, iterate_T₁_add_two_pow_mul⟩

lemma isDyadicThreeShortcut_TMinus : IsDyadicThreeShortcut TMinus :=
  ⟨rfl, TMinus_two_mul, iterate_TMinus_add_two_pow_mul⟩

private lemma three_pow_mod_two (c : ℕ) : 3 ^ c % 2 = 1 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Mod-$2^n$ periodicity of the $n$-step parity vector and odd-departure count. -/
theorem parityVec_and_oddCount_mod_two_pow {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F)
    (x n : ℕ) :
    parityVecMap F x n = parityVecMap F (x % 2 ^ n) n ∧
      oddCountMap F x n = oddCountMap F (x % 2 ^ n) n := by
  have hbit : ∀ i < n, F^[i] x % 2 = F^[i] (x % 2 ^ n) % 2 := by
    intro i hi
    have hdecomp : x = x % 2 ^ n + (x / 2 ^ n * 2 ^ (n - i)) * 2 ^ i := by
      have hpow : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
        rw [← pow_add, show n - i + i = n by omega]
      have hdiv := Nat.mod_add_div x (2 ^ n)
      calc
        x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := hdiv.symm
        _ = x % 2 ^ n + (x / 2 ^ n * 2 ^ (n - i)) * 2 ^ i := by rw [hpow]; ring
    conv_lhs => rw [hdecomp]
    rw [hF.iterate_lift (x % 2 ^ n) (x / 2 ^ n * 2 ^ (n - i)) i]
    have hpos : 1 ≤ n - i := by omega
    have heven : ((x / 2 ^ n * 2 ^ (n - i)) * 3 ^ oddCountMap F (x % 2 ^ n) i) % 2 = 0 := by
      obtain ⟨d, hd⟩ : ∃ d, n - i = d + 1 := ⟨n - i - 1, by omega⟩
      have hmul2 :
          (x / 2 ^ n * 2 ^ (n - i)) * 3 ^ oddCountMap F (x % 2 ^ n) i =
            2 * (x / 2 ^ n * 2 ^ d * 3 ^ oddCountMap F (x % 2 ^ n) i) := by
        rw [hd, pow_succ]
        ring
      rw [hmul2, Nat.mul_mod_right]
    omega
  refine ⟨?_, ?_⟩
  · funext i
    exact hbit i.1 i.2
  · unfold oddCountMap
    refine Finset.sum_congr rfl fun i hi => ?_
    exact hbit i (Finset.mem_range.mp hi)

lemma oddCountMap_add_two_pow_mul {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F) (r q s : ℕ) :
    oddCountMap F (r + q * 2 ^ s) s = oddCountMap F r s := by
  have h1 := (parityVec_and_oddCount_mod_two_pow hF (r + q * 2 ^ s) s).2
  have h2 := (parityVec_and_oddCount_mod_two_pow hF r s).2
  have hmod : (r + q * 2 ^ s) % 2 ^ s = r % 2 ^ s := by
    rw [mul_comm q, Nat.add_mul_mod_self_left]
  rw [h1, hmod, ← h2]

/-- Two lifts $r$ and $r + 2^s$ have opposite parity at step $s$, so their $(s + 1)$-step odd
counts split into $\{c, c + 1\}$. -/
lemma iterate_add_two_pow_parity {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F) (r s : ℕ) :
    F^[s] (r + 2 ^ s) % 2 = 1 - F^[s] r % 2 := by
  have h := hF.iterate_lift r 1 s
  simp only [one_mul] at h
  have h3 := three_pow_mod_two (oddCountMap F r s)
  rw [h]
  omega

/-- **Exact Binomial Total Count across $[0, 2^n)$:**
For both $T_+$ and $T_-$, exactly $\binom{n}{k}$ inputs $0 \le x < 2^n$ have $n$-step odd count $k$. -/
theorem card_oddCountMap_eq_choose {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F) (n k : ℕ) :
    ((Finset.range (2 ^ n)).filter (fun x => oddCountMap F x n = k)).card = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [oddCountMap]
    | succ k => simp [oddCountMap]
  | succ n ih =>
    rw [Finset.card_filter]
    have hsplit : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
    rw [hsplit, Finset.sum_range_add]
    have hpair :
        (∑ x ∈ Finset.range (2 ^ n),
          if oddCountMap F x (n + 1) = k then (1 : ℕ) else 0) +
        (∑ x ∈ Finset.range (2 ^ n),
          if oddCountMap F (2 ^ n + x) (n + 1) = k then (1 : ℕ) else 0) =
        ∑ x ∈ Finset.range (2 ^ n),
          ((if oddCountMap F x n = k then (1 : ℕ) else 0) +
           (if oddCountMap F x n + 1 = k then (1 : ℕ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcomm : 2 ^ n + x = x + 1 * 2 ^ n := by ring
      have hc : oddCountMap F (2 ^ n + x) n = oddCountMap F x n := by
        rw [hcomm]
        exact oddCountMap_add_two_pow_mul hF x 1 n
      have hp : F^[n] (2 ^ n + x) % 2 = 1 - F^[n] x % 2 := by
        rw [add_comm]
        exact iterate_add_two_pow_parity hF x n
      rw [oddCountMap_succ_right, oddCountMap_succ_right, hc, hp]
      rcases Nat.mod_two_eq_zero_or_one (F^[n] x) with h0 | h1
      · simp [h0]
      · simp [h1, add_comm]
    rw [hpair, Finset.sum_add_distrib]
    cases k with
    | zero =>
      have hsecond :
          (∑ x ∈ Finset.range (2 ^ n),
            if oddCountMap F x n + 1 = 0 then (1 : ℕ) else 0) = 0 := by
        simp
      rw [hsecond, add_zero, ← Finset.card_filter, ih 0, Nat.choose_zero_right,
        Nat.choose_zero_right]
    | succ k' =>
      have hsecond :
          (∑ x ∈ Finset.range (2 ^ n),
            if oddCountMap F x n + 1 = k' + 1 then (1 : ℕ) else 0) =
          ∑ x ∈ Finset.range (2 ^ n),
            if oddCountMap F x n = k' then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
      rw [hsecond, ← Finset.card_filter, ← Finset.card_filter, ih (k' + 1), ih k',
        Nat.choose_succ_succ, add_comm]

theorem card_oddCountPlus_eq_choose (n k : ℕ) :
    ((Finset.range (2 ^ n)).filter (fun x => oddCountPlus x n = k)).card = Nat.choose n k :=
  card_oddCountMap_eq_choose isDyadicThreeShortcut_T₁ n k

theorem card_oddCountMinus_eq_choose (n k : ℕ) :
    ((Finset.range (2 ^ n)).filter (fun x => oddCountMinus x n = k)).card = Nat.choose n k :=
  card_oddCountMap_eq_choose isDyadicThreeShortcut_TMinus n k

/-! ### Exact 2-Adic Complement Conjugacy (`T_+` vs `T_-`) -/

/-- **Explicit 1-Step 2-Adic Complement Identity (`N4820` / `#14110`):**
For all $n \ge 1$ and $1 \le x \le 2^n - 1$:
1. $x$ and $2^n - x$ have identical parity;
2. $T_+(x) + T_-(2^n - x) = 2^{n-1}$ if $x$ is even, and $3 \cdot 2^{n-1}$ if $x$ is odd;
3. $T_+(x) + T_-(2^n - x) \equiv 0 \pmod{2^{n-1}}$ (and when $n \ge 2$, $T_+(x)$ and $T_-(2^n - x)$
   have identical parity). -/
theorem T₁_add_TMinus_complement_explicit {n x : ℕ} (hn : 1 ≤ n) (hx1 : 1 ≤ x)
    (hxn : x ≤ 2 ^ n - 1) :
    (2 ^ n - x) % 2 = x % 2 ∧
      T₁ x + TMinus (2 ^ n - x) =
        (if x % 2 = 0 then 2 ^ (n - 1) else 3 * 2 ^ (n - 1)) ∧
      (T₁ x + TMinus (2 ^ n - x)) % 2 ^ (n - 1) = 0 ∧
      (2 ≤ n → (T₁ x) % 2 = (TMinus (2 ^ n - x)) % 2) := by
  let _ := hx1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hlt : x < 2 * 2 ^ m := by omega
  have hpar : (2 ^ (m + 1) - x) % 2 = x % 2 := by omega
  have hsum :
      T₁ x + TMinus (2 ^ (m + 1) - x) =
        if x % 2 = 0 then 2 ^ m else 3 * 2 ^ m := by
    rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1'
    · have hcomp0 : (2 ^ (m + 1) - x) % 2 = 0 := by omega
      unfold T₁ TMinus
      rw [if_pos hx0, if_pos hcomp0, if_pos hx0]
      omega
    · have hcomp1 : (2 ^ (m + 1) - x) % 2 = 1 := by omega
      unfold T₁ TMinus
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
  have hmod : (T₁ x + TMinus (2 ^ (m + 1) - x)) % 2 ^ m = 0 := by
    rw [hsum]
    split_ifs with hx0
    · exact Nat.mod_self _
    · exact Nat.mul_mod_left 3 (2 ^ m)
  refine ⟨hpar, ?_, ?_, ?_⟩
  · simpa using hsum
  · simpa using hmod
  · intro hm2
    have hm1 : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hdiv2 : (T₁ x + TMinus (2 ^ (m' + 1 + 1) - x)) % 2 = 0 := by
      rw [hsum]
      split_ifs <;> rw [pow_succ] <;> omega
    omega

/-- Modular 2-adic complement step invariant: whenever $a + b \equiv 0 \pmod{2^{s+1}}$,
$a$ and $b$ have identical parity and $T_+(a) + T_-(b) \equiv 0 \pmod{2^s}$. -/
lemma T₁_TMinus_mod_complement_step {s a b : ℕ} (h : (a + b) % 2 ^ (s + 1) = 0) :
    a % 2 = b % 2 ∧ (T₁ a + TMinus b) % 2 ^ s = 0 := by
  have hdvd : 2 ^ (s + 1) ∣ a + b := Nat.dvd_of_mod_eq_zero h
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : a + b = 2 * (q * 2 ^ s) := by
    rw [hq, pow_succ]
    ring
  have hpar : a % 2 = b % 2 := by omega
  refine ⟨hpar, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · have hb0 : b % 2 = 0 := by omega
    unfold T₁ TMinus
    rw [if_pos ha0, if_pos hb0]
    have hhalf : a / 2 + b / 2 = q * 2 ^ s := by omega
    rw [hhalf, mul_comm, Nat.mul_mod_right]
  · have hb1 : b % 2 = 1 := by omega
    unfold T₁ TMinus
    rw [if_neg (by omega), if_neg (by omega)]
    have h3mul : 3 * (q * 2 ^ s) = (3 * q) * 2 ^ s := by ring
    have h3 : (3 * a + 1) / 2 + (3 * b - 1) / 2 = (3 * q) * 2 ^ s := by omega
    rw [h3, mul_comm, Nat.mul_mod_right]

/-- Multi-step modular complement conjugacy: if $a + b \equiv 0 \pmod{2^n}$, then $a$ under $T_+$
and $b$ under $T_-$ have **identical $n$-step parity vectors** and **equal $n$-step odd counts**. -/
theorem parityVec_and_oddCount_of_add_mod_two_pow {a b n : ℕ} (h : (a + b) % 2 ^ n = 0) :
    parityVecPlus a n = parityVecMinus b n ∧
      oddCountMinus b n = oddCountPlus a n := by
  have hiter :
      ∀ i ≤ n, (T₁^[i] a + TMinus^[i] b) % 2 ^ (n - i) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using h
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hexp : n - i = (n - (i + 1)) + 1 := by omega
      rw [hexp] at hprev
      have hstep := (T₁_TMinus_mod_complement_step hprev).2
      rwa [Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hbit : ∀ i < n, T₁^[i] a % 2 = TMinus^[i] b % 2 := by
    intro i hi
    have hcur := hiter i (by omega)
    have hexp : n - i = (n - i - 1) + 1 := by omega
    rw [hexp] at hcur
    exact (T₁_TMinus_mod_complement_step hcur).1
  refine ⟨?_, ?_⟩
  · funext i
    exact hbit i.1 i.2
  · unfold oddCountMinus oddCountPlus oddCountMap
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (hbit i (Finset.mem_range.mp hi)).symm

/-- **Exact 2-Adic Sign-Mirror Identity (`N4820` / `#14110`):**
For every $n \ge 0$ and every $0 \le x < 2^n$, $x$ under $T_-$ and $(2^n - x) \bmod 2^n$ under
$T_+$ have identical $n$-step parity vectors and satisfy
$$K_n^-(x) = K_n^+\bigl((2^n - x) \bmod 2^n\bigr).$$ -/
theorem sign_mirror_parity_and_oddCount {n x : ℕ} (hx : x < 2 ^ n) :
    parityVecMinus x n = parityVecPlus ((2 ^ n - x) % 2 ^ n) n ∧
      oddCountMinus x n = oddCountPlus ((2 ^ n - x) % 2 ^ n) n := by
  have hsum : (((2 ^ n - x) % 2 ^ n) + x) % 2 ^ n = 0 := by
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hlt : 2 ^ n - x < 2 ^ n := by omega
      rw [Nat.mod_eq_of_lt hlt, show 2 ^ n - x + x = 2 ^ n by omega, Nat.mod_self]
  obtain ⟨hp, hc⟩ := parityVec_and_oddCount_of_add_mod_two_pow hsum
  exact ⟨hp.symm, hc⟩

/-! ### Aligned Binary Blocks, Empirical Laws $P_U^\pm(k)$, & Exact Block Mirror Theorem -/

/-- Aligned binary block $B_U = [2^b U, 2^b(U + 1))$ of size $2^b$. -/
def alignedBlock (b U : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ b * U) (2 ^ b * (U + 1))

/-- Number of inputs $x \in B_U$ with $K_n^F(x) = k$. -/
def blockHitsMap (F : ℕ → ℕ) (b n U k : ℕ) : ℕ :=
  ((alignedBlock b U).filter (fun x => oddCountMap F x n = k)).card

abbrev blockHitsPlus (b n U k : ℕ) : ℕ := blockHitsMap T₁ b n U k
abbrev blockHitsMinus (b n U k : ℕ) : ℕ := blockHitsMap TMinus b n U k

/-- Empirical block count probability $P_U^F(k) = 2^{-b} \lvert \{x \in B_U : K_n^F(x) = k\} \rvert \in \mathbb{Q}$. -/
def blockLawMap (F : ℕ → ℕ) (b n U k : ℕ) : ℚ :=
  (blockHitsMap F b n U k : ℚ) / (2 ^ b : ℚ)

abbrev blockLawPlus (b n U k : ℕ) : ℚ := blockLawMap T₁ b n U k
abbrev blockLawMinus (b n U k : ℕ) : ℚ := blockLawMap TMinus b n U k

/-- Fair binomial count law $p_n(k) = 2^{-n} \binom{n}{k} \in \mathbb{Q}$. -/
def binomLaw (n k : ℕ) : ℚ :=
  (Nat.choose n k : ℚ) / (2 ^ n : ℚ)

/-- Mean relative $L^1$ error $\mathbb{E}_U \bigl[\lvert P_U^F(k) - p_n(k) \rvert / p_n(k)\bigr] \in \mathbb{Q}$
across the $2^{n - b}$ high quotients $0 \le U < 2^{n - b}$. -/
def relL1ErrorMap (F : ℕ → ℕ) (b n k : ℕ) : ℚ :=
  ((1 : ℚ) / (2 ^ (n - b) : ℚ)) *
    ∑ U ∈ Finset.range (2 ^ (n - b)),
      |blockLawMap F b n U k - binomLaw n k| / binomLaw n k

abbrev relL1ErrorPlus (b n k : ℕ) : ℚ := relL1ErrorMap T₁ b n k
abbrev relL1ErrorMinus (b n k : ℕ) : ℚ := relL1ErrorMap TMinus b n k

lemma blockHitsMap_eq_sum_range (F : ℕ → ℕ) (b n U k : ℕ) :
    blockHitsMap F b n U k =
      ∑ r ∈ Finset.range (2 ^ b),
        if oddCountMap F (2 ^ b * U + r) n = k then 1 else 0 := by
  unfold blockHitsMap alignedBlock
  rw [Finset.card_filter]
  have hlen : 2 ^ b * (U + 1) = 2 ^ b * U + 2 ^ b := by ring
  rw [hlen]
  refine Finset.sum_bij (fun x _ => x - 2 ^ b * U) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_Ico] at hx₁ hx₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨2 ^ b * U + r, ?_, by omega⟩
    rw [Finset.mem_Ico]
    omega
  · intro x hx
    rw [Finset.mem_Ico] at hx
    rw [show 2 ^ b * U + (x - 2 ^ b * U) = x by omega]

lemma sum_blockHitsMap_eq_total (F : ℕ → ℕ) {b n : ℕ} (hbn : b ≤ n) (k : ℕ) :
    (∑ U ∈ Finset.range (2 ^ (n - b)), blockHitsMap F b n U k) =
      ((Finset.range (2 ^ n)).filter (fun x => oddCountMap F x n = k)).card := by
  rw [Finset.card_filter]
  have haux :
      ∀ M : ℕ,
        (∑ U ∈ Finset.range M, blockHitsMap F b n U k) =
          ∑ x ∈ Finset.range (2 ^ b * M),
            if oddCountMap F x n = k then 1 else 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, blockHitsMap_eq_sum_range,
        show 2 ^ b * (M + 1) = 2 ^ b * M + 2 ^ b by ring, Finset.sum_range_add]
  rw [haux (2 ^ (n - b)), ← pow_add, show b + (n - b) = n by omega]

/-- Unconditional high-quotient mean equals the fair binomial law: $\mathbb{E}_U[P_U^\pm(k)] = p_n(k)$. -/
theorem mean_blockLawMap_eq_binomLaw {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F)
    {b n : ℕ} (hbn : b ≤ n) (k : ℕ) :
    ((1 : ℚ) / (2 ^ (n - b) : ℚ)) *
      (∑ U ∈ Finset.range (2 ^ (n - b)), blockLawMap F b n U k) = binomLaw n k := by
  unfold blockLawMap binomLaw
  have hsum_div :
      (∑ U ∈ Finset.range (2 ^ (n - b)), (blockHitsMap F b n U k : ℚ) / (2 ^ b : ℚ)) =
        (∑ U ∈ Finset.range (2 ^ (n - b)), (blockHitsMap F b n U k : ℚ)) / (2 ^ b : ℚ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum_div]
  have hsum :
      (∑ x ∈ Finset.range (2 ^ (n - b)), (blockHitsMap F b n x k : ℚ)) =
        (Nat.choose n k : ℚ) := by
    exact_mod_cast (sum_blockHitsMap_eq_total F hbn k).trans (card_oddCountMap_eq_choose hF n k)
  rw [hsum]
  have hpow : (2 ^ b : ℚ) * (2 ^ (n - b) : ℚ) = (2 ^ n : ℚ) := by
    rw [← pow_add, show b + (n - b) = n by omega]
  rw [one_div_mul_eq_div, div_div, hpow]

theorem mean_blockLawPlus_eq_binomLaw {b n : ℕ} (hbn : b ≤ n) (k : ℕ) :
    ((1 : ℚ) / (2 ^ (n - b) : ℚ)) *
      (∑ U ∈ Finset.range (2 ^ (n - b)), blockLawPlus b n U k) = binomLaw n k :=
  mean_blockLawMap_eq_binomLaw isDyadicThreeShortcut_T₁ hbn k

theorem mean_blockLawMinus_eq_binomLaw {b n : ℕ} (hbn : b ≤ n) (k : ℕ) :
    ((1 : ℚ) / (2 ^ (n - b) : ℚ)) *
      (∑ U ∈ Finset.range (2 ^ (n - b)), blockLawMinus b n U k) = binomLaw n k :=
  mean_blockLawMap_eq_binomLaw isDyadicThreeShortcut_TMinus hbn k

/-- Interior offsets $1 \le r < 2^b$ in block $U$ under $T_-$ biject onto interior offsets
$1 \le r' < 2^b$ in the mirror block $U' = 2^{n-b} - 1 - U$ under $T_+$ with identical odd counts. -/
private lemma interior_hits_mirror_eq {b n U : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (hU : U < 2 ^ (n - b)) (k : ℕ) :
    (∑ r ∈ Finset.Ico 1 (2 ^ b),
      if oddCountMinus (2 ^ b * U + r) n = k then (1 : ℕ) else 0) =
    (∑ r' ∈ Finset.Ico 1 (2 ^ b),
      if oddCountPlus (2 ^ b * (2 ^ (n - b) - 1 - U) + r') n = k then (1 : ℕ) else 0) := by
  let _ := hb
  set U' := 2 ^ (n - b) - 1 - U
  have hUU' : U + U' + 1 = 2 ^ (n - b) := by omega
  have h2n_eq : 2 ^ b * (U + U' + 1) = 2 ^ n := by
    rw [hUU', ← pow_add, show b + (n - b) = n by omega]
  refine Finset.sum_bij (fun r _ => 2 ^ b - r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Ico] at hr ⊢
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_Ico] at hr₁ hr₂
    omega
  · intro r' hr'
    rw [Finset.mem_Ico] at hr'
    refine ⟨2 ^ b - r', ?_, by omega⟩
    rw [Finset.mem_Ico]
    omega
  · intro r hr
    rw [Finset.mem_Ico] at hr
    have hsum_2n : (2 ^ b * U' + (2 ^ b - r)) + (2 ^ b * U + r) = 2 ^ n := by
      have hsub_add : (2 ^ b - r) + r = 2 ^ b := by omega
      have h1 : (2 ^ b * U' + (2 ^ b - r)) + (2 ^ b * U + r) = 2 ^ b * (U + U' + 1) := by
        calc
          (2 ^ b * U' + (2 ^ b - r)) + (2 ^ b * U + r)
              = 2 ^ b * U + 2 ^ b * U' + ((2 ^ b - r) + r) := by ring
          _ = 2 ^ b * U + 2 ^ b * U' + 2 ^ b := by rw [hsub_add]
          _ = 2 ^ b * (U + U' + 1) := by ring
      rw [h1, h2n_eq]
    have hmod0 : ((2 ^ b * U' + (2 ^ b - r)) + (2 ^ b * U + r)) % 2 ^ n = 0 := by
      rw [hsum_2n, Nat.mod_self]
    have hcnt := (parityVec_and_oddCount_of_add_mod_two_pow hmod0).2
    rw [hcnt]

private lemma sum_range_eq_zero_add_Ico {M : ℕ} (hM : 1 ≤ M) (g : ℕ → ℕ) :
    (∑ r ∈ Finset.range M, g r) = g 0 + ∑ r ∈ Finset.Ico 1 M, g r := by
  have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert]
  simp

/-- **Universal Block Mirror Boundary-Shift Bound (`|P_U^-(k) - P_{2^{n-b}-1-U}^+(k)| ≤ 2^{-b}`):**
For every $1 \le b \le n$, $0 \le U < 2^{n-b}$, and every $k \in \mathbb{N}$, the empirical odd-count
laws on block $U$ under $T_-$ and mirror block $2^{n-b} - 1 - U$ under $T_+$ differ by at most one
endpoint hit ($\le 2^{-b}$). -/
theorem blockLaw_mirror_abs_sub_le {b n U : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (hU : U < 2 ^ (n - b)) (k : ℕ) :
    |((blockHitsMinus b n U k : ℤ) -
        (blockHitsPlus b n (2 ^ (n - b) - 1 - U) k : ℤ))| ≤ 1 ∧
      |blockLawMinus b n U k - blockLawPlus b n (2 ^ (n - b) - 1 - U) k| ≤
        1 / (2 ^ b : ℚ) := by
  have h2b_ge1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  set U' := 2 ^ (n - b) - 1 - U
  have hM :
      blockHitsMinus b n U k =
        (if oddCountMinus (2 ^ b * U) n = k then 1 else 0) +
          ∑ r ∈ Finset.Ico 1 (2 ^ b),
            if oddCountMinus (2 ^ b * U + r) n = k then 1 else 0 := by
    unfold blockHitsMinus
    rw [blockHitsMap_eq_sum_range, sum_range_eq_zero_add_Ico h2b_ge1, add_zero]
  have hP :
      blockHitsPlus b n U' k =
        (if oddCountPlus (2 ^ b * U') n = k then 1 else 0) +
          ∑ r ∈ Finset.Ico 1 (2 ^ b),
            if oddCountPlus (2 ^ b * U' + r) n = k then 1 else 0 := by
    unfold blockHitsPlus
    rw [blockHitsMap_eq_sum_range, sum_range_eq_zero_add_Ico h2b_ge1, add_zero]
  have hint :
      (∑ r ∈ Finset.Ico 1 (2 ^ b),
        if oddCountMinus (2 ^ b * U + r) n = k then (1 : ℕ) else 0) =
      (∑ r' ∈ Finset.Ico 1 (2 ^ b),
        if oddCountPlus (2 ^ b * U' + r') n = k then (1 : ℕ) else 0) :=
    interior_hits_mirror_eq hb hbn hU k
  have hbndM : (if oddCountMinus (2 ^ b * U) n = k then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have hbndP : (if oddCountPlus (2 ^ b * U') n = k then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have hhits : |((blockHitsMinus b n U k : ℤ) - (blockHitsPlus b n U' k : ℤ))| ≤ 1 := by
    rw [hM, hP, hint, abs_le]
    constructor <;> omega
  refine ⟨hhits, ?_⟩
  unfold blockLawMinus blockLawPlus blockLawMap
  have h2b_pos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
  rw [← sub_div, abs_div, abs_of_pos h2b_pos]
  have hnum : |(blockHitsMinus b n U k : ℚ) - (blockHitsPlus b n U' k : ℚ)| ≤ 1 := by
    exact_mod_cast hhits
  exact div_le_div_of_nonneg_right hnum (le_of_lt h2b_pos)

/-- Every multiple $2^b m$ undergoes at least $b$ initial even halvings under $F$, so
$K_n^F(2^b m) = K_{n - b}^F(m) \le n - b$ whenever $b \le n$. -/
theorem oddCountMap_two_pow_mul_le {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F)
    {b n : ℕ} (hbn : b ≤ n) (m : ℕ) :
    oddCountMap F (2 ^ b * m) n = oddCountMap F m (n - b) ∧
      oddCountMap F (2 ^ b * m) n ≤ n - b := by
  have hhalve : ∀ s m : ℕ, F^[s] (2 ^ s * m) = m ∧ oddCountMap F (2 ^ s * m) s = 0 := by
    intro s
    induction s with
    | zero =>
      intro m
      simp [oddCountMap]
    | succ s ih =>
      intro m
      have h2 : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by rw [pow_succ]; ring
      rw [Function.iterate_succ_apply, oddCountMap_succ_left, h2, hF.map_two_mul]
      have hev : (2 * (2 ^ s * m)) % 2 = 0 := by omega
      rw [hev, zero_add]
      exact ih m
  have hdecomp : n = b + (n - b) := by omega
  have heq : oddCountMap F (2 ^ b * m) n = oddCountMap F m (n - b) := by
    conv_lhs => rw [hdecomp]
    rw [oddCountMap_add, (hhalve b m).1, (hhalve b m).2, zero_add]
  exact ⟨heq, heq ▸ oddCountMap_le_steps F m (n - b)⟩

theorem oddCountPlus_two_pow_mul_le {b n : ℕ} (hbn : b ≤ n) (m : ℕ) :
    oddCountPlus (2 ^ b * m) n ≤ n - b :=
  (oddCountMap_two_pow_mul_le isDyadicThreeShortcut_T₁ hbn m).2

theorem oddCountMinus_two_pow_mul_le {b n : ℕ} (hbn : b ≤ n) (m : ℕ) :
    oddCountMinus (2 ^ b * m) n ≤ n - b :=
  (oddCountMap_two_pow_mul_le isDyadicThreeShortcut_TMinus hbn m).2

/-- **Exact Block Distribution Mirror Equality for $k > n - b$ (`N4820` / `#14110`):**
Whenever $k > n - b$ ($1 \le b \le n$, $0 \le U < 2^{n - b}$), neither block boundary $2^b U$ nor
$2^b (2^{n - b} - 1 - U)$ can reach odd count $k$, so
$$P_U^-(k) = P_{2^{n - b} - 1 - U}^+(k) \quad \text{identically!}$$ -/
theorem blockLaw_mirror_eq_of_gt {b n U k : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (hU : U < 2 ^ (n - b)) (hk : n - b < k) :
    blockHitsMinus b n U k = blockHitsPlus b n (2 ^ (n - b) - 1 - U) k ∧
      blockLawMinus b n U k = blockLawPlus b n (2 ^ (n - b) - 1 - U) k := by
  have h2b_ge1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  set U' := 2 ^ (n - b) - 1 - U
  have hM0 : oddCountMinus (2 ^ b * U) n ≠ k := by
    have hle := oddCountMinus_two_pow_mul_le hbn U
    omega
  have hP0 : oddCountPlus (2 ^ b * U') n ≠ k := by
    have hle := oddCountPlus_two_pow_mul_le hbn U'
    omega
  have hhits : blockHitsMinus b n U k = blockHitsPlus b n U' k := by
    unfold blockHitsMinus blockHitsPlus
    rw [blockHitsMap_eq_sum_range, blockHitsMap_eq_sum_range,
      sum_range_eq_zero_add_Ico h2b_ge1, sum_range_eq_zero_add_Ico h2b_ge1,
      add_zero, add_zero, if_neg hM0, if_neg hP0, zero_add, zero_add]
    exact interior_hits_mirror_eq hb hbn hU k
  refine ⟨hhits, ?_⟩
  unfold blockLawMinus blockLawPlus blockLawMap
  change (blockHitsMinus b n U k : ℚ) / (2 ^ b : ℚ) =
    (blockHitsPlus b n U' k : ℚ) / (2 ^ b : ℚ)
  rw [hhits]

/-- **Exact Mean Relative $L^1$ Error Equality between `3n - 1` and `3n + 1` for $k > n - b$:**
Summing `blockLaw_mirror_eq_of_gt` over the involution $U \leftrightarrow 2^{n-b} - 1 - U$ proves
that `3n - 1` and `3n + 1` have **identical** mean relative $L^1$ block errors at every count
$k > n - b$ (including the central mode $k = \lfloor n / 2 \rfloor$ whenever $b > \lceil n / 2 \rceil$). -/
theorem relL1ErrorMinus_eq_plus_of_gt {b n k : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (hk : n - b < k) :
    relL1ErrorMinus b n k = relL1ErrorPlus b n k := by
  unfold relL1ErrorMinus relL1ErrorPlus relL1ErrorMap
  congr 1
  set M := 2 ^ (n - b)
  refine Finset.sum_bij (fun U _ => M - 1 - U) ?_ ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_range] at hU ⊢
    omega
  · intro U₁ hU₁ U₂ hU₂ heq
    rw [Finset.mem_range] at hU₁ hU₂
    omega
  · intro U' hU'
    rw [Finset.mem_range] at hU'
    refine ⟨M - 1 - U', ?_, by omega⟩
    rw [Finset.mem_range]
    omega
  · intro U hU
    rw [Finset.mem_range] at hU
    have heq := (blockLaw_mirror_eq_of_gt hb hbn hU hk).2
    unfold blockLawMinus blockLawPlus at heq
    rw [heq]


/-! ## §2. Pillar 2: Breakdown Regimes 1–3, Universal Atomicity Bound, & `decide +kernel` Certificates -/

/-- **Extreme-Tail Zero-Count Uniqueness (`K_n^+(x) = 0 ↔ x = 0` on `[0, 2^n)`):**
Among $0 \le x < 2^n$, $x = 0$ is the unique input with zero odd steps through $n$ steps. -/
theorem oddCountPlus_eq_zero_iff {n x : ℕ} (hx : x < 2 ^ n) :
    oddCountPlus x n = 0 ↔ x = 0 := by
  constructor
  · induction n generalizing x with
    | zero =>
      intro _
      simp only [pow_zero] at hx
      omega
    | succ n ih =>
      intro h0
      unfold oddCountPlus at h0
      rw [oddCountMap_succ_left] at h0
      have hx_even : x % 2 = 0 := by omega
      have hrest : oddCountPlus (T₁ x) n = 0 := by
        unfold oddCountPlus
        omega
      have hTx : T₁ x = x / 2 := by simp [T₁, hx_even]
      rw [hTx] at hrest
      have hlt : x / 2 < 2 ^ n := by
        rw [pow_succ] at hx
        omega
      have hdiv0 := ih hlt hrest
      omega
  · rintro rfl
    exact oddCountMap_zero_start isDyadicThreeShortcut_T₁.map_zero n

lemma blockLawPlus_at_zero_count {b n : ℕ} (hbn : b ≤ n) :
    blockHitsPlus b n 0 0 = 1 ∧
      blockLawPlus b n 0 0 = 1 / (2 ^ b : ℚ) ∧
      (∀ U, 1 ≤ U → U < 2 ^ (n - b) →
        blockHitsPlus b n U 0 = 0 ∧ blockLawPlus b n U 0 = 0) := by
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h0_hits : blockHitsPlus b n 0 0 = 1 := by
    unfold blockHitsPlus
    rw [blockHitsMap_eq_sum_range, sum_range_eq_zero_add_Ico h2b_pos]
    simp only [mul_zero, zero_add]
    have hfirst : (if oddCountPlus 0 n = 0 then (1 : ℕ) else 0) = 1 := by
      rw [if_pos (oddCountMap_zero_start isDyadicThreeShortcut_T₁.map_zero n)]
    have hrest :
        (∑ r ∈ Finset.Ico 1 (2 ^ b), if oddCountPlus r n = 0 then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      have hr_lt : r < 2 ^ n := lt_of_lt_of_le hr.2 (Nat.pow_le_pow_right (by decide) hbn)
      have hne : oddCountPlus r n ≠ 0 := by
        intro hz
        have := (oddCountPlus_eq_zero_iff hr_lt).mp hz
        omega
      simp [hne]
    rw [hfirst, hrest, add_zero]
  have h0_law : blockLawPlus b n 0 0 = 1 / (2 ^ b : ℚ) := by
    unfold blockLawPlus blockLawMap
    change (blockHitsPlus b n 0 0 : ℚ) / (2 ^ b : ℚ) = 1 / (2 ^ b : ℚ)
    rw [h0_hits]
    simp
  refine ⟨h0_hits, h0_law, fun U hU1 hU_lt => ?_⟩
  have hU_hits : blockHitsPlus b n U 0 = 0 := by
    unfold blockHitsPlus
    rw [blockHitsMap_eq_sum_range]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hx_lt : 2 ^ b * U + r < 2 ^ n := by
      have h1 : 2 ^ b * U + r < 2 ^ b * (U + 1) := by ring_nf; omega
      have h2 : 2 ^ b * (U + 1) ≤ 2 ^ b * 2 ^ (n - b) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : 2 ^ b * 2 ^ (n - b) = 2 ^ n := by
        rw [← pow_add, show b + (n - b) = n by omega]
      omega
    have hx_pos : 2 ^ b * U + r ≠ 0 := by
      have : 1 ≤ 2 ^ b * U := Nat.mul_le_mul h2b_pos hU1
      omega
    have hne : oddCountPlus (2 ^ b * U + r) n ≠ 0 := by
      intro hz
      exact hx_pos ((oddCountPlus_eq_zero_iff hx_lt).mp hz)
    simp [hne]
  refine ⟨hU_hits, ?_⟩
  unfold blockLawPlus blockLawMap
  change (blockHitsPlus b n U 0 : ℚ) / (2 ^ b : ℚ) = 0
  rw [hU_hits]
  simp

/-- **Breakdown 1 — Exact Closed-Form Extreme-Tail Relative $L^1$ Error (`2 * (1 - 2^{-(n-b)})`):**
For every $1 \le b \le n$ (and in fact all $0 \le b \le n$), at $k = 0$ where $p_n(0) = 2^{-n}$:
$$\frac{1}{2^{n-b}} \sum_{U=0}^{2^{n-b}-1} \frac{\lvert P_U^+(0) - 2^{-n} \rvert}{2^{-n}}
  = 2 \bigl(1 - 2^{-(n-b)}\bigr).$$ -/
theorem relL1ErrorPlus_zero_closed_form {b n : ℕ} (hbn : b ≤ n) :
    binomLaw n 0 = 1 / (2 ^ n : ℚ) ∧
      relL1ErrorPlus b n 0 = 2 * (1 - 1 / (2 ^ (n - b) : ℚ)) := by
  have hbinom : binomLaw n 0 = 1 / (2 ^ n : ℚ) := by
    unfold binomLaw
    simp
  refine ⟨hbinom, ?_⟩
  obtain ⟨_, h0_law, hpos_law⟩ := blockLawPlus_at_zero_count hbn
  unfold relL1ErrorPlus relL1ErrorMap
  have hbp : binomLaw n 0 = 1 / (2 ^ n : ℚ) := hbinom
  rw [hbp]
  set M : ℕ := 2 ^ (n - b)
  have hM_ge1 : 1 ≤ M := Nat.one_le_two_pow
  have hM_pos : (0 : ℚ) < (M : ℚ) := by positivity
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have h2b_pos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
  have hM_eq_pow : (M : ℚ) = (2 ^ (n - b) : ℚ) := by
    dsimp only [M]
    push_cast
    rfl
  have hpow : (2 ^ n : ℚ) = (M : ℚ) * (2 ^ b : ℚ) := by
    rw [hM_eq_pow, ← pow_add, show n - b + b = n by omega]
  have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext U
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hterm0 :
      |blockLawPlus b n 0 0 - 1 / (2 ^ n : ℚ)| / (1 / (2 ^ n : ℚ)) = (M : ℚ) - 1 := by
    rw [h0_law]
    have hge : (1 : ℚ) / (2 ^ n : ℚ) ≤ 1 / (2 ^ b : ℚ) := by
      have hpow_le : (2 ^ b : ℚ) ≤ (2 ^ n : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hbn
      exact one_div_le_one_div_of_le h2b_pos hpow_le
    rw [abs_of_nonneg (by linarith)]
    field_simp [ne_of_gt h2n_pos, ne_of_gt h2b_pos]
    rw [hpow]
    ring
  have hrest :
      (∑ U ∈ Finset.Ico 1 M,
        |blockLawPlus b n U 0 - 1 / (2 ^ n : ℚ)| / (1 / (2 ^ n : ℚ))) = (M : ℚ) - 1 := by
    have hcongr :
        (∑ U ∈ Finset.Ico 1 M,
          |blockLawPlus b n U 0 - 1 / (2 ^ n : ℚ)| / (1 / (2 ^ n : ℚ))) =
        ∑ _U ∈ Finset.Ico 1 M, (1 : ℚ) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.mem_Ico] at hU
      rw [(hpos_law U hU.1 hU.2).2, zero_sub, abs_neg,
        abs_of_pos (one_div_pos.mpr h2n_pos), div_self (ne_of_gt (one_div_pos.mpr h2n_pos))]
    rw [hcongr, Finset.sum_const, Nat.card_Ico]
    have hcard : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
      rw [Nat.cast_sub hM_ge1, Nat.cast_one]
    simp [hcard]
  rw [hterm0, hrest, ← hM_eq_pow]
  field_simp [ne_of_gt hM_pos]
  ring

/-- **Universal Discrete-Atomicity Lower Bound in `ℝ` (`N4820` / `#14110` Breakdown 1):**
For ANY nonempty finite index set $S$, ANY empirical block laws $P_u = c(u) / 2^b \in 2^{-b} \mathbb{N}$
averaging to $\frac{1}{|S|} \sum_{u \in S} P_u = p$, and ANY $0 < p \le 2^{-b}$ (in particular
$p \in (0, 2^{-b})$):
1. Exact empty-block identity:
   $\frac{1}{|S|} \sum_{u \in S} \frac{\lvert P_u - p \rvert}{p}
     = \frac{2 \cdot \lvert \{u \in S : c(u) = 0\} \rvert}{|S|}$;
2. Universal lower bound:
   $\frac{1}{|S|} \sum_{u \in S} \frac{\lvert P_u - p \rvert}{p} \ge 2 (1 - 2^b p)$. -/
theorem universal_atomicity_relL1_lower_bound_real {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (b : ℕ) (c : α → ℕ) {p : ℝ}
    (hp_pos : 0 < p) (hp_small : p ≤ 1 / (2 ^ b : ℝ))
    (hmean : (1 / (S.card : ℝ)) * (∑ u ∈ S, (c u : ℝ) / (2 ^ b : ℝ)) = p) :
    let S₀ := S.filter (fun u => c u = 0)
    (1 / (S.card : ℝ)) * (∑ u ∈ S, |(c u : ℝ) / (2 ^ b : ℝ) - p| / p) =
        2 * (S₀.card : ℝ) / (S.card : ℝ) ∧
      2 * (1 - (2 ^ b : ℝ) * p) ≤
        (1 / (S.card : ℝ)) * (∑ u ∈ S, |(c u : ℝ) / (2 ^ b : ℝ) - p| / p) := by
  intro S₀
  set S₁ := S.filter (fun u => c u ≠ 0)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hS
  have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hsum_P : (∑ u ∈ S, (c u : ℝ) / (2 ^ b : ℝ)) = (S.card : ℝ) * p := by
    have hmul : (S.card : ℝ) * ((1 / (S.card : ℝ)) * (∑ u ∈ S, (c u : ℝ) / (2 ^ b : ℝ))) =
        (S.card : ℝ) * p := congrArg ((S.card : ℝ) * ·) hmean
    field_simp [ne_of_gt hScard_pos] at hmul
    linarith
  have hsplit_abs :
      (∑ u ∈ S, |(c u : ℝ) / (2 ^ b : ℝ) - p|) =
        (∑ u ∈ S₀, |(c u : ℝ) / (2 ^ b : ℝ) - p|) +
          (∑ u ∈ S₁, |(c u : ℝ) / (2 ^ b : ℝ) - p|) := by
    dsimp only [S₀, S₁]
    exact (Finset.sum_filter_add_sum_filter_not S (fun u => c u = 0) _).symm
  have hsplit_P :
      (∑ u ∈ S, (c u : ℝ) / (2 ^ b : ℝ)) =
        (∑ u ∈ S₀, (c u : ℝ) / (2 ^ b : ℝ)) +
          (∑ u ∈ S₁, (c u : ℝ) / (2 ^ b : ℝ)) := by
    dsimp only [S₀, S₁]
    exact (Finset.sum_filter_add_sum_filter_not S (fun u => c u = 0) _).symm
  have hcard_split : S.card = S₀.card + S₁.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun u => c u = 0) (fun _ => (1 : ℕ))
    simpa [S₀, S₁] using h.symm
  have hS0_P : (∑ u ∈ S₀, (c u : ℝ) / (2 ^ b : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have hc0 : c u = 0 := (Finset.mem_filter.mp hu).2
    simp [hc0]
  have hS0_abs : (∑ u ∈ S₀, |(c u : ℝ) / (2 ^ b : ℝ) - p|) = (S₀.card : ℝ) * p := by
    have hcongr : (∑ u ∈ S₀, |(c u : ℝ) / (2 ^ b : ℝ) - p|) = ∑ _u ∈ S₀, p := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hc0 : c u = 0 := (Finset.mem_filter.mp hu).2
      simp [hc0, abs_of_pos hp_pos]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hS1_abs :
      (∑ u ∈ S₁, |(c u : ℝ) / (2 ^ b : ℝ) - p|) =
        (∑ u ∈ S₁, (c u : ℝ) / (2 ^ b : ℝ)) - (S₁.card : ℝ) * p := by
    have hcongr :
        (∑ u ∈ S₁, |(c u : ℝ) / (2 ^ b : ℝ) - p|) =
          ∑ u ∈ S₁, ((c u : ℝ) / (2 ^ b : ℝ) - p) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hc_ne : c u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hc1 : (1 : ℝ) ≤ (c u : ℝ) := by exact_mod_cast (by omega : 1 ≤ c u)
      have hge : 1 / (2 ^ b : ℝ) ≤ (c u : ℝ) / (2 ^ b : ℝ) :=
        div_le_div_of_nonneg_right hc1 (le_of_lt h2b_pos)
      exact abs_of_nonneg (by linarith)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have htotal_abs :
      (∑ u ∈ S, |(c u : ℝ) / (2 ^ b : ℝ) - p|) = 2 * (S₀.card : ℝ) * p := by
    have hcard_r : (S.card : ℝ) = (S₀.card : ℝ) + (S₁.card : ℝ) := by
      exact_mod_cast hcard_split
    nlinarith
  have hexact :
      (1 / (S.card : ℝ)) * (∑ u ∈ S, |(c u : ℝ) / (2 ^ b : ℝ) - p| / p) =
        2 * (S₀.card : ℝ) / (S.card : ℝ) := by
    have hsd :
        (∑ u ∈ S, |(c u : ℝ) / (2 ^ b : ℝ) - p| / p) =
          (∑ u ∈ S, |(c u : ℝ) / (2 ^ b : ℝ) - p|) / p := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hsd, htotal_abs, mul_div_cancel_right₀ _ (ne_of_gt hp_pos), one_div_mul_eq_div]
  refine ⟨hexact, ?_⟩
  -- Since `c u ≥ 1` on `S₁`, `S₁.card ≤ ∑_{u ∈ S₁} c u = 2^b * S.card * p`.
  have hS1_card_le : (S₁.card : ℝ) ≤ (2 ^ b : ℝ) * (S.card : ℝ) * p := by
    have h1 : (S₁.card : ℝ) / (2 ^ b : ℝ) ≤ ∑ u ∈ S₁, (c u : ℝ) / (2 ^ b : ℝ) := by
      have hones : (S₁.card : ℝ) / (2 ^ b : ℝ) = ∑ _u ∈ S₁, 1 / (2 ^ b : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hones]
      refine Finset.sum_le_sum fun u hu => ?_
      have hc_ne : c u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hc1 : (1 : ℝ) ≤ (c u : ℝ) := by exact_mod_cast (by omega : 1 ≤ c u)
      exact div_le_div_of_nonneg_right hc1 (le_of_lt h2b_pos)
    have hsum1 : (∑ u ∈ S₁, (c u : ℝ) / (2 ^ b : ℝ)) = (S.card : ℝ) * p := by linarith
    rw [hsum1, div_le_iff₀ h2b_pos] at h1
    linarith
  have hcard_r : (S.card : ℝ) = (S₀.card : ℝ) + (S₁.card : ℝ) := by
    exact_mod_cast hcard_split
  have hS0_ge : (S.card : ℝ) * (1 - (2 ^ b : ℝ) * p) ≤ (S₀.card : ℝ) := by
    nlinarith
  rw [hexact]
  rw [le_div_iff₀ hScard_pos]
  linarith

/-- Rational instantiation of the universal discrete-atomicity lower bound on `relL1ErrorMap`:
whenever $0 < p_n(k) \le 2^{-b}$ ($b \le n$),
$$\mathbb{E}_U \frac{\lvert P_U^F(k) - p_n(k) \rvert}{p_n(k)} \ge 2 \bigl(1 - 2^b p_n(k)\bigr).$$ -/
theorem relL1ErrorMap_ge_atomicity_bound {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F)
    {b n k : ℕ} (hbn : b ≤ n) (hpos : 0 < binomLaw n k) (hsmall : binomLaw n k ≤ 1 / (2 ^ b : ℚ)) :
    2 * (1 - (2 ^ b : ℚ) * binomLaw n k) ≤ relL1ErrorMap F b n k := by
  have hS : (Finset.range (2 ^ (n - b))).Nonempty :=
    ⟨0, Finset.mem_range.mpr Nat.one_le_two_pow⟩
  have hp_pos_r : (0 : ℝ) < (binomLaw n k : ℝ) := by exact_mod_cast hpos
  have hp_small_r : (binomLaw n k : ℝ) ≤ 1 / (2 ^ b : ℝ) := by
    have : (binomLaw n k : ℝ) ≤ ((1 / (2 ^ b : ℚ) : ℚ) : ℝ) := by exact_mod_cast hsmall
    simpa using this
  have hmean_q := mean_blockLawMap_eq_binomLaw hF hbn k
  have hmean_r :
      (1 / ((Finset.range (2 ^ (n - b))).card : ℝ)) *
        (∑ U ∈ Finset.range (2 ^ (n - b)), (blockHitsMap F b n U k : ℝ) / (2 ^ b : ℝ)) =
        (binomLaw n k : ℝ) := by
    have hc : ((1 / (2 ^ (n - b) : ℚ)) *
        (∑ U ∈ Finset.range (2 ^ (n - b)), blockLawMap F b n U k) : ℝ) = (binomLaw n k : ℝ) := by
      exact_mod_cast hmean_q
    unfold blockLawMap at hc
    push_cast [Finset.card_range] at hc ⊢
    exact hc
  have hreal :=
    (universal_atomicity_relL1_lower_bound_real (Finset.range (2 ^ (n - b))) hS b
      (fun U => blockHitsMap F b n U k) hp_pos_r hp_small_r hmean_r).2
  have hcast :
      ((2 * (1 - (2 ^ b : ℚ) * binomLaw n k) : ℚ) : ℝ) ≤ ((relL1ErrorMap F b n k : ℚ) : ℝ) := by
    unfold relL1ErrorMap blockLawMap
    push_cast [Finset.card_range] at hreal ⊢
    exact hreal
  exact_mod_cast hcast

/-! ### Verified Pruned Dyadic-Lifting Binary-Tree Engine (`BTree`) for `decide +kernel` -/

/-- Binary trie over high quotients $U \in [0, 2^d)$ supporting $O(1)$ pruned zero-subtrees. -/
inductive BTree where
  | zero : BTree
  | leaf (val : ℕ) : BTree
  | node (evenChild oddChild : BTree) : BTree

/-- Well-formed `BTree` of depth $d$. -/
def BTree.WF : ℕ → BTree → Prop
  | _, .zero => True
  | 0, .leaf _ => True
  | d + 1, .node l r => WF d l ∧ WF d r
  | _, _ => False

/-- Lookup high quotient $U$ at depth $d$ (least-significant bit first). -/
def BTree.lookup : ℕ → ℕ → BTree → ℕ
  | _, _, .zero => 0
  | 0, _, .leaf v => v
  | d + 1, U, .node l r => if U % 2 = 0 then lookup d (U / 2) l else lookup d (U / 2) r
  | _, _, _ => 0

/-- Pointwise sum of two `BTree`s. -/
def BTree.add : BTree → BTree → BTree
  | .zero, t => t
  | t, .zero => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l1 r1, .node l2 r2 => .node (add l1 l2) (add r1 r2)
  | t1, _ => t1

/-- Fold $\sum_{U < 2^d} f(\text{lookup } d\ U\ t)$ in $O(1)$ on pruned `.zero` subtrees. -/
def BTree.foldSum (f : ℕ → ℕ) : ℕ → BTree → ℕ
  | d, .zero => 2 ^ d * f 0
  | 0, .leaf v => f v
  | d + 1, .node l r => foldSum f d l + foldSum f d r
  | _, _ => 0

private lemma sum_range_two_mul (M : ℕ) (g : ℕ → ℕ) :
    (∑ U ∈ Finset.range (2 * M), g U) =
      ∑ U' ∈ Finset.range M, (g (2 * U') + g (2 * U' + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

private lemma BTree.wf_and_lookup_add :
    ∀ {d : ℕ} {t1 t2 : BTree}, BTree.WF d t1 → BTree.WF d t2 →
      BTree.WF d (BTree.add t1 t2) ∧
        ∀ U, BTree.lookup d U (BTree.add t1 t2) =
          BTree.lookup d U t1 + BTree.lookup d U t2 := by
  intro d
  induction d with
  | zero =>
    intro t1 t2 h1 h2
    cases t1 with
    | zero =>
      cases t2 <;> simp [BTree.WF, BTree.add, BTree.lookup] at h2 ⊢
    | leaf a =>
      cases t2 with
      | zero => simp [BTree.WF, BTree.add, BTree.lookup]
      | leaf b => simp [BTree.WF, BTree.add, BTree.lookup]
      | node _ _ => simp [BTree.WF] at h2
    | node _ _ => simp [BTree.WF] at h1
  | succ d ih =>
    intro t1 t2 h1 h2
    cases t1 with
    | zero =>
      cases t2 with
      | zero => simp [BTree.WF, BTree.add, BTree.lookup]
      | leaf _ => simp [BTree.WF] at h2
      | node l2 r2 =>
        simp only [BTree.WF] at h2
        refine ⟨h2, fun U => by simp [BTree.add, BTree.lookup]⟩
    | leaf _ => simp [BTree.WF] at h1
    | node l1 r1 =>
      simp only [BTree.WF] at h1
      cases t2 with
      | zero =>
        refine ⟨h1, fun U => by simp [BTree.add, BTree.lookup]⟩
      | leaf _ => simp [BTree.WF] at h2
      | node l2 r2 =>
        simp only [BTree.WF] at h2
        obtain ⟨hwfl, hl⟩ := ih h1.1 h2.1
        obtain ⟨hwfr, hr⟩ := ih h1.2 h2.2
        refine ⟨⟨hwfl, hwfr⟩, fun U => ?_⟩
        simp only [BTree.add, BTree.lookup]
        split_ifs
        · exact hl (U / 2)
        · exact hr (U / 2)

private lemma BTree.foldSum_eq_sum (f : ℕ → ℕ) :
    ∀ {d : ℕ} {t : BTree}, BTree.WF d t →
      BTree.foldSum f d t = ∑ U ∈ Finset.range (2 ^ d), f (BTree.lookup d U t) := by
  intro d
  induction d with
  | zero =>
    intro t ht
    cases t with
    | zero => simp [BTree.foldSum, BTree.lookup]
    | leaf v => simp [BTree.foldSum, BTree.lookup]
    | node _ _ => simp [BTree.WF] at ht
  | succ d ih =>
    intro t ht
    cases t with
    | zero =>
      simp [BTree.foldSum, BTree.lookup]
    | leaf _ => simp [BTree.WF] at ht
    | node l r =>
      simp only [BTree.WF] at ht
      simp only [BTree.foldSum, ih ht.1, ih ht.2]
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      rw [h2, sum_range_two_mul (2 ^ d), Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun U' _ => ?_
        have hev : (2 * U') % 2 = 0 := by omega
        have hdiv : (2 * U') / 2 = U' := by omega
        simp [BTree.lookup, hev, hdiv]
      · refine Finset.sum_congr rfl fun U' _ => ?_
        have hod : (2 * U' + 1) % 2 = 1 := by omega
        have hdiv : (2 * U' + 1) / 2 = U' := by omega
        simp [BTree.lookup, hod, hdiv]

/-- Bottom $d$ levels ($U \in [0, 2^d)$) of the pruned dyadic-lift tree for a fixed low residue. -/
def buildBottom (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → BTree
  | 0, _, c, _ => if c == k then .leaf 1 else .zero
  | d + 1, z, c, p3 =>
    if c > k || c + (d + 1) < k then .zero
    else
      let z0 := F z
      let c0 := c + z % 2
      let p30 := if z % 2 = 0 then p3 else 3 * p3
      let z1 := z + p3
      let z1' := F z1
      let c1 := c + z1 % 2
      let p31 := if z1 % 2 = 0 then p3 else 3 * p3
      .node (buildBottom F k d z0 c0 p30) (buildBottom F k d z1' c1 p31)

/-- Top $b$ levels ($r \in [0, 2^b)$) aggregating all low residues into a single depth-$d$ `BTree`. -/
def buildTop (F : ℕ → ℕ) (k d : ℕ) : ℕ → ℕ → ℕ → ℕ → BTree
  | 0, z, c, p3 =>
    if c > k || c + d < k then .zero
    else buildBottom F k d z c p3
  | s + 1, z, c, p3 =>
    if c > k || c + (s + 1 + d) < k then .zero
    else
      let z0 := F z
      let c0 := c + z % 2
      let p30 := if z % 2 = 0 then p3 else 3 * p3
      let z1 := z + p3
      let z1' := F z1
      let c1 := c + z1 % 2
      let p31 := if z1 % 2 = 0 then p3 else 3 * p3
      BTree.add (buildTop F k d s z0 c0 p30) (buildTop F k d s z1' c1 p31)

/-- Full block-hit `BTree` for block width $2^b$, $2^d$ blocks ($n = b + d$), and target count $k$. -/
def blockTree (F : ℕ → ℕ) (b d k : ℕ) : BTree :=
  buildTop F k d b 0 0 1

private lemma oddCountMap_prune_bounds {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F)
    (r a m q : ℕ) :
    oddCountMap F r a ≤ oddCountMap F (r + q * 2 ^ a) (a + m) ∧
      oddCountMap F (r + q * 2 ^ a) (a + m) ≤ oddCountMap F r a + m := by
  rw [oddCountMap_add, oddCountMap_add_two_pow_mul hF r q a]
  have hle := oddCountMap_le_steps F (F^[a] (r + q * 2 ^ a)) m
  omega

private lemma dyadic_step_state_left (F : ℕ → ℕ) (r a z c p3 : ℕ)
    (hz : z = F^[a] r) (hc : c = oddCountMap F r a) (hp3 : p3 = 3 ^ c) :
    F z = F^[a + 1] r ∧
      c + z % 2 = oddCountMap F r (a + 1) ∧
      (if z % 2 = 0 then p3 else 3 * p3) = 3 ^ (c + z % 2) := by
  refine ⟨by rw [hz, Function.iterate_succ_apply'], ?_, ?_⟩
  · rw [hc, hz, oddCountMap_succ_right]
  · rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
    · simp [h0, hp3]
    · simp [h1, hp3, pow_succ, mul_comm]

private lemma dyadic_step_state_right {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F)
    (r a z c p3 : ℕ)
    (hz : z = F^[a] r) (hc : c = oddCountMap F r a) (hp3 : p3 = 3 ^ c) :
    F (z + p3) = F^[a + 1] (r + 2 ^ a) ∧
      c + (z + p3) % 2 = oddCountMap F (r + 2 ^ a) (a + 1) ∧
      (if (z + p3) % 2 = 0 then p3 else 3 * p3) = 3 ^ (c + (z + p3) % 2) := by
  have hz1 : z + p3 = F^[a] (r + 2 ^ a) := by
    have hlift := hF.iterate_lift r 1 a
    simp only [one_mul] at hlift
    rw [hlift, hz, hp3, hc]
  have hc1 : c = oddCountMap F (r + 2 ^ a) a := by
    have h := oddCountMap_add_two_pow_mul hF r 1 a
    simp only [one_mul] at h
    rw [h, hc]
  exact dyadic_step_state_left F (r + 2 ^ a) a (z + p3) c p3 hz1 hc1 hp3

private lemma buildBottom_spec {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F) (k : ℕ) :
    ∀ (d a r z c p3 : ℕ),
      z = F^[a] r → c = oddCountMap F r a → p3 = 3 ^ c →
      BTree.WF d (buildBottom F k d z c p3) ∧
        ∀ U < 2 ^ d,
          BTree.lookup d U (buildBottom F k d z c p3) =
            if oddCountMap F (r + 2 ^ a * U) (a + d) = k then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro a r z c p3 _ hc _
    simp only [buildBottom, pow_zero]
    constructor
    · split_ifs <;> simp [BTree.WF]
    · intro U hU
      have hU0 : U = 0 := by omega
      subst hU0
      simp only [mul_zero, add_zero, ← hc]
      by_cases hck : c = k
      · simp [hck, BTree.lookup]
      · simp [hck, BTree.lookup]
  | succ d ih =>
    intro a r z c p3 hz hc hp3
    simp only [buildBottom]
    by_cases hprune : (c > k || c + (d + 1) < k) = true
    · refine ⟨by simp [hprune, BTree.WF], fun U _ => ?_⟩
      simp only [hprune, ↓reduceIte, BTree.lookup]
      have hbnds := oddCountMap_prune_bounds hF r a (d + 1) U
      rw [mul_comm (2 ^ a) U]
      rw [← hc] at hbnds
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hprune
      have hne : oddCountMap F (r + U * 2 ^ a) (a + (d + 1)) ≠ k := by omega
      rw [if_neg hne]
    · simp only [hprune, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hz0, hc0, hp30⟩ := dyadic_step_state_left F r a z c p3 hz hc hp3
      obtain ⟨hz1, hc1, hp31⟩ := dyadic_step_state_right hF r a z c p3 hz hc hp3
      obtain ⟨hwf0, hlk0⟩ := ih (a + 1) r _ _ _ hz0 hc0 hp30
      obtain ⟨hwf1, hlk1⟩ := ih (a + 1) (r + 2 ^ a) _ _ _ hz1 hc1 hp31
      refine ⟨⟨hwf0, hwf1⟩, fun U hU => ?_⟩
      have hU2 : U / 2 < 2 ^ d := by
        rw [pow_succ] at hU
        omega
      simp only [BTree.lookup]
      rcases Nat.mod_two_eq_zero_or_one U with hU0 | hU1
      · rw [if_pos hU0, hlk0 (U / 2) hU2]
        have hrew : r + 2 ^ (a + 1) * (U / 2) = r + 2 ^ a * U := by
          rw [pow_succ]
          have : 2 * (U / 2) = U := by omega
          calc
            r + 2 ^ a * 2 * (U / 2) = r + 2 ^ a * (2 * (U / 2)) := by ring
            _ = r + 2 ^ a * U := by rw [this]
        rw [hrew, show a + 1 + d = a + (d + 1) by omega]
      · rw [if_neg (by omega), hlk1 (U / 2) hU2]
        have hrew : r + 2 ^ a + 2 ^ (a + 1) * (U / 2) = r + 2 ^ a * U := by
          rw [pow_succ]
          have : 1 + 2 * (U / 2) = U := by omega
          calc
            r + 2 ^ a + 2 ^ a * 2 * (U / 2) = r + 2 ^ a * (1 + 2 * (U / 2)) := by ring
            _ = r + 2 ^ a * U := by rw [this]
        rw [hrew, show a + 1 + d = a + (d + 1) by omega]

private lemma buildTop_spec {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F) (k d : ℕ) :
    ∀ (s a r z c p3 : ℕ),
      z = F^[a] r → c = oddCountMap F r a → p3 = 3 ^ c →
      BTree.WF d (buildTop F k d s z c p3) ∧
        ∀ U < 2 ^ d,
          BTree.lookup d U (buildTop F k d s z c p3) =
            ∑ j ∈ Finset.range (2 ^ s),
              if oddCountMap F (r + 2 ^ a * j + 2 ^ (a + s) * U) (a + s + d) = k then 1 else 0 := by
  intro s
  induction s with
  | zero =>
    intro a r z c p3 hz hc hp3
    simp only [buildTop, pow_zero, Finset.range_one, Finset.sum_singleton, mul_zero, add_zero]
    by_cases hprune : (c > k || c + d < k) = true
    · refine ⟨by simp [hprune, BTree.WF], fun U _ => ?_⟩
      simp only [hprune, ↓reduceIte, BTree.lookup]
      have hbnds := oddCountMap_prune_bounds hF r a d U
      rw [mul_comm (2 ^ a) U]
      rw [← hc] at hbnds
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hprune
      have hne : oddCountMap F (r + U * 2 ^ a) (a + d) ≠ k := by omega
      rw [if_neg hne]
    · simp only [hprune, Bool.false_eq_true, ↓reduceIte]
      exact buildBottom_spec hF k d a r z c p3 hz hc hp3
  | succ s ih =>
    intro a r z c p3 hz hc hp3
    simp only [buildTop]
    by_cases hprune : (c > k || c + (s + 1 + d) < k) = true
    · refine ⟨by simp [hprune, BTree.WF], fun U _ => ?_⟩
      simp only [hprune, ↓reduceIte, BTree.lookup]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfactor :
          r + 2 ^ a * j + 2 ^ (a + (s + 1)) * U =
            r + (j + 2 ^ (s + 1) * U) * 2 ^ a := by
        rw [pow_add]
        ring
      rw [hfactor, show a + (s + 1) + d = a + (s + 1 + d) by omega]
      have hbnds := oddCountMap_prune_bounds hF r a (s + 1 + d) (j + 2 ^ (s + 1) * U)
      rw [← hc] at hbnds
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hprune
      have hne :
          oddCountMap F (r + (j + 2 ^ (s + 1) * U) * 2 ^ a) (a + (s + 1 + d)) ≠ k := by omega
      rw [if_neg hne]
    · simp only [hprune, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hz0, hc0, hp30⟩ := dyadic_step_state_left F r a z c p3 hz hc hp3
      obtain ⟨hz1, hc1, hp31⟩ := dyadic_step_state_right hF r a z c p3 hz hc hp3
      obtain ⟨hwf0, hlk0⟩ := ih (a + 1) r _ _ _ hz0 hc0 hp30
      obtain ⟨hwf1, hlk1⟩ := ih (a + 1) (r + 2 ^ a) _ _ _ hz1 hc1 hp31
      obtain ⟨hwf_add, hlk_add⟩ := BTree.wf_and_lookup_add hwf0 hwf1
      refine ⟨hwf_add, fun U hU => ?_⟩
      rw [hlk_add U, hlk0 U hU, hlk1 U hU]
      have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      rw [h2s, sum_range_two_mul (2 ^ s), Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j' _ => ?_
        have hrew :
            r + 2 ^ (a + 1) * j' + 2 ^ (a + 1 + s) * U =
              r + 2 ^ a * (2 * j') + 2 ^ (a + (s + 1)) * U := by
          rw [pow_succ, show a + 1 + s = a + (s + 1) by omega]
          ring
        rw [hrew, show a + 1 + s + d = a + (s + 1) + d by omega]
      · refine Finset.sum_congr rfl fun j' _ => ?_
        have hrew :
            r + 2 ^ a + 2 ^ (a + 1) * j' + 2 ^ (a + 1 + s) * U =
              r + 2 ^ a * (2 * j' + 1) + 2 ^ (a + (s + 1)) * U := by
          rw [pow_succ, show a + 1 + s = a + (s + 1) by omega]
          ring
        rw [hrew, show a + 1 + s + d = a + (s + 1) + d by omega]

private lemma blockTree_spec {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F) (b d k : ℕ) :
    BTree.WF d (blockTree F b d k) ∧
      ∀ U < 2 ^ d, BTree.lookup d U (blockTree F b d k) = blockHitsMap F b (b + d) U k := by
  obtain ⟨hwf, hlk⟩ := buildTop_spec hF k d b 0 0 0 0 1 rfl (by simp [oddCountMap]) rfl
  refine ⟨hwf, fun U hU => ?_⟩
  unfold blockTree
  rw [hlk U hU, blockHitsMap_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [add_comm]

/-- Unsigned integer distance $|x - y|$. -/
def absDiff (x y : ℕ) : ℕ :=
  if x ≥ y then x - y else y - x

private lemma cast_absDiff_rat (x y : ℕ) :
    (absDiff x y : ℚ) = |(x : ℚ) - (y : ℚ)| := by
  unfold absDiff
  by_cases hxy : x ≥ y
  · rw [if_pos hxy, Nat.cast_sub hxy]
    have hr : (y : ℚ) ≤ (x : ℚ) := by exact_mod_cast hxy
    rw [abs_of_nonneg (by linarith)]
  · rw [if_neg hxy]
    have hle : x ≤ y := by omega
    rw [Nat.cast_sub hle]
    have hr : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hle
    rw [abs_of_nonpos (by linarith)]
    ring

/-- Single-pass kernel evaluator returning `(emptyBlockCount, scaledL1Numerator)` from one
`blockTree F b d k` evaluation. -/
def evalBlockStats (F : ℕ → ℕ) (b d k binom : ℕ) : ℕ × ℕ :=
  let t := blockTree F b d k
  (BTree.foldSum (fun cnt => if cnt == 0 then 1 else 0) d t,
   BTree.foldSum (fun cnt => absDiff (2 ^ d * cnt) binom) d t)

/-- Bridge theorem translating `evalBlockStats F b d k (Nat.choose (b + d) k) = (zeros, l1Raw)`
into exact statements on empty blocks of `blockLawMap` and exact rational `relL1ErrorMap`. -/
theorem evalBlockStats_spec {F : ℕ → ℕ} (hF : IsDyadicThreeShortcut F)
    {b d k binom zeros l1Raw : ℕ}
    (hbinom_eq : Nat.choose (b + d) k = binom) (hbinom_pos : 0 < binom)
    (heval : evalBlockStats F b d k binom = (zeros, l1Raw)) :
    ((Finset.range (2 ^ d)).filter (fun U => blockLawMap F b (b + d) U k = 0)).card = zeros ∧
      relL1ErrorMap F b (b + d) k = (l1Raw : ℚ) / ((2 ^ d * binom : ℕ) : ℚ) := by
  unfold evalBlockStats at heval
  simp only [Prod.mk.injEq] at heval
  obtain ⟨hzeros_eq, hl1_eq⟩ := heval
  obtain ⟨hwf, hlk⟩ := blockTree_spec hF b d k
  rw [BTree.foldSum_eq_sum _ hwf] at hzeros_eq hl1_eq
  constructor
  · rw [← hzeros_eq, Finset.card_filter]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hU_lt : U < 2 ^ d := Finset.mem_range.mp hU
    rw [hlk U hU_lt]
    unfold blockLawMap
    have h2b_ne : (2 ^ b : ℚ) ≠ 0 := by positivity
    by_cases hc0 : blockHitsMap F b (b + d) U k = 0
    · simp [hc0]
    · have hc_q : (blockHitsMap F b (b + d) U k : ℚ) ≠ 0 := by exact_mod_cast hc0
      simp [hc0, div_eq_zero_iff, hc_q, h2b_ne]
  · unfold relL1ErrorMap
    rw [show b + d - b = d by omega]
    have h2b_pos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
    have h2d_pos : (0 : ℚ) < (2 ^ d : ℚ) := by positivity
    have h2bd : (2 ^ (b + d) : ℚ) = (2 ^ b : ℚ) * (2 ^ d : ℚ) := by rw [pow_add]
    have hC_pos : (0 : ℚ) < (binom : ℚ) := by exact_mod_cast hbinom_pos
    have hsum_q :
        (∑ U ∈ Finset.range (2 ^ d),
          |blockLawMap F b (b + d) U k - binomLaw (b + d) k| / binomLaw (b + d) k) =
        (l1Raw : ℚ) / (binom : ℚ) := by
      have hterm :
          (∑ U ∈ Finset.range (2 ^ d),
            |blockLawMap F b (b + d) U k - binomLaw (b + d) k| / binomLaw (b + d) k) =
          (∑ U ∈ Finset.range (2 ^ d),
            (absDiff (2 ^ d * blockHitsMap F b (b + d) U k) binom : ℚ)) / (binom : ℚ) := by
        have hsd :
            (∑ U ∈ Finset.range (2 ^ d),
              (absDiff (2 ^ d * blockHitsMap F b (b + d) U k) binom : ℚ)) / (binom : ℚ) =
            ∑ U ∈ Finset.range (2 ^ d),
              (absDiff (2 ^ d * blockHitsMap F b (b + d) U k) binom : ℚ) / (binom : ℚ) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        rw [hsd]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hU_lt : U < 2 ^ d := Finset.mem_range.mp hU
        let _ := hU_lt
        rw [cast_absDiff_rat]
        unfold blockLawMap binomLaw
        rw [hbinom_eq, h2bd]
        have hrew :
            (blockHitsMap F b (b + d) U k : ℚ) / (2 ^ b : ℚ) -
              (binom : ℚ) / ((2 ^ b : ℚ) * (2 ^ d : ℚ)) =
            (((2 ^ d * blockHitsMap F b (b + d) U k : ℕ) : ℚ) - (binom : ℚ)) /
              ((2 ^ b : ℚ) * (2 ^ d : ℚ)) := by
          push_cast
          field_simp [ne_of_gt h2b_pos, ne_of_gt h2d_pos]
        rw [hrew, abs_div, abs_of_pos (mul_pos h2b_pos h2d_pos)]
        field_simp [ne_of_gt h2b_pos, ne_of_gt h2d_pos, ne_of_gt hC_pos]
      rw [hterm]
      congr 1
      have hnat_sum :
          (∑ U ∈ Finset.range (2 ^ d),
            absDiff (2 ^ d * blockHitsMap F b (b + d) U k) binom) = l1Raw := by
        rw [← hl1_eq]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [hlk U (Finset.mem_range.mp hU)]
      exact_mod_cast hnat_sum
    rw [hsum_q]
    push_cast
    field_simp [ne_of_gt h2d_pos, ne_of_gt hC_pos]

/-- Fast tail-recursive $n$-step evaluator `(T₁^[n] x, oddCountPlus x n)` for single-block
endpoint coalescence verification. -/
def evalOrbitPlus : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, c => (x, c)
  | n + 1, x, c => evalOrbitPlus n (T₁ x) (c + x % 2)

private lemma evalOrbitPlus_spec :
    ∀ n x c, evalOrbitPlus n x c = (T₁^[n] x, c + oddCountPlus x n) := by
  intro n
  induction n with
  | zero =>
    intro x c
    simp [evalOrbitPlus, oddCountPlus, oddCountMap]
  | succ n ih =>
    intro x c
    rw [evalOrbitPlus, ih]
    simp only [Prod.mk.injEq]
    refine ⟨by rw [Function.iterate_succ_apply], ?_⟩
    unfold oddCountPlus
    rw [oddCountMap_succ_left, add_assoc]

/-- Binary divide-and-conquer scanner over `2^d` consecutive inputs `[start, start + 2^d)`
(recursion depth `d`, e.g. `d = 10` for `1024` inputs — avoiding stack-depth overflow in
`decide +kernel`). -/
def scanBlockCoalescence (n k target : ℕ) : ℕ → ℕ → ℕ × Bool
  | 0, start =>
    let res := evalOrbitPlus n start 0
    if res.2 == k then (1, res.1 == target) else (0, true)
  | d + 1, start =>
    let lhs := scanBlockCoalescence n k target d start
    let rhs := scanBlockCoalescence n k target d (start + 2 ^ d)
    (lhs.1 + rhs.1, lhs.2 && rhs.2)

private lemma scanBlockCoalescence_spec (n k target : ℕ) :
    ∀ d start,
      scanBlockCoalescence n k target d start =
        (∑ r ∈ Finset.range (2 ^ d), (if oddCountPlus (start + r) n = k then 1 else 0),
         decide (∀ r < 2 ^ d, oddCountPlus (start + r) n = k → T₁^[n] (start + r) = target)) := by
  intro d
  induction d with
  | zero =>
    intro start
    simp only [scanBlockCoalescence, evalOrbitPlus_spec, zero_add, pow_zero, Finset.range_one,
      Finset.sum_singleton, add_zero]
    by_cases hck : oddCountPlus start n = k
    · simp only [hck, beq_self_eq_true, ↓reduceIte, Prod.mk.injEq]
      refine ⟨trivial, ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h r hr _
        have hr0 : r = 0 := by omega
        subst hr0
        simpa using h
      · intro hall
        simpa using hall 0 (by decide) (by simpa using hck)
    · have hbeq : (oddCountPlus start n == k) = false := beq_false_of_ne hck
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, if_neg hck, Prod.mk.injEq]
      refine ⟨trivial, ?_⟩
      symm
      rw [decide_eq_true_eq]
      intro r hr hrk
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [add_zero] at hrk
      exact absurd hrk hck
  | succ d ih =>
    intro start
    simp only [scanBlockCoalescence, ih, Prod.mk.injEq]
    constructor
    · have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hsplit, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [add_assoc]
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      constructor
      · rintro ⟨hL, hR⟩ r hr hrk
        by_cases hlt : r < 2 ^ d
        · exact hL r hlt hrk
        · have hr' : r - 2 ^ d < 2 ^ d := by omega
          have hrew : start + 2 ^ d + (r - 2 ^ d) = start + r := by omega
          have := hR (r - 2 ^ d) hr' (by rwa [hrew])
          rwa [hrew] at this
      · intro hall
        refine ⟨fun r hr => hall r (by omega), fun r hr hrk => ?_⟩
        rw [add_assoc] at hrk ⊢
        exact hall (2 ^ d + r) (by omega) hrk

/-! ### In-Kernel `decide +kernel` Certificates for Pillars 1 & 2 -/

/-- **Pillar 1 Certificate — Identical Rational Central Relative $L^1$ Errors on `3n + 1` and
`3n - 1` (`decide +kernel`):**
Across $(b, n) \in \{(4, 6), (6, 9), (8, 12)\}$ at central count $k = \lfloor n / 2 \rfloor$,
both `3n + 1` and `3n - 1` achieve the exact same rational relative $L^1$ errors
`1 / 5 > 4 / 21 > 19 / 168`. -/
theorem cert_sign_mirror_central_errors :
    relL1ErrorPlus 4 6 3 = 1 / 5 ∧
      relL1ErrorMinus 4 6 3 = 1 / 5 ∧
      relL1ErrorPlus 6 9 4 = 4 / 21 ∧
      relL1ErrorMinus 6 9 4 = 4 / 21 ∧
      relL1ErrorPlus 8 12 6 = 19 / 168 ∧
      relL1ErrorMinus 8 12 6 = 19 / 168 ∧
      ((19 : ℚ) / 168 < 4 / 21 ∧ (4 : ℚ) / 21 < 1 / 5) := by
  have hp46 := (evalBlockStats_spec isDyadicThreeShortcut_T₁ (b := 4) (d := 2) (k := 3)
    (binom := 20) (zeros := 0) (l1Raw := 16) (by decide +kernel) (by decide)
    (by decide +kernel)).2
  have hm46 := (evalBlockStats_spec isDyadicThreeShortcut_TMinus (b := 4) (d := 2) (k := 3)
    (binom := 20) (zeros := 0) (l1Raw := 16) (by decide +kernel) (by decide)
    (by decide +kernel)).2
  have hp69 := (evalBlockStats_spec isDyadicThreeShortcut_T₁ (b := 6) (d := 3) (k := 4)
    (binom := 126) (zeros := 0) (l1Raw := 192) (by decide +kernel) (by decide)
    (by decide +kernel)).2
  have hm69 := (evalBlockStats_spec isDyadicThreeShortcut_TMinus (b := 6) (d := 3) (k := 4)
    (binom := 126) (zeros := 0) (l1Raw := 192) (by decide +kernel) (by decide)
    (by decide +kernel)).2
  have hp812 := (evalBlockStats_spec isDyadicThreeShortcut_T₁ (b := 8) (d := 4) (k := 6)
    (binom := 924) (zeros := 0) (l1Raw := 1672) (by decide +kernel) (by decide)
    (by decide +kernel)).2
  have hm812 := (evalBlockStats_spec isDyadicThreeShortcut_TMinus (b := 8) (d := 4) (k := 6)
    (binom := 924) (zeros := 0) (l1Raw := 1672) (by decide +kernel) (by decide)
    (by decide +kernel)).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · simpa using (hp46.trans (by norm_num))
  · simpa using (hm46.trans (by norm_num))
  · simpa using (hp69.trans (by norm_num))
  · simpa using (hm69.trans (by norm_num))
  · simpa using (hp812.trans (by norm_num))
  · simpa using (hm812.trans (by norm_num))

/-- **Pillar 2 Breakdown 2 Certificate — Pre-Contraction Branch Coalescence at $(b, n, k) = (10, 18, 4)$
vs Non-Contracted Recovery at $k = 6$ (`decide +kernel`):**
1. Expected hits per $1024$-block at $k = 4$ is $2^{10} p_{18}(4) = 765 / 64 > 11$, yet branch
   width $2^{10} \cdot 3^4 / 2^{18} = 81 / 256 < 1$;
2. Exactly **$106$ of $256$** high quotients $U$ have $P_U^+(4) = 0$;
3. Block $U = 59$ contains **$48$** count-$4$ inputs $x \in [59 \cdot 2^{10}, 60 \cdot 2^{10})$,
   and **all $48$ coalesce onto the single terminal integer $T_1^{[18]}(x) = 19$**;
4. Exact relative $L^1$ error at $(10, 18, 4)$ is `95711 / 97920`;
5. Crossing branch width $> 1$ at $k = 6$ ($2^{10} \cdot 3^6 / 2^{18} = 729 / 256 > 1$) drops
   empty blocks to **`0` of `256`** and cuts relative $L^1$ error to `44853 / 198016`. -/
theorem cert_breakdown2_branch_coalescence_b10_n18 :
    ((2 ^ 10 : ℚ) * binomLaw 18 4 = 765 / 64 ∧ (11 : ℚ) < 765 / 64) ∧
      ((2 ^ 10 : ℚ) * (3 ^ 4 : ℚ) / (2 ^ 18 : ℚ) = 81 / 256 ∧ (81 : ℚ) / 256 < 1) ∧
      ((Finset.range 256).filter (fun U => blockLawPlus 10 18 U 4 = 0)).card = 106 ∧
      blockHitsPlus 10 18 59 4 = 48 ∧
      (∀ x ∈ alignedBlock 10 59, oddCountPlus x 18 = 4 → T₁^[18] x = 19) ∧
      relL1ErrorPlus 10 18 4 = 95711 / 97920 ∧
      ((2 ^ 10 : ℚ) * (3 ^ 6 : ℚ) / (2 ^ 18 : ℚ) = 729 / 256 ∧ (1 : ℚ) < 729 / 256) ∧
      ((Finset.range 256).filter (fun U => blockLawPlus 10 18 U 6 = 0)).card = 0 ∧
      relL1ErrorPlus 10 18 6 = 44853 / 198016 := by
  have hk4 := evalBlockStats_spec isDyadicThreeShortcut_T₁ (b := 10) (d := 8) (k := 4)
    (binom := 3060) (zeros := 106) (l1Raw := 765688)
    (by decide +kernel) (by decide) (by decide +kernel)
  have hk6 := evalBlockStats_spec isDyadicThreeShortcut_T₁ (b := 10) (d := 8) (k := 6)
    (binom := 18564) (zeros := 0) (l1Raw := 1076472)
    (by decide +kernel) (by decide) (by decide +kernel)
  have hu59_raw :
      scanBlockCoalescence 18 4 19 10 (2 ^ 10 * 59) = (48, true) := by
    decide +kernel
  rw [scanBlockCoalescence_spec] at hu59_raw
  simp only [Prod.mk.injEq, decide_eq_true_eq] at hu59_raw
  obtain ⟨hu59_cnt, hu59_coal⟩ := hu59_raw
  have hu59_hits : blockHitsPlus 10 18 59 4 = 48 := by
    unfold blockHitsPlus
    rw [blockHitsMap_eq_sum_range]
    exact hu59_cnt
  have hu59_all : ∀ x ∈ alignedBlock 10 59, oddCountPlus x 18 = 4 → T₁^[18] x = 19 := by
    intro x hx hxk
    unfold alignedBlock at hx
    rw [Finset.mem_Ico] at hx
    have hr_lt : x - 2 ^ 10 * 59 < 2 ^ 10 := by omega
    have hx_eq : 2 ^ 10 * 59 + (x - 2 ^ 10 * 59) = x := by omega
    have hcoal := hu59_coal (x - 2 ^ 10 * 59) hr_lt (by rw [hx_eq]; exact hxk)
    rw [hx_eq] at hcoal
    exact hcoal
  have hbinom_k4 : binomLaw 18 4 = (3060 : ℚ) / (2 ^ 18 : ℚ) := by
    unfold binomLaw
    have hc : Nat.choose 18 4 = 3060 := by decide +kernel
    rw [hc]
    norm_num
  refine ⟨?_, by norm_num, ?_, hu59_hits, hu59_all, ?_, by norm_num, ?_, ?_⟩
  · rw [hbinom_k4]
    norm_num
  · simpa using hk4.1
  · simpa using (hk4.2.trans (by norm_num))
  · simpa using hk6.1
  · simpa using (hk6.2.trans (by norm_num))

/-- **Pillar 2 Breakdown 3 Certificate — Post-Contraction Central Relative $L^1$ Error Exceeding `1`
(`decide +kernel`):**
At $(b, n, k) = (3, 15, 7)$ ($n = 15 > b / \mu \approx 14.46$), central relative $L^1$ error
exceeds unity: $\mathcal{E}_{\mathrm{rel}}^+(3, 15, 7) = 13473209 / 13178880 > 1$. -/
theorem cert_breakdown3_post_contraction_b3_n15_k7 :
    relL1ErrorPlus 3 15 7 = 13473209 / 13178880 ∧
      (1 : ℚ) < relL1ErrorPlus 3 15 7 := by
  have hk7 := (evalBlockStats_spec isDyadicThreeShortcut_T₁ (b := 3) (d := 12) (k := 7)
    (binom := 6435) (zeros := 1908) (l1Raw := 26946418)
    (by decide +kernel) (by decide) (by decide +kernel)).2
  have heq : relL1ErrorPlus 3 15 7 = 13473209 / 13178880 := by
    simpa using (hk7.trans (by norm_num))
  exact ⟨heq, by rw [heq]; norm_num⟩


/-! ## §3. Pillar 3: `W2055` §2 Single-Spacing Shift, Trit-Vanishing, & $m = 20$ Crossover -/

/-- **Exact Symbolic Affine Upper Bound on $T_1^{[m]}(x_0)$ (`W2055` §2):**
For every $m \ge 0$ and every $x_0 \in \mathbb{N}$ with $y = K_m^+(x_0)$,
$$2^m \cdot \bigl(T_1^{[m]}(x_0) + 1\bigr) \le 3^y \cdot \bigl(x_0 + 2^m\bigr).$$ -/
theorem two_pow_mul_iterate_succ_le (x₀ m : ℕ) :
    2 ^ m * (T₁^[m] x₀ + 1) ≤ 3 ^ oddCountPlus x₀ m * (x₀ + 2 ^ m) := by
  induction m with
  | zero => simp [oddCountPlus, oddCountMap]
  | succ m ih =>
    unfold oddCountPlus at ih ⊢
    rw [Function.iterate_succ_apply', oddCountMap_succ_right]
    set z := T₁^[m] x₀
    set y := oddCountMap T₁ x₀ m
    have h3y_pos : 1 ≤ 3 ^ y := Nat.one_le_pow y 3 (by decide)
    rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
    · have hTz : T₁ z = z / 2 := by simp [T₁, hz0]
      rw [hz0, add_zero, hTz]
      have h2z : 2 * (z / 2) = z := by omega
      have hrew_lhs : 2 ^ (m + 1) * (z / 2 + 1) = 2 ^ m * (z + 1) + 2 ^ m := by
        rw [pow_succ]
        calc
          2 ^ m * 2 * (z / 2 + 1) = 2 ^ m * (2 * (z / 2) + 2) := by ring
          _ = 2 ^ m * (z + 2) := by rw [h2z]
          _ = 2 ^ m * (z + 1) + 2 ^ m := by ring
      have hrew_rhs : 3 ^ y * (x₀ + 2 ^ (m + 1)) = 3 ^ y * (x₀ + 2 ^ m) + 3 ^ y * 2 ^ m := by
        rw [pow_succ]
        ring
      have h2m_le : 2 ^ m ≤ 3 ^ y * 2 ^ m := by
        simpa using Nat.mul_le_mul_right (2 ^ m) h3y_pos
      rw [hrew_lhs, hrew_rhs]
      exact Nat.add_le_add ih h2m_le
    · have hTz : T₁ z = (3 * z + 1) / 2 := by simp [T₁, hz1]
      rw [hz1, hTz]
      have h2z : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
      have hrew_lhs : 2 ^ (m + 1) * ((3 * z + 1) / 2 + 1) = 3 * (2 ^ m * (z + 1)) := by
        rw [pow_succ]
        calc
          2 ^ m * 2 * ((3 * z + 1) / 2 + 1) = 2 ^ m * (2 * ((3 * z + 1) / 2) + 2) := by ring
          _ = 2 ^ m * (3 * z + 1 + 2) := by rw [h2z]
          _ = 3 * (2 ^ m * (z + 1)) := by ring
      rw [hrew_lhs, pow_succ']
      calc
        3 * (2 ^ m * (z + 1)) ≤ 3 * (3 ^ y * (x₀ + 2 ^ m)) := Nat.mul_le_mul_left 3 ih
        _ = 3 * 3 ^ y * (x₀ + 2 ^ m) := by ring
        _ ≤ 3 * 3 ^ y * (x₀ + 2 ^ (m + 1)) := by
            refine Nat.mul_le_mul_left _ ?_
            have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega

/-- Strict unshifted form: $2^m \cdot T_1^{[m]}(x_0) < 3^y \cdot x_0 + 3^y \cdot 2^m$. -/
theorem two_pow_mul_iterate_lt (x₀ m : ℕ) :
    2 ^ m * T₁^[m] x₀ < 3 ^ oddCountPlus x₀ m * x₀ + 3 ^ oddCountPlus x₀ m * 2 ^ m := by
  have hle := two_pow_mul_iterate_succ_le x₀ m
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  calc
    2 ^ m * T₁^[m] x₀ < 2 ^ m * (T₁^[m] x₀ + 1) := by
      rw [mul_add, mul_one]
      omega
    _ ≤ 3 ^ oddCountPlus x₀ m * (x₀ + 2 ^ m) := hle
    _ = 3 ^ oddCountPlus x₀ m * x₀ + 3 ^ oddCountPlus x₀ m * 2 ^ m := by ring

/-- **`W2055` §2 Single-Spacing Shift Theorem (`T₁^[m] x₀ < 3^(y+1) + 3^y < 2 * 3^(y+1)`):**
Whenever $x_0 < 3 \cdot 2^m$ (with $y = K_m^+(x_0)$):
1. $T_1^{[m]}(x_0) < 3^{y + 1} + 3^y < 2 \cdot 3^{y + 1}$;
2. $T_1^{[m]}(x_0) / 3^{y + 1} \le 1$ (the progression anchor shifts by **at most 1 spacing**
   $3^{y + 1}$);
3. For any block translate $x' = 3 \cdot 2^m \cdot q + x_0$,
   $T_1^{[m]}(x') = 3^{y + 1} \cdot q + T_1^{[m]}(x_0)$ and
   $q \le T_1^{[m]}(x') / 3^{y + 1} \le q + 1$. -/
theorem w2055_single_spacing_shift_bound {x₀ m : ℕ} (hx₀ : x₀ < 3 * 2 ^ m) (q : ℕ) :
    let y := oddCountPlus x₀ m
    T₁^[m] x₀ < 3 ^ (y + 1) + 3 ^ y ∧
      3 ^ (y + 1) + 3 ^ y < 2 * 3 ^ (y + 1) ∧
      T₁^[m] x₀ / 3 ^ (y + 1) ≤ 1 ∧
      T₁^[m] (3 * 2 ^ m * q + x₀) = 3 ^ (y + 1) * q + T₁^[m] x₀ ∧
      q ≤ T₁^[m] (3 * 2 ^ m * q + x₀) / 3 ^ (y + 1) ∧
      T₁^[m] (3 * 2 ^ m * q + x₀) / 3 ^ (y + 1) ≤ q + 1 := by
  intro y
  have h3y_pos : 0 < 3 ^ y := Nat.pow_pos (by decide)
  have h3y1_pos : 0 < 3 ^ (y + 1) := Nat.pow_pos (by decide)
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hlt_mul : 2 ^ m * T₁^[m] x₀ < 2 ^ m * (3 ^ (y + 1) + 3 ^ y) := by
    have hbase := two_pow_mul_iterate_lt x₀ m
    have hx_bound : 3 ^ y * x₀ < 3 ^ y * (3 * 2 ^ m) :=
      Nat.mul_lt_mul_of_pos_left hx₀ h3y_pos
    have hfour : 3 ^ y * (3 * 2 ^ m) + 3 ^ y * 2 ^ m = 2 ^ m * (3 ^ (y + 1) + 3 ^ y) := by
      rw [pow_succ]
      ring
    dsimp only [y] at *
    omega
  have hlt1 : T₁^[m] x₀ < 3 ^ (y + 1) + 3 ^ y :=
    Nat.lt_of_mul_lt_mul_left hlt_mul
  have hlt2 : 3 ^ (y + 1) + 3 ^ y < 2 * 3 ^ (y + 1) := by
    rw [pow_succ]
    omega
  have hlt_two : T₁^[m] x₀ < 2 * 3 ^ (y + 1) := lt_trans hlt1 hlt2
  have hdiv_le1 : T₁^[m] x₀ / 3 ^ (y + 1) ≤ 1 := by
    have : T₁^[m] x₀ / 3 ^ (y + 1) < 2 :=
      (Nat.div_lt_iff_lt_mul h3y1_pos).mpr (by linarith)
    omega
  have htrans : T₁^[m] (3 * 2 ^ m * q + x₀) = 3 ^ (y + 1) * q + T₁^[m] x₀ := by
    have hrew : 3 * 2 ^ m * q + x₀ = x₀ + (3 * q) * 2 ^ m := by ring
    rw [hrew, iterate_T₁_add_two_pow_mul]
    dsimp only [y]
    rw [pow_succ]
    ring
  have hdiv_q :
      T₁^[m] (3 * 2 ^ m * q + x₀) / 3 ^ (y + 1) = q + T₁^[m] x₀ / 3 ^ (y + 1) := by
    rw [htrans, add_comm, mul_comm (3 ^ (y + 1)) q,
      Nat.add_mul_div_right _ _ h3y1_pos, add_comm]
  exact ⟨hlt1, hlt2, hdiv_le1, htrans,
    by rw [hdiv_q]; exact Nat.le_add_right q _,
    by rw [hdiv_q]; exact Nat.add_le_add_left hdiv_le1 q⟩

/-- **`W2055` §2 Mod-$3^{y+1}$ Trit-Vanishing / Period-Invariance Identity:**
Translating $x_0$ by any period multiple $3 \cdot 2^m \cdot h$ preserves both the $m$-step odd
count $y = K_m^+(x_0)$ and the output residue $T_1^{[m]}(x_0) \bmod 3^{y + 1}$. -/
theorem w2055_trit_vanishing_mod_three_pow (x₀ m h : ℕ) :
    let y := oddCountPlus x₀ m
    oddCountPlus (x₀ + 3 * 2 ^ m * h) m = y ∧
      T₁^[m] (x₀ + 3 * 2 ^ m * h) % 3 ^ (y + 1) = T₁^[m] x₀ % 3 ^ (y + 1) := by
  intro y
  have hrew : x₀ + 3 * 2 ^ m * h = x₀ + (3 * h) * 2 ^ m := by ring
  have hcnt : oddCountPlus (x₀ + 3 * 2 ^ m * h) m = y := by
    rw [hrew]
    exact oddCountMap_add_two_pow_mul isDyadicThreeShortcut_T₁ x₀ (3 * h) m
  have hmod : T₁^[m] (x₀ + 3 * 2 ^ m * h) % 3 ^ (y + 1) = T₁^[m] x₀ % 3 ^ (y + 1) := by
    rw [hrew, iterate_T₁_add_two_pow_mul]
    dsimp only [y]
    have hmul : 3 * h * 3 ^ oddCountPlus x₀ m = h * 3 ^ (oddCountPlus x₀ m + 1) := by
      rw [pow_succ]
      ring
    rw [hmul, Nat.add_mul_mod_self_right]
  exact ⟨hcnt, hmod⟩

/-! ### Exact $m = 20$ ($r = 10$) Central Word-Count vs Ternary-Modulus Crossover -/

private lemma central_binom_step_identity (r : ℕ) :
    (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 :
      Nat.choose (2 * r + 2) (r + 1) * (r + 1) = (2 * r + 2) * Nat.choose (2 * r + 1) r := by
    simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (2 * r + 1) r).symm
  have h2 :
      Nat.choose (2 * r + 1) (r + 1) * (r + 1) = (2 * r + 1) * Nat.choose (2 * r) r := by
    simpa using (Nat.add_one_mul_choose_eq (2 * r) r).symm
  have hsymm : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
    have h := Nat.choose_symm (show r + 1 ≤ 2 * r + 1 by omega)
    rw [show 2 * r + 1 - (r + 1) = r by omega] at h
    exact h
  have hmul :
      (r + 1) * ((r + 1) * Nat.choose (2 * r + 2) (r + 1)) =
        (r + 1) * (2 * (2 * r + 1) * Nat.choose (2 * r) r) := by
    calc
      (r + 1) * ((r + 1) * Nat.choose (2 * r + 2) (r + 1))
          = (r + 1) * (Nat.choose (2 * r + 2) (r + 1) * (r + 1)) := by ring
      _ = (r + 1) * ((2 * r + 2) * Nat.choose (2 * r + 1) r) := by rw [h1]
      _ = 2 * (r + 1) * (Nat.choose (2 * r + 1) (r + 1) * (r + 1)) := by
          rw [hsymm]
          ring
      _ = (r + 1) * (2 * (2 * r + 1) * Nat.choose (2 * r) r) := by
          rw [h2]
          ring
  have heq : (r + 1) * Nat.choose (2 * r + 2) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) hmul
  simpa [show 2 * (r + 1) = 2 * r + 2 by ring] using heq

/-- Below $m = 20$ ($1 \le r \le 9$), the central binomial word count is strictly smaller than
the ternary modulus: $\binom{2r}{r} < 3^{r + 1}$ (`decide +kernel`). -/
theorem central_binom_lt_three_pow_below_ten {r : ℕ} (hr1 : 1 ≤ r) (hr9 : r ≤ 9) :
    Nat.choose (2 * r) r < 3 ^ (r + 1) := by
  have hall : ∀ r ∈ Finset.Icc 1 9, Nat.choose (2 * r) r < 3 ^ (r + 1) := by
    decide +kernel
  exact hall r (Finset.mem_Icc.mpr ⟨hr1, hr9⟩)

/-- At $m = 20$ ($r = 10$), $\binom{20}{10} = 184{,}756 > 177{,}147 = 3^{11}$ (`decide +kernel`). -/
theorem central_binom_m20_crossover_values :
    Nat.choose 20 10 = 184756 ∧ 3 ^ 11 = 177147 ∧ 3 ^ 11 < Nat.choose 20 10 := by
  decide +kernel

/-- For all $r \ge 10$ ($m = 2r \ge 20$), $\binom{2r}{r} > 3^{r + 1}$ strictly. -/
theorem three_pow_lt_central_binom_of_ten_le {r : ℕ} (hr : 10 ≤ r) :
    3 ^ (r + 1) < Nat.choose (2 * r) r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 10 + k := ⟨r - 10, by omega⟩
  clear hr
  induction k with
  | zero =>
    simpa using central_binom_m20_crossover_values.2.2
  | succ k ih =>
    set r' := 10 + k
    have hstep := central_binom_step_identity r'
    have h4r : 3 * (r' + 1) < 2 * (2 * r' + 1) := by omega
    have h3_pos : 0 < 3 ^ (r' + 1) := Nat.pow_pos (by decide)
    have hmul_lt :
        (r' + 1) * 3 ^ (r' + 2) < (r' + 1) * Nat.choose (2 * (r' + 1)) (r' + 1) := by
      rw [hstep, show 3 ^ (r' + 2) = 3 * 3 ^ (r' + 1) by rw [pow_succ]; ring]
      calc
        (r' + 1) * (3 * 3 ^ (r' + 1)) = 3 * (r' + 1) * 3 ^ (r' + 1) := by ring
        _ < 2 * (2 * r' + 1) * 3 ^ (r' + 1) := Nat.mul_lt_mul_of_pos_right h4r h3_pos
        _ < 2 * (2 * r' + 1) * Nat.choose (2 * r') r' :=
            Nat.mul_lt_mul_of_pos_left ih (by omega)
    have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
    simpa [r', Nat.add_assoc] using hlt

/-- **Complete Central Ternary Crossover Characterization (`W2055` §2):**
For all $r \ge 1$ ($m = 2r$), $\binom{2r}{r} > 3^{r+1} \iff r \ge 10$ and
$\binom{2r}{r} < 3^{r+1} \iff r \le 9$. -/
theorem central_binom_ternary_crossover_iff {r : ℕ} (hr : 1 ≤ r) :
    (3 ^ (r + 1) < Nat.choose (2 * r) r ↔ 10 ≤ r) ∧
      (Nat.choose (2 * r) r < 3 ^ (r + 1) ↔ r ≤ 9) := by
  constructor
  · constructor
    · intro hgt
      by_contra hlt10
      have h9 : r ≤ 9 := by omega
      have hlt := central_binom_lt_three_pow_below_ten hr h9
      omega
    · exact three_pow_lt_central_binom_of_ten_le
  · constructor
    · intro hlt
      by_contra hgt9
      have h10 : 10 ≤ r := by omega
      have hgt := three_pow_lt_central_binom_of_ten_le h10
      omega
    · exact central_binom_lt_three_pow_below_ten hr


/-! ## §4. Pillar 4: `W1982` Eq. (1) Sharp Necessary-and-Sufficient Threshold $n > 2^r$ -/

/-- Membership in the terminal $\{1, 2\}$ cycle of `Collatz.T₁`. -/
def InOneTwo (z : ℕ) : Prop := z = 1 ∨ z = 2

/-- Eventual entry into $\{1, 2\}$ under `Collatz.T₁`. -/
def ReachesOneTwo (z : ℕ) : Prop := ∃ t : ℕ, InOneTwo (T₁^[t] z)

/-- First-entrance time $\tau_{\{1,2\}}(z)$ under `Collatz.T₁` (`0` if $z$ never reaches $\{1, 2\}$). -/
noncomputable def tauOneTwo (z : ℕ) : ℕ :=
  open Classical in
  if h : ReachesOneTwo z then Nat.find h else 0

/-- `W1982` §1 depth-$r$ terminal cut $C_r = \{z > 2 : \tau_{\{1,2\}}(z) = r\}$. -/
def InTerminalCut (r z : ℕ) : Prop :=
  2 < z ∧ ReachesOneTwo z ∧ tauOneTwo z = r

/-- Event that the `T₁`-orbit of $n$ hits $E$ within $w$ steps ($\tau_E(n) \le w$). -/
def HitsTargetWithin (E : Set ℕ) (w n : ℕ) : Prop :=
  ∃ k ≤ w, T₁^[k] n ∈ E

/-- Event that the `T₁`-orbit of $n$ eventually hits $E$ ($\tau_E(n) < \infty$). -/
def HitsTargetEventually (E : Set ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T₁^[k] n ∈ E

/-- Indicator $\mathbf{1}_{\tau(n) \le t} \in \{0, 1\}$ (`W1982` Eq. (1) LHS at finite deadline $t$). -/
noncomputable def indOneTwoWithin (t n : ℕ) : ℕ :=
  open Classical in
  if ReachesOneTwo n ∧ tauOneTwo n ≤ t then 1 else 0

/-- Indicator $\mathbf{1}_{\tau(n) < \infty} \in \{0, 1\}$ (`W1982` Eq. (1) LHS at $t = \infty$). -/
noncomputable def indOneTwoEventually (n : ℕ) : ℕ :=
  open Classical in
  if ReachesOneTwo n then 1 else 0

/-- Indicator $g^E_w(n) = \mathbf{1}_{\tau_E(n) \le w} \in \{0, 1\}$ (`W1982` §1). -/
noncomputable def gHitWithin (E : Set ℕ) (w n : ℕ) : ℕ :=
  open Classical in
  if HitsTargetWithin E w n then 1 else 0

/-- Indicator $g^E_\infty(n) = \mathbf{1}_{\tau_E(n) < \infty} \in \{0, 1\}$ (`W1982` §1 at $w = \infty$). -/
noncomputable def gHitEventually (E : Set ℕ) (n : ℕ) : ℕ :=
  open Classical in
  if HitsTargetEventually E n then 1 else 0

lemma inOneTwo_iterate {z : ℕ} (hz : InOneTwo z) (k : ℕ) : InOneTwo (T₁^[k] z) := by
  rcases hz with rfl | rfl
  · exact (iterate_T₁_one_two k).1
  · exact (iterate_T₁_one_two k).2

private lemma iterate_T₁_zero_eq (k : ℕ) : T₁^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

lemma tauOneTwo_spec {z : ℕ} (h : ReachesOneTwo z) :
    InOneTwo (T₁^[tauOneTwo z] z) ∧ ∀ t < tauOneTwo z, ¬ InOneTwo (T₁^[t] z) := by
  classical
  unfold tauOneTwo
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun t ht => Nat.find_min h ht⟩

lemma tauOneTwo_eq_iff {z t : ℕ} (h : ReachesOneTwo z) :
    tauOneTwo z = t ↔ InOneTwo (T₁^[t] z) ∧ ∀ i < t, ¬ InOneTwo (T₁^[i] z) := by
  obtain ⟨hhit, hmin⟩ := tauOneTwo_spec h
  constructor
  · rintro rfl
    exact ⟨hhit, hmin⟩
  · rintro ⟨ht_hit, ht_min⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht_min (tauOneTwo z) hlt hhit
    · exact hmin t hgt ht_hit

lemma inTerminalCut_iff_of_pos {r z : ℕ} (hr : 1 ≤ r) :
    InTerminalCut r z ↔ 2 < z ∧ tauOneTwo z = r := by
  unfold InTerminalCut
  constructor
  · rintro ⟨hz, _, ht⟩
    exact ⟨hz, ht⟩
  · rintro ⟨hz, ht⟩
    refine ⟨hz, ?_, ht⟩
    by_contra hnr
    unfold tauOneTwo at ht
    rw [dif_neg hnr] at ht
    omega

lemma two_lt_before_of_two_lt_iterate {z k : ℕ} (hgt : 2 < T₁^[k] z) :
    ∀ i ≤ k, 2 < T₁^[i] z ∧ ¬ InOneTwo (T₁^[i] z) := by
  have hz_pos : 0 < z := by
    by_contra hz0
    have h0 : z = 0 := by omega
    subst h0
    rw [iterate_T₁_zero_eq] at hgt
    omega
  intro i hi
  have hi_pos : 0 < T₁^[i] z := iterate_T₁_pos hz_pos i
  have hgt_i : 2 < T₁^[i] z := by
    by_contra hle2
    have hin : InOneTwo (T₁^[i] z) := by
      unfold InOneTwo
      omega
    have hdecomp : k = (k - i) + i := by omega
    have hin_k : InOneTwo (T₁^[k] z) := by
      rw [hdecomp, Function.iterate_add_apply]
      exact inOneTwo_iterate hin (k - i)
    rcases hin_k with h1 | h2 <;> omega
  refine ⟨hgt_i, ?_⟩
  rintro (h1 | h2) <;> omega

lemma reachesOneTwo_and_tau_shift_of_two_lt {z k : ℕ} (hgt : 2 < T₁^[k] z) :
    (ReachesOneTwo z ↔ ReachesOneTwo (T₁^[k] z)) ∧
      (ReachesOneTwo z → tauOneTwo z = k + tauOneTwo (T₁^[k] z)) := by
  have hbefore := two_lt_before_of_two_lt_iterate hgt
  have hiff : ReachesOneTwo z ↔ ReachesOneTwo (T₁^[k] z) := by
    constructor
    · rintro ⟨t, ht⟩
      have hkt : k < t := by
        by_contra hle
        exact (hbefore t (by omega)).2 ht
      refine ⟨t - k, ?_⟩
      rw [← Function.iterate_add_apply, show t - k + k = t by omega]
      exact ht
    · rintro ⟨s, hs⟩
      refine ⟨s + k, ?_⟩
      rwa [Function.iterate_add_apply]
  refine ⟨hiff, fun hr => ?_⟩
  have hr' : ReachesOneTwo (T₁^[k] z) := hiff.mp hr
  obtain ⟨hhit', hmin'⟩ := tauOneTwo_spec hr'
  refine (tauOneTwo_eq_iff hr).mpr ⟨?_, ?_⟩
  · rw [add_comm k, Function.iterate_add_apply]
    exact hhit'
  · intro i hi
    by_cases hik : i ≤ k
    · exact (hbefore i hik).2
    · have hdecomp : i = (i - k) + k := by omega
      rw [hdecomp, Function.iterate_add_apply]
      exact hmin' (i - k) (by omega)

/-! ### Downward Halving Bound $z \le 2^k T_1^{[k]}(z)$ & Sharp $\tau \ge r$ Above $2^r$ -/

/-- Every shortcut step divides by at most $2$: $z \le 2 \cdot T_1(z)$. -/
lemma le_two_mul_T₁ (z : ℕ) : z ≤ 2 * T₁ z := by
  unfold T₁
  rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
  · rw [if_pos h0]
    omega
  · rw [if_neg (by omega)]
    omega

/-- **$k$-Step Downward Halving Bound (`z ≤ 2^k * T₁^[k] z`):** -/
theorem le_two_pow_mul_iterate (z k : ℕ) : z ≤ 2 ^ k * T₁^[k] z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    calc
      z ≤ 2 * T₁ z := le_two_mul_T₁ z
      _ ≤ 2 * (2 ^ k * T₁^[k] (T₁ z)) := Nat.mul_le_mul_left 2 (ih (T₁ z))
      _ = 2 * 2 ^ k * T₁^[k] (T₁ z) := by ring

/-- Every $z$ reaching $\{1, 2\}$ in $\tau(z) \le r - 1$ steps satisfies $z \le 2^r$. -/
theorem le_two_pow_of_tau_le_pred {r z : ℕ} (hr : 1 ≤ r) (hreach : ReachesOneTwo z)
    (htau : tauOneTwo z ≤ r - 1) :
    z ≤ 2 ^ r := by
  obtain ⟨hhit, _⟩ := tauOneTwo_spec hreach
  have hterm_le2 : T₁^[tauOneTwo z] z ≤ 2 := by
    rcases hhit with h1 | h2 <;> omega
  have hpow_le : 2 ^ tauOneTwo z ≤ 2 ^ (r - 1) :=
    Nat.pow_le_pow_right (by decide) htau
  calc
    z ≤ 2 ^ tauOneTwo z * T₁^[tauOneTwo z] z := le_two_pow_mul_iterate z (tauOneTwo z)
    _ ≤ 2 ^ (r - 1) * 2 := Nat.mul_le_mul hpow_le hterm_le2
    _ = 2 ^ r := by
        rw [← pow_succ, show r - 1 + 1 = r by omega]

/-- **Sharp $\tau$ Lower Bound Above $2^r$:**
For all $r \ge 1$ and all **$n > 2^r$**, if $n$ reaches $\{1, 2\}$ then $\tau(n) \ge r$. -/
theorem tau_ge_of_two_pow_lt {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ^ r < n)
    (hreach : ReachesOneTwo n) :
    r ≤ tauOneTwo n := by
  by_contra hlt
  have hle : tauOneTwo n ≤ r - 1 := by omega
  have := le_two_pow_of_tau_le_pred hr hreach hle
  omega

/-- Every element of $C_r$ ($r \ge 1$) lies in $[3, 2^{r + 1}]$ (confirming $C_r$ is finite). -/
theorem terminalCut_bounds {r z : ℕ} (hz : InTerminalCut r z) :
    3 ≤ z ∧ z ≤ 2 ^ (r + 1) := by
  obtain ⟨hgt2, hreach, htau⟩ := hz
  have hle : z ≤ 2 ^ (r + 1) :=
    le_two_pow_of_tau_le_pred (Nat.succ_pos r) hreach (by omega)
  exact ⟨by omega, hle⟩

/-! ### Exact Powers-of-Two Orbits & Failure of `W1982` Eq. (1) at $n = 2^r$ -/

lemma iterate_two_pow_sub {m k : ℕ} (hk : k ≤ m) :
    T₁^[k] (2 ^ m) = 2 ^ (m - k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hm1 : 1 ≤ m := by omega
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [Function.iterate_succ_apply, h2m, T₁_two_mul, ih (by omega),
      show m - 1 - k = m - (k + 1) by omega]

/-- For every $r \ge 1$, $2^r$ reaches $\{1, 2\}$ in exactly $\tau(2^r) = r - 1$ steps. -/
theorem tauOneTwo_two_pow {r : ℕ} (hr : 1 ≤ r) :
    ReachesOneTwo (2 ^ r) ∧ tauOneTwo (2 ^ r) = r - 1 := by
  have hhit : InOneTwo (T₁^[r - 1] (2 ^ r)) := by
    rw [iterate_two_pow_sub (by omega), show r - (r - 1) = 1 by omega, pow_one]
    exact Or.inr rfl
  have hreach : ReachesOneTwo (2 ^ r) := ⟨r - 1, hhit⟩
  refine ⟨hreach, (tauOneTwo_eq_iff hreach).mpr ⟨hhit, fun i hi => ?_⟩⟩
  rw [iterate_two_pow_sub (by omega)]
  have hge2 : 2 ≤ r - i := by omega
  have hgt2 : 2 < 2 ^ (r - i) := by
    have : 2 ^ 2 ≤ 2 ^ (r - i) := Nat.pow_le_pow_right (by decide) hge2
    omega
  rintro (h1 | h2) <;> omega

/-- For every $r \ge 1$, $2^{r + 1} \in C_r$ (lying in the octave $(2^r, 2^{r+1}]$ gained over
`W1982`'s $n > 2^{r+1}$). -/
theorem two_pow_succ_mem_terminalCut {r : ℕ} (hr : 1 ≤ r) :
    2 ^ r < 2 ^ (r + 1) ∧ InTerminalCut r (2 ^ (r + 1)) := by
  have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)
  have hgt2 : 2 < 2 ^ (r + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨hreach, htau⟩ := tauOneTwo_two_pow (Nat.succ_pos r)
  exact ⟨hlt, hgt2, hreach, by simpa using htau⟩

/-- **Orbit of $2^r$ Completely Misses $C_r$:**
For every $r \ge 1$ and every $k \in \mathbb{N}$, $T_1^{[k]}(2^r) \notin C_r$. -/
theorem two_pow_orbit_avoids_terminalCut {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ¬ InTerminalCut r (T₁^[k] (2 ^ r)) := by
  rintro ⟨hgt2, hreach_k, htau_k⟩
  by_cases hk : k < r - 1
  · rw [iterate_two_pow_sub (by omega)] at htau_k
    have h1 : 1 ≤ r - k := by omega
    have htau_pow := (tauOneTwo_two_pow h1).2
    omega
  · have hdecomp : k = (k - (r - 1)) + (r - 1) := by omega
    have hin : InOneTwo (T₁^[k] (2 ^ r)) := by
      rw [hdecomp, Function.iterate_add_apply]
      have hbase : InOneTwo (T₁^[r - 1] (2 ^ r)) := by
        rw [iterate_two_pow_sub (by omega), show r - (r - 1) = 1 by omega, pow_one]
        exact Or.inr rfl
      exact inOneTwo_iterate hbase (k - (r - 1))
    rcases hin with h1 | h2 <;> omega

/-- **Boundary Failure of `W1982` Eq. (1) at $n = 2^r$ (`1 ≠ 0 + 0`):**
For every $r \ge 1$ and every subset $E \subseteq C_r$, `W1982` Eq. (1) **fails** at $n = 2^r$
both at finite deadline $t = r$ and at $t = \infty$:
$\mathbf{1}_{\tau(2^r) \le r} = 1$, whereas $g^E_0(2^r) = 0$ and $g^{C_r \setminus E}_0(2^r) = 0$. -/
theorem w1982_eq1_fails_at_two_pow {r : ℕ} (hr : 1 ≤ r) {E : Set ℕ}
    (hE : E ⊆ {z | InTerminalCut r z}) :
    indOneTwoWithin r (2 ^ r) = 1 ∧
      gHitWithin E (r - r) (2 ^ r) = 0 ∧
      gHitWithin ({z | InTerminalCut r z} \ E) (r - r) (2 ^ r) = 0 ∧
      indOneTwoWithin r (2 ^ r) ≠
        gHitWithin E (r - r) (2 ^ r) + gHitWithin ({z | InTerminalCut r z} \ E) (r - r) (2 ^ r) ∧
      indOneTwoEventually (2 ^ r) = 1 ∧
      gHitEventually E (2 ^ r) = 0 ∧
      gHitEventually ({z | InTerminalCut r z} \ E) (2 ^ r) = 0 ∧
      indOneTwoEventually (2 ^ r) ≠
        gHitEventually E (2 ^ r) + gHitEventually ({z | InTerminalCut r z} \ E) (2 ^ r) := by
  classical
  obtain ⟨hreach, htau⟩ := tauOneTwo_two_pow hr
  have hlhs_fin : indOneTwoWithin r (2 ^ r) = 1 := by
    unfold indOneTwoWithin
    rw [if_pos ⟨hreach, by omega⟩]
  have hlhs_inf : indOneTwoEventually (2 ^ r) = 1 := by
    unfold indOneTwoEventually
    rw [if_pos hreach]
  have hno_E_inf : ¬ HitsTargetEventually E (2 ^ r) := by
    rintro ⟨k, hk⟩
    exact two_pow_orbit_avoids_terminalCut hr k (hE hk)
  have hno_Ec_inf : ¬ HitsTargetEventually ({z | InTerminalCut r z} \ E) (2 ^ r) := by
    rintro ⟨k, hk⟩
    exact two_pow_orbit_avoids_terminalCut hr k hk.1
  have hno_E_fin : ¬ HitsTargetWithin E (r - r) (2 ^ r) := by
    rintro ⟨k, _, hk⟩
    exact hno_E_inf ⟨k, hk⟩
  have hno_Ec_fin : ¬ HitsTargetWithin ({z | InTerminalCut r z} \ E) (r - r) (2 ^ r) := by
    rintro ⟨k, _, hk⟩
    exact hno_Ec_inf ⟨k, hk⟩
  have hgE_fin : gHitWithin E (r - r) (2 ^ r) = 0 := by
    unfold gHitWithin; rw [if_neg hno_E_fin]
  have hgEc_fin : gHitWithin ({z | InTerminalCut r z} \ E) (r - r) (2 ^ r) = 0 := by
    unfold gHitWithin; rw [if_neg hno_Ec_fin]
  have hgE_inf : gHitEventually E (2 ^ r) = 0 := by
    unfold gHitEventually; rw [if_neg hno_E_inf]
  have hgEc_inf : gHitEventually ({z | InTerminalCut r z} \ E) (2 ^ r) = 0 := by
    unfold gHitEventually; rw [if_neg hno_Ec_inf]
  refine ⟨hlhs_fin, hgE_fin, hgEc_fin, by omega, hlhs_inf, hgE_inf, hgEc_inf, by omega⟩

/-! ### Orbit-Cut Characterization & Sharp Sufficiency of $n > 2^r$ for `W1982` Eq. (1) -/

/-- **Exact Orbit-Cut Characterization (`T₁^[k] n ∈ C_r ↔ ReachesOneTwo n ∧ k + r = τ(n)`):**
For every $r \ge 1$ and every $n, k \in \mathbb{N}$, the $k$-th iterate of $n$ lies in $C_r$ if
and only if $n$ reaches $\{1, 2\}$ and $k + r = \tau_{\{1,2\}}(n)$. -/
theorem iterate_mem_terminalCut_iff {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    InTerminalCut r (T₁^[k] n) ↔ ReachesOneTwo n ∧ k + r = tauOneTwo n := by
  constructor
  · rintro ⟨hgt2, hreach_k, htau_k⟩
    obtain ⟨hiff, hshift⟩ := reachesOneTwo_and_tau_shift_of_two_lt hgt2
    have hr_n : ReachesOneTwo n := hiff.mpr hreach_k
    have htau_n := hshift hr_n
    exact ⟨hr_n, by omega⟩
  · rintro ⟨hr_n, hkr⟩
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      rcases hr_n with ⟨t, ht⟩
      rw [iterate_T₁_zero_eq] at ht
      rcases ht with h1 | h2 <;> omega
    obtain ⟨_, hmin⟩ := tauOneTwo_spec hr_n
    have hk_lt : k < tauOneTwo n := by omega
    have hnot12 : ¬ InOneTwo (T₁^[k] n) := hmin k hk_lt
    have hk_pos : 0 < T₁^[k] n := iterate_T₁_pos hn_pos k
    have hgt2 : 2 < T₁^[k] n := by
      by_contra hle2
      apply hnot12
      unfold InOneTwo
      omega
    obtain ⟨hiff, hshift⟩ := reachesOneTwo_and_tau_shift_of_two_lt hgt2
    have hreach_k : ReachesOneTwo (T₁^[k] n) := hiff.mp hr_n
    have htau_n := hshift hr_n
    exact ⟨hgt2, hreach_k, by omega⟩

/-- **Unique Visit to $C_r$:** No orbit ever visits $C_r$ at two distinct dates $k_1 \ne k_2$
(*"Later visits to the cycle do not return to $C_r$"*, `W1982` §1). -/
theorem terminalCut_visit_unique {r : ℕ} (hr : 1 ≤ r) {n k₁ k₂ : ℕ}
    (h1 : InTerminalCut r (T₁^[k₁] n)) (h2 : InTerminalCut r (T₁^[k₂] n)) :
    k₁ = k₂ := by
  have e1 := ((iterate_mem_terminalCut_iff hr n k₁).mp h1).2
  have e2 := ((iterate_mem_terminalCut_iff hr n k₂).mp h2).2
  omega

/-- Every converging start **$n > 2^r$** hits $C_r$ at the unique date $k = \tau(n) - r \ge 0$. -/
theorem unique_terminalCut_visit_of_two_pow_lt {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ^ r < n)
    (hreach : ReachesOneTwo n) :
    r ≤ tauOneTwo n ∧
      InTerminalCut r (T₁^[tauOneTwo n - r] n) ∧
      ∀ k, InTerminalCut r (T₁^[k] n) ↔ k = tauOneTwo n - r := by
  have hge : r ≤ tauOneTwo n := tau_ge_of_two_pow_lt hr hn hreach
  have hhit : InTerminalCut r (T₁^[tauOneTwo n - r] n) :=
    (iterate_mem_terminalCut_iff hr n (tauOneTwo n - r)).mpr ⟨hreach, by omega⟩
  refine ⟨hge, hhit, fun k => ?_⟩
  rw [iterate_mem_terminalCut_iff hr n k]
  constructor
  · rintro ⟨_, hkr⟩
    omega
  · rintro rfl
    exact ⟨hreach, by omega⟩

/-- **Sharp `W1982` §1 Eq. (1) for ALL $n > 2^r$ and ALL $t \ge r$ (Strengthening $n > 2^{r+1}$):**
For every $r \ge 1$, every subset $E \subseteq C_r$, every **$n > 2^r$** (including the entire
dyadic octave $2^r < n \le 2^{r+1}$), and every deadline $t \ge r$:
$$\mathbf{1}_{\tau(n) \le t} = g^E_{t - r}(n) + g^{C_r \setminus E}_{t - r}(n)$$
with disjoint terms $g^E_{t - r}(n) \cdot g^{C_r \setminus E}_{t - r}(n) = 0$. -/
theorem w1982_eq1_sharp_above_two_pow {r n t : ℕ} (hr : 1 ≤ r) (hn : 2 ^ r < n)
    (ht : r ≤ t) {E : Set ℕ} (hE : E ⊆ {z | InTerminalCut r z}) :
    gHitWithin E (t - r) n * gHitWithin ({z | InTerminalCut r z} \ E) (t - r) n = 0 ∧
      indOneTwoWithin t n =
        gHitWithin E (t - r) n + gHitWithin ({z | InTerminalCut r z} \ E) (t - r) n := by
  classical
  -- Disjointness holds unconditionally for all `n` by uniqueness of visit to `C_r`
  have hdisj : ¬ (HitsTargetWithin E (t - r) n ∧
      HitsTargetWithin ({z | InTerminalCut r z} \ E) (t - r) n) := by
    rintro ⟨⟨k₁, _, hk₁⟩, ⟨k₂, _, hk₂⟩⟩
    have heq : k₁ = k₂ := terminalCut_visit_unique hr (hE hk₁) hk₂.1
    subst heq
    exact hk₂.2 hk₁
  have hprod :
      gHitWithin E (t - r) n * gHitWithin ({z | InTerminalCut r z} \ E) (t - r) n = 0 := by
    unfold gHitWithin
    by_cases h1 : HitsTargetWithin E (t - r) n
    · have h2 : ¬ HitsTargetWithin ({z | InTerminalCut r z} \ E) (t - r) n :=
        fun h2 => hdisj ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  refine ⟨hprod, ?_⟩
  by_cases hlhs : ReachesOneTwo n ∧ tauOneTwo n ≤ t
  · obtain ⟨hreach, htau_le⟩ := hlhs
    obtain ⟨hge, hmem_Cr, _⟩ := unique_terminalCut_visit_of_two_pow_lt hr hn hreach
    have hk_le : tauOneTwo n - r ≤ t - r := by omega
    unfold indOneTwoWithin gHitWithin
    rw [if_pos ⟨hreach, htau_le⟩]
    by_cases hinE : T₁^[tauOneTwo n - r] n ∈ E
    · have hhitE : HitsTargetWithin E (t - r) n := ⟨tauOneTwo n - r, hk_le, hinE⟩
      have hmissEc : ¬ HitsTargetWithin ({z | InTerminalCut r z} \ E) (t - r) n :=
        fun h2 => hdisj ⟨hhitE, h2⟩
      simp [hhitE, hmissEc]
    · have hhitEc : HitsTargetWithin ({z | InTerminalCut r z} \ E) (t - r) n :=
        ⟨tauOneTwo n - r, hk_le, ⟨hmem_Cr, hinE⟩⟩
      have hmissE : ¬ HitsTargetWithin E (t - r) n :=
        fun h1 => hdisj ⟨h1, hhitEc⟩
      simp [hhitEc, hmissE]
  · have hnoE : ¬ HitsTargetWithin E (t - r) n := by
      rintro ⟨k, hk_le, hkE⟩
      obtain ⟨hreach, hkr⟩ := (iterate_mem_terminalCut_iff hr n k).mp (hE hkE)
      exact hlhs ⟨hreach, by omega⟩
    have hnoEc : ¬ HitsTargetWithin ({z | InTerminalCut r z} \ E) (t - r) n := by
      rintro ⟨k, hk_le, hkEc⟩
      obtain ⟨hreach, hkr⟩ := (iterate_mem_terminalCut_iff hr n k).mp hkEc.1
      exact hlhs ⟨hreach, by omega⟩
    unfold indOneTwoWithin gHitWithin
    simp [hlhs, hnoE, hnoEc]

/-- **Sharp `W1982` §1 Eq. (1) at $t = \infty$ for ALL $n > 2^r$:**
$$\mathbf{1}_{\tau(n) < \infty} = g^E_\infty(n) + g^{C_r \setminus E}_\infty(n)$$
with disjoint terms $g^E_\infty(n) \cdot g^{C_r \setminus E}_\infty(n) = 0$. -/
theorem w1982_eq1_infinity_sharp_above_two_pow {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ^ r < n)
    {E : Set ℕ} (hE : E ⊆ {z | InTerminalCut r z}) :
    gHitEventually E n * gHitEventually ({z | InTerminalCut r z} \ E) n = 0 ∧
      indOneTwoEventually n =
        gHitEventually E n + gHitEventually ({z | InTerminalCut r z} \ E) n := by
  classical
  have hdisj : ¬ (HitsTargetEventually E n ∧
      HitsTargetEventually ({z | InTerminalCut r z} \ E) n) := by
    rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    have heq : k₁ = k₂ := terminalCut_visit_unique hr (hE hk₁) hk₂.1
    subst heq
    exact hk₂.2 hk₁
  have hprod : gHitEventually E n * gHitEventually ({z | InTerminalCut r z} \ E) n = 0 := by
    unfold gHitEventually
    by_cases h1 : HitsTargetEventually E n
    · have h2 : ¬ HitsTargetEventually ({z | InTerminalCut r z} \ E) n :=
        fun h2 => hdisj ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  refine ⟨hprod, ?_⟩
  by_cases hreach : ReachesOneTwo n
  · obtain ⟨_, hmem_Cr, _⟩ := unique_terminalCut_visit_of_two_pow_lt hr hn hreach
    unfold indOneTwoEventually gHitEventually
    rw [if_pos hreach]
    by_cases hinE : T₁^[tauOneTwo n - r] n ∈ E
    · have hhitE : HitsTargetEventually E n := ⟨tauOneTwo n - r, hinE⟩
      have hmissEc : ¬ HitsTargetEventually ({z | InTerminalCut r z} \ E) n :=
        fun h2 => hdisj ⟨hhitE, h2⟩
      simp [hhitE, hmissEc]
    · have hhitEc : HitsTargetEventually ({z | InTerminalCut r z} \ E) n :=
        ⟨tauOneTwo n - r, ⟨hmem_Cr, hinE⟩⟩
      have hmissE : ¬ HitsTargetEventually E n :=
        fun h1 => hdisj ⟨h1, hhitEc⟩
      simp [hhitEc, hmissE]
  · have hnoE : ¬ HitsTargetEventually E n := by
      rintro ⟨k, hkE⟩
      exact hreach ((iterate_mem_terminalCut_iff hr n k).mp (hE hkE)).1
    have hnoEc : ¬ HitsTargetEventually ({z | InTerminalCut r z} \ E) n := by
      rintro ⟨k, hkEc⟩
      exact hreach ((iterate_mem_terminalCut_iff hr n k).mp hkEc.1).1
    unfold indOneTwoEventually gHitEventually
    simp [hreach, hnoE, hnoEc]

/-- **Necessary-and-Sufficient Lower Threshold Characterization for `W1982` Eq. (1):**
For every $r \ge 1$ and every candidate threshold $N_0 \in \mathbb{N}$, `W1982` Eq. (1) holds for
all $n > N_0$, all $t \ge r$, and all $E \subseteq C_r$ **if and only if** $2^r \le N_0$. -/
theorem w1982_sharp_threshold_iff {r N₀ : ℕ} (hr : 1 ≤ r) :
    (∀ n > N₀, ∀ t ≥ r, ∀ E ⊆ {z | InTerminalCut r z},
      indOneTwoWithin t n =
        gHitWithin E (t - r) n + gHitWithin ({z | InTerminalCut r z} \ E) (t - r) n) ↔
      2 ^ r ≤ N₀ := by
  constructor
  · intro hall
    by_contra hlt
    have hn : 2 ^ r > N₀ := by omega
    have hsub : (∅ : Set ℕ) ⊆ {z | InTerminalCut r z} := Set.empty_subset _
    have heq := hall (2 ^ r) hn r le_rfl ∅ hsub
    have hfail := (w1982_eq1_fails_at_two_pow hr hsub).2.2.2.1
    exact hfail heq
  · intro hge n hn t ht E hE
    exact (w1982_eq1_sharp_above_two_pow hr (lt_of_le_of_lt hge hn) ht hE).2

/-! ### Bonus `W1982` Structural Theorems: Explicit Cuts $C_1, C_2, C_3$, Odd Roots $v_{6m+3}$, & Quartet Variation -/

private def checkTauCut : ℕ → ℕ → Bool
  | 0, z => decide (z = 1 ∨ z = 2)
  | t + 1, z => decide (2 < z) && checkTauCut t (T₁ z)

private lemma checkTauCut_iff :
    ∀ t z, checkTauCut t z = true ↔
      (InOneTwo (T₁^[t] z) ∧ ∀ i < t, ¬ InOneTwo (T₁^[i] z)) := by
  intro t
  induction t with
  | zero =>
    intro z
    simp only [checkTauCut, decide_eq_true_eq, Function.iterate_zero_apply, InOneTwo]
    exact ⟨fun h => ⟨h, fun _ hi => by omega⟩, fun h => h.1⟩
  | succ t ih =>
    intro z
    simp only [checkTauCut, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hgt2, hhit, hmin⟩
      refine ⟨by rwa [Function.iterate_succ_apply], fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [Function.iterate_zero_apply, InOneTwo]
        omega
      | succ i' =>
        rw [Function.iterate_succ_apply]
        exact hmin i' (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hhit, hmin⟩
      have hz_pos : 0 < z := by
        by_contra hz0
        have h0 : z = 0 := by omega
        subst h0
        rw [iterate_T₁_zero_eq] at hhit
        rcases hhit with h1 | h2 <;> omega
      have h0 : ¬ InOneTwo z := hmin 0 (Nat.zero_lt_succ t)
      have hgt2 : 2 < z := by
        unfold InOneTwo at h0
        omega
      refine ⟨hgt2, by rwa [Function.iterate_succ_apply] at hhit, fun i' hi' => ?_⟩
      have := hmin (i' + 1) (Nat.succ_lt_succ hi')
      rwa [Function.iterate_succ_apply] at this

private lemma inTerminalCut_iff_check (r z : ℕ) :
    InTerminalCut r z ↔ (decide (2 < z) && checkTauCut r z) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkTauCut_iff]
  constructor
  · rintro ⟨hgt2, hreach, rfl⟩
    exact ⟨hgt2, tauOneTwo_spec hreach⟩
  · rintro ⟨hgt2, hhit, hmin⟩
    have hreach : ReachesOneTwo z := ⟨r, hhit⟩
    exact ⟨hgt2, hreach, (tauOneTwo_eq_iff hreach).mpr ⟨hhit, hmin⟩⟩

/-- **Exact Enumeration of `W1982` §1 Terminal Cuts $C_1 = \{4\}$, $C_2 = \{8\}$, $C_3 = \{5, 16\}$
(`decide +kernel` + Downward Halving Bound):** -/
theorem terminalCut_one_two_three (z : ℕ) :
    (InTerminalCut 1 z ↔ z = 4) ∧
      (InTerminalCut 2 z ↔ z = 8) ∧
      (InTerminalCut 3 z ↔ z = 5 ∨ z = 16) := by
  have hc1 : ∀ x ∈ Finset.Icc 3 4, ((decide (2 < x) && checkTauCut 1 x) = true ↔ x = 4) := by
    decide +kernel
  have hc2 : ∀ x ∈ Finset.Icc 3 8, ((decide (2 < x) && checkTauCut 2 x) = true ↔ x = 8) := by
    decide +kernel
  have hc3 : ∀ x ∈ Finset.Icc 3 16,
      ((decide (2 < x) && checkTauCut 3 x) = true ↔ x = 5 ∨ x = 16) := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hz
      obtain ⟨h3, h4⟩ := terminalCut_bounds hz
      exact (hc1 z (Finset.mem_Icc.mpr ⟨h3, h4⟩)).mp ((inTerminalCut_iff_check 1 z).mp hz)
    · rintro rfl
      exact (inTerminalCut_iff_check 1 4).mpr (by decide +kernel)
  · constructor
    · intro hz
      obtain ⟨h3, h8⟩ := terminalCut_bounds hz
      exact (hc2 z (Finset.mem_Icc.mpr ⟨h3, h8⟩)).mp ((inTerminalCut_iff_check 2 z).mp hz)
    · rintro rfl
      exact (inTerminalCut_iff_check 2 8).mpr (by decide +kernel)
  · constructor
    · intro hz
      obtain ⟨h3, h16⟩ := terminalCut_bounds hz
      exact (hc3 z (Finset.mem_Icc.mpr ⟨h3, h16⟩)).mp ((inTerminalCut_iff_check 3 z).mp hz)
    · rintro (rfl | rfl)
      · exact (inTerminalCut_iff_check 3 5).mpr (by decide +kernel)
      · exact (inTerminalCut_iff_check 3 16).mpr (by decide +kernel)

/-- **`W1982` §5 Infinite Family of Coprime-to-3 Odd Cut Roots $v_{6m+3} = (2^{6m+4} - 1) / 3 \in C_{6m+3}$:**
For every $m \ge 0$ and $r = 6m + 3$ ($r \in \{3, 9, 15, 21, 27, \dots\}$):
$2^{r+1} \equiv 7 \pmod 9$, $v_r = (2^{r+1} - 1)/3 \equiv 2 \pmod 3$ (coprime to $3$),
$T_1(v_r) = 2^r$, and $v_r \in C_r$. -/
theorem w1982_odd_root_in_terminalCut (m : ℕ) :
    let r := 6 * m + 3
    let v := (2 ^ (r + 1) - 1) / 3
    2 ^ (r + 1) % 9 = 7 ∧
      3 * v + 1 = 2 ^ (r + 1) ∧
      v % 3 = 2 ∧
      T₁ v = 2 ^ r ∧
      InTerminalCut r v := by
  intro r v
  have hmod9 : 2 ^ (r + 1) % 9 = 7 := by
    dsimp only [r]
    induction m with
    | zero => decide
    | succ m ih =>
      have hexp : 6 * (m + 1) + 3 + 1 = (6 * m + 3 + 1) + 6 := by omega
      rw [hexp, pow_add, Nat.mul_mod, ih]
      decide
  have h3v : 3 * v + 1 = 2 ^ (r + 1) := by
    dsimp only [v]
    have hge1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    omega
  have hv_mod3 : v % 3 = 2 := by omega
  have hv_odd : v % 2 = 1 := by
    have hev : 2 ^ (r + 1) % 2 = 0 := by
      dsimp only [r]
      rw [pow_succ]
      omega
    omega
  have hTv : T₁ v = 2 ^ r := by
    unfold T₁
    rw [if_neg (by omega), h3v, pow_succ]
    omega
  have hv_gt2 : 2 < v := by
    have hge16 : 16 ≤ 2 ^ (r + 1) := by
      have : 2 ^ 4 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
      simpa using this
    omega
  have hv_cut : InTerminalCut r v := by
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    obtain ⟨hreach_2r, htau_2r⟩ := tauOneTwo_two_pow hr1
    have hgt2_Tv : 2 < T₁^[1] v := by
      rw [Function.iterate_one, hTv]
      have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
      omega
    obtain ⟨hiff, hshift⟩ := reachesOneTwo_and_tau_shift_of_two_lt hgt2_Tv
    rw [Function.iterate_one, hTv] at hiff hshift
    have hreach_v : ReachesOneTwo v := hiff.mpr hreach_2r
    have htau_v : tauOneTwo v = r := by
      rw [hshift hreach_v, htau_2r]
      omega
    exact ⟨hv_gt2, hreach_v, htau_v⟩
  exact ⟨hmod9, h3v, hv_mod3, hTv, hv_cut⟩

/-- **`W1982` §6 Disjoint-Color Two-Site Variation Identity (Eq. after line 185):**
For any two ternary color states $c_1, c_2 \in \{0, 1, 2\}$ ($0 =$ miss, $1 =$ color $+$,
$2 =$ color $-$), with $\Delta g^+ = \mathbf{1}_{c_1 = 1} - \mathbf{1}_{c_2 = 1}$,
$\Delta g^- = \mathbf{1}_{c_1 = 2} - \mathbf{1}_{c_2 = 2}$, and $\Delta g^0 = \Delta g^+ + \Delta g^-$:
$$\Delta g^+ \cdot \Delta g^- \le 0 \quad \text{and} \quad
  |\Delta g^0| = |\Delta g^+| + |\Delta g^-| - 2 \cdot \mathbf{1}_{\{c_1, c_2\} = \{1, 2\}}.$$ -/
theorem w1982_disjoint_color_variation (c₁ c₂ : Fin 3) :
    let dgPlus : ℤ := (if c₁.1 = 1 then 1 else 0) - (if c₂.1 = 1 then 1 else 0)
    let dgMinus : ℤ := (if c₁.1 = 2 then 1 else 0) - (if c₂.1 = 2 then 1 else 0)
    let dgFull : ℤ := dgPlus + dgMinus
    let cross : ℤ := if (c₁.1 = 1 ∧ c₂.1 = 2) ∨ (c₁.1 = 2 ∧ c₂.1 = 1) then 1 else 0
    dgPlus * dgMinus ≤ 0 ∧
      |dgFull| = |dgPlus| + |dgMinus| - 2 * cross ∧
      dgFull ^ 2 = dgPlus ^ 2 + dgMinus ^ 2 + 2 * dgPlus * dgMinus := by
  fin_cases c₁ <;> fin_cases c₂ <;> decide

end Collatz.SignMirrorBlockBreakdown
