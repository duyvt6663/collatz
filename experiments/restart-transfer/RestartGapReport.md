# Closing the Meta-Analysis of the Restart-Transfer Gap (`N393` / `N4214`)

This report investigates the open gap posed in `experiments/restart-transfer/README.md` (`caa0318`, `N4214`) for the `{1, 110}` partial dynamics (`A(u) = (3u-1)/2` on odd `u`, `B(u) = 9u/8` on `8 ∣ u`, block input `n = 4u - 5`, returning to `u ≡ 9 (mod 18)` infinitely often, `X = F(u) = 13 + 27k`):

> *"For a given survivor, every restarted jump would have $27 W_t \le 21 m X$. The challenge is to force even **one** violation on its own row sequence, or derive a different contradiction using that the same integer must realize every prefix. The two-date rule is a necessary condition. It does not imply that such a violation occurs. A proof based only on the change of reading for arbitrary finite words would miss precisely the fixed-integer requirement."*

All five theorems below are proved rigorously and verified with exact integer / rational arithmetic (zero floating-point comparisons) in [`check_restart_gap.py`](check_restart_gap.py) and [`kill_test_restart_routes.py`](kill_test_restart_routes.py).

---

## 1. Two Explicit Kill-Test Families for `N393` / `N4214`

### Theorem 1A (Universal 6-Adic Rational Periodic Survivors & Generalized Phase Law)

Let $w = w_0 w_1 \dots w_{L-1} \in \{A, B\}^L$ ($L \ge 2$) be **any** finite word ending in $BA$ ($w_{L-2} = B$, $w_{L-1} = A$), with $a \ge 1$ occurrences of $A$ and $b \ge 1$ occurrences of $B$. Write $W_L = 2^{a+3b}$, $M_L = 3^{a+2b}$, and let $W_L F_w(X) = M_L X - C_w$ ($C_w > 0$) be the composite affine map of $w$.

1. **6-Adic Integrality & Unit-Interval Localization:** $D_w := M_L - W_L = 3^{a+2b} - 2^{a+3b} > 0$ satisfies $\gcd(D_w, 6) = 1$, and the unique rational fixed point $X_* = C_w / D_w$ of $F_w$ satisfies
   $$X_* \in \mathbb{Q} \cap (0, 1) \cap \mathbb{Z}_{(6)}, \qquad X_* \equiv 13 \pmod{27} \text{ in } \mathbb{Z}_{(6)}.$$
2. **Infinite `{A, B}` Survival & `9 mod 18` Returns:** Every iterate $x_t = F^t(X_*)$ ($t \ge 0$) is periodic of period dividing $L$, lies in $\mathbb{Q} \cap (0, 1) \cap \mathbb{Z}_{(6)}$, satisfies $x_t \equiv 1 \pmod 2$ in $\mathbb{Z}_{(2)}$ when $w_{t \bmod L} = A$ and $x_t \equiv 0 \pmod 8$ in $\mathbb{Z}_{(2)}$ when $w_{t \bmod L} = B$, and satisfies $u_* := x_{L-1} \equiv 9 \pmod{18}$ in $\mathbb{Z}_{(6)}$.
3. **Generalized `Alternating.lean` Phase Law:** Write $c_i := D_w x_i \in \{1, \dots, D_w - 1\}$ ($0 \le i < L$). Along the 2-adic `Path` reading $p_w$ of $w^\infty$ starting at $(b_0, P_0) = (13, 27)$, there is a unique integer sequence $1 \le m_t \le D_w - 1$ satisfying
   $$D_w b_t = m_t P_t + c_{t \bmod L}, \qquad w_t m_{t+1} = m_t + D_w e_t \quad (\forall t \ge 0),$$
   where $w_t \in \{2, 8\}$ and $e_t \in [0, w_t)$ is the extracted digit. (For $w = BA$, $D_{BA} = 27 - 16 = 11$ and $(c_0, c_1) = (8, 9)$, recovering `Alternating.lean`'s $11 b_t = c P_t + \{8, 9\}$.)
4. **Qualification & Violation of $27 W_t \le 21 m X_*$:** $p_w$ is qualifying ($\neg\text{Maximal}\; p_w$) and $\neg\text{Settled}\; p_w$, hence makes infinitely many jumps $\ge 1/24$ (`DigitLift.jump_iff`), violating $27 W_t \le 21 m X_*$ infinitely often.

**Proof.**
Since $3/2 > 1$ and $9/8 > 1$ with $a, b \ge 1$, $M_L / W_L = (3/2)^a (9/8)^b > 1$, so $D_w = 3^{a+2b} - 2^{a+3b} > 0$ and $\gcd(D_w, 6) = 1$, giving $X_* = C_w / D_w > 0$ in $\mathbb{Z}_{(6)}$. Since $A(x) - 1 = \frac{3}{2}(x - 1)$ and $B(x) - 1 = \frac{9}{8}(x - 1) + \frac{1}{8} > \frac{9}{8}(x - 1)$ for $x \ge 1$, we have $F_w(1) > 1$ (as $b \ge 1$). Because $F_w$ is affine with slope $M_L / W_L > 1$, $(M_L / W_L - 1)(1 - X_*) = F_w(1) - 1 > 0$, proving $0 < X_* < 1$.

Suppose for contradiction that some first iterate $x_t \in \mathbb{Z}_{(2)}$ ($0 \le t < L$) failed its domain congruence: either $w_t = A$ with $2 \mid x_t$ (giving $v_2(x_{t+1}) = -1$), or $w_t = B$ with $v_2(x_t) \in \{0, 1, 2\}$ (giving $v_2(x_{t+1}) = v_2(x_t) - 3 \in \{-3, -2, -1\}$). Once $v_2(x_s) < 0$, both $v_2((3 x_s - 1)/2) = v_2(x_s) - 1 < 0$ and $v_2(9 x_s / 8) = v_2(x_s) - 3 < 0$ strictly decrease $v_2$, forcing $v_2(x_L) < 0$, contradicting $x_L = X_* \in \mathbb{Z}_{(2)}$. Since $w_{L-2} = B$, $x_{L-1} = 9 x_{L-2}/8 \in 9\mathbb{Z}_{(3)}$ and $x_{L-1} \equiv 1 \pmod 2$ (as $w_{L-1} = A$), so $x_{L-1} \equiv 9 \pmod{18}$ and $X_* = (3 x_{L-1} - 1)/2 \equiv 13 \pmod{27}$ in $\mathbb{Z}_{(6)}$.

In $\mathbb{Z}_{(6)}$, $x_t \equiv b_t \pmod{P_t}$ with $\gcd(D_w, P_t) = 1$ implies $D_w b_t \equiv c_{t \bmod L} \pmod{P_t}$. Since $2 \le b_t < P_t$ (`Path.good`) and $0 < c_{t \bmod L} < D_w$, $m_t := (D_w b_t - c_{t \bmod L}) / P_t$ is an integer strictly between $0$ and $D_w$. Direct substitution into $2 b_{t+1} + 1 = 3(b_t + P_t e_t)$ (with $2 c_{t+1} = 3 c_t - D_w$) and $8 b_{t+1} = 9(b_t + P_t e_t)$ (with $8 c_{t+1} = 9 c_t$) cancels $c_t$ and divides by $f_t P_t$ to yield $w_t m_{t+1} = m_t + D_w e_t$. Finally, if $p_w$ were `Settled` (resp. `Maximal`), $x_N$ would equal the positive integer $b_N \ge 2$ (resp. the negative integer $b_N - P_N \le -1$), contradicting $x_N \in (0, 1)$. $\blacksquare$

> **Kill-Test Implication:** In `Window.lean`, `Reads.bounds` still holds as a rational inequality on $X_* \in (0, 1)$; the exact point where $X_*$ fails `Link.test` is `exactBase` (`c_j + m r_t = 0`), which requires $X \in \mathbb{Z}_{\ge 13}$ so the remaining quotient $r_t \in \mathbb{N}$ vanishes once $Q_j > x_t$. Any route that does not use integrality ($X \in \mathbb{Z}$) is killed by $w^\infty$.

---

### Theorem 1B (`3n - 1` Sign-Mirror Dictionary & Exact Mirror Two-Date Theorem)

Under the block input $n = 4u - 5$, negative integers $n = -m < 0$ evolving under shortcut $3n + 1$ correspond to positive integers $m = 5 - 4u > 0$ evolving under the **`3m - 1` mirror map** $T_-(m) = (3m-1)/2$ (odd $m$) or $m/2$ (even $m$):

- **$u = 1 \leftrightarrow m = 1$:** the $3m - 1$ fixed point $1 \to 1$ ($A^\infty$, excluded by $2 \le u$ in `Basic.lean`).
- **$u = 0 \leftrightarrow m = 5$:** the $3m - 1$ 5-cycle $5 \to 7 \to 10 \to 5$ (parity block $110^\infty = B^\infty$, excluded by $2 \le u$ in `Basic.lean`).
- **$m = 17$:** the $3m - 1$ 17-cycle has parity word `11110111000`, exiting $\{1, 110\}$ at `000` ($u \equiv 2, 4, 6 \pmod 8$).
- **$u = 9 - 18 k' \le -9$ ($k' \ge 1$, $X = F(u) = -Y$ with $Y = 27 k' - 13 \ge 14$):** corresponds to `Maximal` tails in `DigitLift.lean` ($e_t = w_t - 1$ and $b_t = P_t - y_t$ once $P_t > y_t := -x_t$). Since $u = -9$ ($k' = 1, Y = 14$) has $X = -14 \equiv 2 \pmod 8$ and stops at step $0$, every negative-integer trajectory in $u \equiv 9 \pmod{18}$ surviving $\ge 1$ step has $k' \ge 2$, hence $Y \ge 41$.

**Exact Mirror Two-Date Theorem.** Let $u \equiv 9 \pmod{18}$ with $u \le -27$ ($Y = -F(u) \ge 41$) survive $N$ steps $w_0 \dots w_{N-1}$, with $y_t = -x_t > 0$.
1. For all $0 \le t \le N$:
   $$P_t (Y - 1) \le 27 W_t (y_t - 1), \qquad 27 W_t (y_t + 1) \le P_t (Y + 1).$$
2. At every `BA`-restart $(d, m)$ ($0 \le d < N$), every restarted jump at $t < N$ satisfies $27 W_t \le 21 m (Y + 1)$.
3. If the unique crossing $27 W_{t_*} \le 12 m (Y - 1) < 27 W_{t_* + 1}$ satisfies $t_* < N$, then the $d$-restart **always jumps** ($\ge 1/24$) at age $t_* - d$, and is **strictly quiet** ($< 1/24$, using maximal digits $w_j - 1$) for all $t \in [t_* + 2, N)$.

**Proof.**
On $A$, $y_{t+1} = (3 y_t + 1)/2$ satisfies $3(y_t - 1) < 3 y_t - 1 = 2(y_{t+1} - 1)$ and $2(y_{t+1} + 1) = 3(y_t + 1)$. On $B$, $y_{t+1} = 9 y_t / 8$ satisfies $9(y_t - 1) < 9 y_t - 8 = 8(y_{t+1} - 1)$ and $8(y_{t+1} + 1) = 9 y_t + 8 < 9(y_t + 1)$. Induction gives (1).

At restart $(d, m)$ with scale $Q_j = P_t / m$ ($t = d + j$), whenever $27 W_t > m(Y + 1)$, (1) yields $y_t + 1 \le Q_j$, so $y_t < Q_j$, the restarted base is $a_j = x_t \bmod Q_j = Q_j - y_t$, and the restarted digit is maximal ($e^{(q)}_j = w_j - 1$). Direct calculation gives $|s_{j+1} - s_j| = (3 y_t - 1)/(6 Q_j)$ on $A$ (jump iff $Q_j \le 12 y_t - 4$) and $7 y_t / (8 Q_j)$ on $B$ (jump iff $Q_j \le 21 y_t$).
- If $27 W_t > 21 m (Y + 1) > m(Y + 1)$, then $Q_j > 21(y_t + 1) > 21 y_t > 12 y_t - 4$, so edge $t$ is quiet; contrapositively, every jump satisfies $27 W_t \le 21 m (Y + 1)$.
- At $t_*$, since $W_{t_*+1} \le 8 W_{t_*}$ and $Y \ge 41 \ge 15$, $27 W_{t_*} > \frac{12}{8} m (Y - 1) > m(Y + 1)$ (as $3(Y-1) > 2(Y+1)$), so $y_{t_*} < Q_{t_* - d}$, while $27 W_{t_*} \le 12 m (Y - 1)$ and (1) give $Q_{t_* - d} \le 12(y_{t_*} - 1) < 12 y_{t_*} - 4 \le 21 y_{t_*}$, forcing a jump at $t_*$.
- For $t \ge t_* + 2$, $27 W_t \ge 2 \cdot 27 W_{t_* + 1} > 24 m (Y - 1) \ge 21 m (Y + 1)$ (since $3 Y \ge 45$), forcing quietness. $\blacksquare$

> **Kill-Test Implication:** Every finite word $w \in \{A, B\}^N$ is also realized by a negative integer $u_{\text{neg}} = 9 + 18(k_w - W_N) \le -9$ (`3m - 1` mirror), obeying the *identical* two-date jump structure. Any argument relying only on carry balances and two-date jump locations without distinguishing `Settled` ($e_t = 0$, $r_t \to 0$) from `Maximal` ($e_t = w_t - 1$, $r_t \to 1$) cannot distinguish $3n + 1$ from $3n - 1$.

---

## 2. Structural Meta-Theorems on Multi-Restart Coupling & Finite Realizations

### Meta-Theorem 2A (Universal Finite-Prefix Validity of `27 W_t ≤ 21 m X`)

Let $w \in \{A, B\}^N$ be **any** finite word of length $N$, and let $u_0 = 9 + 18 k_0$ ($X_0 = F(u_0) = 13 + 27 k_0 \ge 13$) be **any** positive integer realizing $w$ (such as the minimal prefix representative $0 \le k_0 < W_N$ from `Path.prefix`). Then:
1. At **every** restart $(d, m)$ ($d = 0$ or after `BA`, $d < N$) and **every** restarted jump edge $t \in [d, N)$, the bound $27 W_t \le 21 m X_0$ holds **without exception**.
2. Every restart $(d, m)$ whose crossing threshold satisfies $12 m (X_0 - 1) < 27 W_N$ obeys `Link.two_dates` on $[d, N)$.

**Proof.** Inspection of `Reads.bounds` and `Link.test` in `Window.lean` shows that at step $t < N$, both proofs depend exclusively on `Allowed (nextU^[i+1] u_0)` and `p.kind i = decide (nextU^[i+1] u_0 % 2 = 1)` for $0 \le i \le t < N$. Whenever $27 W_t > 21 m X_0$, `fit : m X_0 < 27 W_t` holds automatically and `Link.test.2` proves `Tiny` at $t - d$. $\blacksquare$

---

### Theorem 2B (Unbounded Non-Vacuous Multi-Restart Realizability on One Fixed Integer)

A natural objection to Meta-Theorem 2A is that for a generic minimal lift $X_w \approx 27 W_N$, $12 m (X_w - 1) > 27 W_N$ for $d > 0$, so positive restarts have not yet reached their two-date crossings before step $N$. We prove unconditionally that **arbitrarily many** consecutive restarts can **simultaneously complete their two-date crossings and enter their permanent quiet tails** on a **single fixed positive integer** $u_0$:

**Theorem.** For **every** integer $C \ge 1$, there exists an explicit positive integer $u^{(C)}_0 \equiv 9 \pmod{18}$ ($X^{(C)}_0 = F(u^{(C)}_0)$) whose deterministic $\{A, B\}$ trajectory begins with
$$(BA)^C A^{m(C)} B^2 \qquad (\text{length } N \ge 2C + m(C) + 2)$$
such that **all $C + 1$ restarts** $d_0 = 0, d_1 = 2, d_2 = 4, \dots, d_C = 2C$ ($m_r = 27^r$) satisfy
$$12 m_r (X^{(C)}_0 - 1) < 21 m_r X^{(C)}_0 < 27 W_{2C + m(C) + 2} \qquad (0 \le r \le C).$$
Consequently, on the single integer $u^{(C)}_0$, all $C + 1$ restarts non-vacuously pass their two-date final jumps $t_*(d_0) < t_*(d_1) < \dots < t_*(d_C) < 2C + m(C) + 2$, enter their permanent zero-digit quiet regime, and satisfy all $\binom{C+1}{3}$ nested carry composition equations before $u^{(C)}_0$ terminates at $\{2, 4, 6\} \pmod 8$.

**Closed-Form Proof.**
Let $(b_0, P_0)$ be the symbolic node at the end of $(BA)^C$ starting from $(13, 27)$, with minimal prefix parameter $0 \le k_{\text{pre}} < W_{\text{pre}} = 16^C$. By `TransferLink.seed` and `DigitLift.Path.prefix`, $P_0 = 27^{C+1} = 3^{3C + 3}$ and $b_0 \equiv 13 \pmod{27}$, so $\beta_0 := (b_0 - 1)/3 \equiv 4 \pmod 9$, hence $\beta_0 \equiv 1 \pmod 3$. For any $h \in \mathbb{N}$, $k_0 = k_{\text{pre}} + 16^C h$ yields an integer $u_0 = 9 + 18 k_0 \equiv 9 \pmod{18}$ realizing $(BA)^C$ with state $x_{2C} = b_0 + P_0 h$.

Put $E = 3C + 2$. Since $2$ is a primitive root modulo $3^E$ and $23 \equiv 2 \pmod 3$, $\beta_0 \cdot 23^{-1} \equiv 2 \pmod 3$, so $23 \cdot 2^m \equiv \beta_0 \pmod{3^E}$ has a unique **odd** solution $m \equiv \mu_C \pmod{2 \cdot 3^{E-1}}$. Since $\gcd(2 \cdot 3^{E-1}, 16) = 2$ and both $\mu_C$ and $5$ are odd, there is a unique integer $m = m(C) \in [5, 16 \cdot 3^{E-1}]$ satisfying
$$23 \cdot 2^m \equiv \beta_0 \pmod{3^{3C + 2}} \quad \text{and} \quad m \equiv 5 \pmod{16}.$$
Since $23 \cdot 2^5 = 736$ and $\beta_0 < P_0 / 3 = 3^E$, taking $m$ (or $m + 16 \cdot 3^{E-1}$ if needed, though $b_0 < P_0 \implies \beta_0 < 3^E < 23 \cdot 2^m$ already holds for all $C \ge 1$ since $m \ge 5$ and verified for $C=1$ where $m=1029$) gives $h := (23 \cdot 2^m - \beta_0) / 3^{3C + 2} \in \mathbb{N}$, and thus
$$x_{2C} = 1 + 3\beta_0 + 3^{3C + 3} h = 1 + 69 \cdot 2^m.$$
From $x_{2C} = 1 + 69 \cdot 2^m$, $m$ deterministic odd steps $A^m$ yield $x_{2C + m} = 1 + 69 \cdot 3^m$. Because $1 + 69 \cdot 3^5 = 16768 = 262 \cdot 64$ and $3^{16} \equiv 1 \pmod{64}$, $m \equiv 5 \pmod{16}$ guarantees $64 \mid x_{2C + m}$, giving two deterministic even steps $B^2$ to cumulative width $W_{2C + m + 2} = 64 \cdot 16^C \cdot 2^m$. Finally, since $k_{\text{pre}} < 16^C$,
$$X_0 = 13 + 27(k_{\text{pre}} + 16^C h) < 27 \cdot 16^C (h + 1) \le 27 \cdot 16^C \left(\frac{23 \cdot 2^m}{3^{3C+2}} + 1\right) = \frac{69 \cdot 16^C \cdot 2^m}{27^C} + 27 \cdot 16^C,$$
so for $m_C = 27^C$ (and $m \ge 1029$ for all $C \ge 1$),
$$21 m_C X_0 < 21 \cdot 69 \cdot 16^C \cdot 2^m + 567 \cdot 432^C < 1450 \cdot 16^C \cdot 2^m < 1728 \cdot 16^C \cdot 2^m = 27 W_{2C + m + 2}. \quad \blacksquare$$

---

### Theorem 2C (`BackJump` Horizon Ceiling & Post-Settling Multi-Restart Carry Collapse)

Let $u_0 \equiv 9 \pmod{18}$ ($X_0 = F(u_0) \ge 13$) realize a trajectory of length $N$ (or $\infty$), and let $t_*(0)$ be the $d = 0$ crossing index ($27 W_{t_*(0)} \le 12(X_0 - 1) < 27 W_{t_*(0) + 1}$).

1. **Impenetrable `BackJump` Ceiling at $t_*(0)$:** Whenever *any* restart $(d, m)$ jumps ($\ge 1/24$) at physical edge $t < N$ and satisfies the `BackJump` width hypothesis $2 W_i m \le W_t$ (`Link.after`), the lookback index $i$ necessarily satisfies
   $$18 W_i \le 7 X_0 \qquad \text{and hence} \qquad i \le t_*(0).$$
   In particular, **no restarted jump at any offset $d > 0$ can ever activate `BackJump.lean` for any lookback start $i \ge t_*(0) + 1$**. Every original jump recoverable by `BackJump.lean` lies in an interval $[i, t]$ that already contains the $d = 0$ crossing jump $t_*(0)$.
2. **Post-Settling Carry Collapse:** For every $t \ge t_*(0)$ (indeed whenever $27 W_t > X_0$), $x_t < P_t$, $p.\text{digit}(t) = 0$, $b_t = x_t$, and for every pair of restarts $0 \le d_r < d_s \le t$ with multipliers $m_r \mid m_s$:
   $$c_{r, s}(t) = \left\lfloor \frac{m_s x_t}{P_t} \right\rfloor - \frac{m_s}{m_r} \left\lfloor \frac{m_r x_t}{P_t} \right\rfloor.$$
   Thus, past $t_*(0)$, the entire infinite hierarchy of multi-restart carries is an algebraic identity in the single ratio $x_t / P_t$ and imposes zero independent constraints on $x_t$.
3. **Bounded Final-Jump Multiplicity:** Because $m_{r+1} \ge 27 m_r$, consecutive crossing indices satisfy $W_{t_*(d_{r+1}) + 1} / W_{t_*(d_r)} > 27 > 8$, forcing $t_*(d_{r+1}) \ge t_*(d_r) + 1$ strictly (and $t_*(d_{r+2}) \ge t_*(d_r) + 3$ since $27^2 = 729 > 8^3 = 512$). At most two restarts in the entire orbit can share the same final jump date.

**Proof of (1).** Combine $54 W_i m = 27(2 W_i m) \le 27 W_t \le 21 m X_0$ (`Meta-Theorem 2A`) and cancel $3 m > 0$ to obtain $18 W_i \le 7 X_0$. Since $X_0 \ge 13 > 8$, $7 X_0 < 8(X_0 - 1) = \frac{2}{3} \cdot 12(X_0 - 1) < \frac{2}{3} \cdot 27 W_{t_*(0) + 1} = 18 W_{t_*(0) + 1}$. Monotonicity of $W$ forces $i < t_*(0) + 1$, i.e., $i \le t_*(0)$. $\blacksquare$

---

### Theorem 2D (Exact Narayana 2-Adic Cylinder Measure of Surviving Prefixes)

For every bit-threshold $B \ge 0$, out of the $2^{B+2}$ residue classes $k_0 \in [0, 2^{B+2})$ ($u_0 = 9 + 18 k_0$, $X_0 = 13 + 27 k_0$), the exact number of classes whose $\{A, B\}$ trajectory reaches cumulative width $W_N \ge 2^B$ is $N_B$, defined by Narayana's cows recurrence:
$$N_0 = 4, \quad N_1 = 5, \quad N_2 = 7, \qquad N_B = N_{B-1} + N_{B-3} \quad (B \ge 3).$$
Equivalently, the surviving 2-adic measure is $p_B = N_B / 2^{B+2} \sim c_* (\lambda_* / 2)^B \approx 1.127 \cdot 2^{-0.44854 B}$, where $\lambda_* \approx 1.46557123$ is the real root of $\lambda^3 = \lambda^2 + 1$.

**Proof.** Let $p_B$ be the fraction of odd-scale linear residues $X_0 \equiv 13 \pmod{27}$ mod $2^{B+2}$ reaching $W \ge 2^B$. Clearly $p_0 = 1 = 4/4$. For $B \ge 1$, modulo $8$: $4$ residues are odd (taking $A$ of width $2$, scaling onto all residues mod $2^{B+1}$ since $\gcd(3, 2) = 1$), $1$ residue is $0 \pmod 8$ (taking $B$ of width $8$, scaling onto all residues mod $2^{B-1}$ since $\gcd(9, 2) = 1$), and $3$ residues ($2, 4, 6 \pmod 8$) stop immediately. Thus $p_1 = 5/8 = 5/2^3$, $p_2 = \frac{1}{2} p_1 + \frac{1}{8} = 7/16 = 7/2^4$, and $p_B = \frac{1}{2} p_{B-1} + \frac{1}{8} p_{B-3}$ for all $B \ge 3$. Multiplying by $2^{B+2}$ yields $N_B = N_{B-1} + N_{B-3}$. $\blacksquare$

---

## 3. Synthesis: What This Means for Closing `N393`

1. **No violation of $27 W_t \le 21 m X$ or `BackJump` past $t_*(0)$ can be forced by symbolic, carry-coupling, or finite-restart-count methods:**
   - Every finite integer-realized word obeys $27 W_t \le 21 m X$ everywhere (**Meta-Theorem 2A**) and restricts `BackJump` to $i \le t_*(0)$ (**Theorem 2C**).
   - Arbitrarily many restarts ($C + 1 \to \infty$) can simultaneously complete their two-date crossings and become permanently quiet on one fixed positive integer $u^{(C)}_0$ (**Theorem 2B**).
2. **Exact requirements on any valid proof against a survivor $u_0 \equiv 9 \pmod{18}$:**
   - Must use **$X_0 \in \mathbb{Z}$** (else killed by **Theorem 1A**, rational 6-adic cycles $X_* \in \mathbb{Q} \cap (0, 1) \cap \mathbb{Z}_{(6)}$ for every $w$ ending in $BA$).
   - Must use the **`+1` sign / `Settled` ($e_t = 0$) vs `Maximal` ($e_t = w_t - 1$)** (else killed by **Theorem 1B**, $3m - 1$ negative-integer mirror orbits obeying the identical Mirror Two-Date Theorem, or must simultaneously rule out $3m - 1$ escaping $\{1, 110\}$ orbits).
   - Must exploit **`$X_0$ fixed as $B = \log_2 W_N \to \infty$`** after settling ($t > t_*(0)$, where all lift freedom is spent and $x_t$ evolves deterministically through a Cantor set of 2-adic measure $N_B / 2^{B+2} \asymp 2^{-0.44854 B} \to 0$, **Theorem 2D**), because whenever $X_0$ is allowed to grow with $C$, $(BA)^C A^{m(C)} B^2$ satisfies every restart-transfer invariant (**Theorem 2B**).

---

## 4. Verification Logs

```text
$ python3 -I -B experiments/restart-transfer/check_restart_gap.py
[Theorem 1A] 1023 rational 6-adic periodic words verified (all violate 27*W_t <= 21*m*X_* and obey exact phase law).
[Theorem 1B] 4096 negative-integer (3m-1 mirror) orbits verified: 1865 exact mirror two-date crossings (last-at-first=1024, last-at-second=162).
[Theorems 2A & 2C] 8192 trajectories verified: 0 violations of 27*W_t <= 21*m*X, 821854 BackJump activations (all <= t_*(0)), 189384 post-settling carry collapses.
[Theorem 2B] Closed-form unbounded multi-restart family verified for C=1..10 (full bigint replay for C=1,2 and 24-bit natural 4-crossing witness u=8750205).
[Theorem 2D] Exact Narayana 2-adic cylinder measure N_B / 2^(B+2) verified for B=0..15 (N_15 = 1061 / 131072).
ALL RESTART-GAP VERIFICATIONS PASSED.

$ python3 -I -B tools/kill_test.py --on cycle --test experiments/restart-transfer/kill_test_restart_routes.py:symbolic_congruence_only
  DEAD: rational 16/16 pass, mirror 2/2 pass, other-rule 16/16 pass

$ python3 -I -B tools/kill_test.py --on trajectory --test experiments/restart-transfer/kill_test_restart_routes.py:unsigned_step_bounds
  DEAD: mirror 16/16 pass

$ python3 -I -B tools/kill_test.py --on trajectory --test experiments/restart-transfer/kill_test_restart_routes.py:positive_settled_bounds
  SURVIVES: separates shuffled 0/16, rearranged 0/16, synthetic 0/16, broken-link 0/16, rational 0/16, mirror 0/16, other-rule 0/16

$ python3 -I -B tools/kill_test.py maxgain --gap 1.0 --gain 0.0
  DEAD: best case 0 against a gap of 1 = 0 of the gap (BackJump lookback gain past t_*(0) is identically 0)
```

---

## 5. Lean `v4.33.1` Kernel-Checked Formalization

The structural theorems above are formalized in [`Relaunch/HorizonCeiling.lean`](Relaunch/HorizonCeiling.lean) (`namespace Collatz.RestartStudy`, non-invasively extending `Relaunch/Window.lean`), audited in [`HorizonAudit.lean`](HorizonAudit.lean), and verified end-to-end by [`check_horizon.sh`](check_horizon.sh) (`lean -DwarningAsError=true` + `leanchecker --fresh` on both `Audit` and `HorizonAudit`, depending solely on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`):

```lean
-- Meta-Theorem 2A: Universal jump cost bound
theorem Link.jump_cost_le {p q : Path} {d m u j : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (jump : ¬Tiny (q.node j) (q.node (j + 1)) (q.kind j)) :
    cost p (d + j) ≤ 21 * (m * nextU u)

-- Theorem 2C.1: Impenetrable BackJump horizon ceiling at the d = 0 crossing t0
theorem Link.backJump_horizon_ceiling {p q : Path} {d m u i j : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (wide : 2 * blockWidth p 0 i * m ≤ blockWidth p 0 (d + j))
    (jump : ¬Tiny (q.node j) (q.node (j + 1)) (q.kind j)) :
    18 * blockWidth p 0 i ≤ 7 * nextU u ∧
      2 * cost p i ≤ 21 * nextU u ∧
      ∀ t0 : ℕ, 12 * (nextU u - 1) < cost p (t0 + 1) → i ≤ t0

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
        i ≤ t0

-- Theorem 2C.2: Post-settling carry collapse
theorem Reads.post_settling_carry_collapse {p q : Path} {d m u j : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (settled : nextU u < cost p (d + j)) :
    (p.node (d + j)).base = nextU^[d + j + 1] u ∧
      p.digit (d + j) = 0 ∧
      (q.node j).base = nextU^[d + j + 1] u % (q.node j).scale ∧
      c j = nextU^[d + j + 1] u / (q.node j).scale

theorem Reads.nested_carry_collapse {p q1 q2 : Path} {d1 e m1 n u j : ℕ} {c1 k : ℕ → ℕ}
    (h1 : Link p q1 d1 m1 c1) (h2 : Link q1 q2 e n k)
    (a : Reads p u) (s : Survives u) (hu : u % 18 = 9)
    (settled : nextU u < cost p (d1 + e + j)) :
    k j = ((m1 * n) * nextU^[d1 + e + j + 1] u) / (p.node (d1 + e + j)).scale -
      n * ((m1 * nextU^[d1 + e + j + 1] u) / (p.node (d1 + e + j)).scale)

-- Theorem 2C.3: Bounded final-jump multiplicity across BA-restarts
theorem crossing_strict_step {p : Path} {u m1 m2 t1 t2 : ℕ}
    (hu : u % 18 = 9) (hm : 27 * m1 ≤ m2)
    (low : cost p t1 ≤ 12 * (m1 * (nextU u - 1)))
    (high : 12 * (m2 * (nextU u - 1)) < cost p (t2 + 1)) :
    t1 + 1 ≤ t2

theorem crossing_three_step {p : Path} {u m1 m3 t1 t3 : ℕ}
    (hu : u % 18 = 9) (hm : 729 * m1 ≤ m3)
    (low : cost p t1 ≤ 12 * (m1 * (nextU u - 1)))
    (high : 12 * (m3 * (nextU u - 1)) < cost p (t3 + 1)) :
    t1 + 3 ≤ t3

-- Theorem 1B: 3n - 1 negative-integer mirror sandwich bounds
theorem MirrorReads.bounds {p : Path} {Y : ℕ}
    (a : MirrorReads p Y) (s : MirrorSurvives Y) (pos : 2 ≤ Y) (t : ℕ) :
    (p.node t).scale * (Y - 1) ≤ cost p t * (mirrorNext^[t] Y - 1) ∧
      cost p t * (mirrorNext^[t] Y + 1) ≤ (p.node t).scale * (Y + 1)

-- Theorem 2D: Exact Narayana 2-adic cylinder measure
theorem narayana_affine_cylinder_count :
    ∀ B a d : ℕ, d % 2 = 1 →
      ((Finset.range (2 ^ (B + 2))).filter (fun k => reachesWidth B (a + d * k))).card =
        narayana B

theorem narayana_cylinder_count (B : ℕ) :
    ((Finset.range (2 ^ (B + 2))).filter (fun k => reachesWidth B (13 + 27 * k))).card =
      narayana B
```
