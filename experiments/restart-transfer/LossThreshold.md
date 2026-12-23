# How small a list of possible losses is enough?

**Proof for independent review.** [FirstLoss](FirstLoss.md) gives two decreasing path tests. One keeps an odd start $x>1$ above itself. The other keeps it apart from all smaller starts, using both clocks. For either test, let $A_j$ be the sum of $1/x$ on the row at depth $j$, and $D_j$ the part lost on passing to depth $j+1$. At most one departure is charged to any start. The row can grow by new admissions. The limits count respectively the permanent starts above their own floors, and one minimum per missed component.

Here are two ways to use the tail of the admissions. Both work for cycles and escape. Neither establishes divergence of the retained series.

## 1. A threshold on the original row

Use the original odd-gap rows. Let $r$ denote first selection depth and $P_r$ the finite upper for new weight in FirstLoss (7), with the integer bounds $F_i$ of that note. Define
$$
 z=(3/2)^8/32,\qquad
 Q_r=\sum_{i=r}^{5r-1}P_i+\frac{15}{2}\frac{z^r}{1-z}
                     \quad (r\ge1).
$$
Every $Q_r$ is rational and uses a finite recurrence. With $\alpha=\log_2 3$, $p=H_2(1/\alpha)$ and $\lambda=\alpha(1-p)$,
$$
 Q_r\ge P_r+Q_{r+1},\qquad
 Q_r\asymp(1+r)^{-3/2}2^{-\lambda r}.                               \tag{1}
$$
Indeed $P_i\le(3/2) z^{i/5}$ as in FirstLoss §4, paying for the five terms from $5r$ to $5r+4$. The floors and ceilings for $\alpha i$ sandwich $F_i$. The upper and lower of [AgedLoss §2](AgedLoss.md) give the order for $P_i$, and $-\log_2 z>.32>\lambda$. Thus **all** admissions of index at least $r$, over all time, have total weight at most $Q_r$.

For $A_j>0$ fix $0<c<1$ and sum only losses with
$$
                             Q_r>c A_j .                             \tag{2}
$$
Write $D_j^*$ for this sum. With ratio one on empty rows,
$$
 \boxed{\displaystyle
    \text{all starts reach 1}\quad\Longleftrightarrow\quad
                  \sum_j D_j^*/A_j=\infty.}                         \tag{3}
$$
More precisely, if $A_j\to0$ and rows are eventually nonempty, then arbitrarily late $n$ satisfy
$$
                         \sum_{j\ge n}D_j^*\ge(1-c)A_n,\qquad
                         A_j\le A_n\quad(j\ge n).                    \tag{4}
$$

**Proof.** If one permanent failure exists, both versions of the row have a positive limit, and even the unrestricted ratios sum to a finite number by FirstLoss (2). Conversely assume $A_j\to0$. Infinitely many empty rows give the result immediately. Otherwise take $n$ arbitrarily late with $A_n=\max_{j\ge n} A_j$. Such dates exist by maximizing on each sufficiently late tail of a positive sequence tending to zero. For every $j\ge n$, any loss omitted by (2) has $Q_r\le c A_n$. All these losses together weigh at most $c A_n$. Indeed they all come from indices at least the first $r$ with $Q_r\le c A_n$, and no start is lost twice. Meanwhile $\sum_{j\ge n}D_j\ge A_n$ by the recurrence including additions. This proves (4), which puts at least $1-c$ of the sum of ratios in arbitrarily late tails. A convergent series cannot have this property.

Equivalently, one can keep all losses with
$$
              (1+r)^{3/2}2^{\lambda r}\le C/A_j                     \tag{5}
$$
for a sufficiently large fixed $C$, by (1). The same holds with $(1+\log_2 x)^{3/2}x^{1-p}$ on the left, since $x<4\cdot3^r$. At every exponent $a<3/2$ in place of $3/2$ any fixed positive constant works, using $A_j\to0$ in the forward direction and treating bounded indices directly. Rule (2) needs no unspecified constant.

This raises the power from $a<1/2$ in FirstLoss (9) to the endpoint $3/2$ in the **divergence test**. It is important that the proof did not sum an upper bound for the omitted ratios. For the height row the admissions alone have the order in (1), so that particular summability argument runs out at $1/2$.

### Computing only the needed prefix

Let $H_j(R)$ denote current weight with $r\le R$, and $G_j(R)$ its losses at this step. Choose the first $R$ in $[0,j]$ with $Q_{R+1}\le c H_j(R)$, or take $R=j$ if none. This can be done in increasing order without generating the initial paths of later selections. Then
$$
 H_j(R)\le A_j\le(1+c)H_j(R),\qquad
                  D_j^*\le G_j(R)\le D_j .
$$
For $R<j$ all omitted indices have $Q_r\le Q_{R+1}\le c A_j$ and their total current weight is at most $Q_{R+1}$. For $R=j$ the inequalities follow directly. Thus $\sum_j G_j(R)/H_j(R)$ with this adaptive choice has exactly the same divergence test, including the empty-row convention.

For the separate ceiling test of [W2818](https://research-crafter.com/p/collatz/docs/W2818) and [W2835 §5](https://research-crafter.com/p/collatz/docs/W2835) the argument applies directly to its $1/x$ rows $J_j$ with the **ceiling** recurrence. With the no-flag assumption there, the comparison of weights in W2818 §4 also transfers the divergence criterion to its varying weights, adjusting constants. The full-weight rows of FirstLoss need no flag assumption.

## 2. More than any fixed log power with a one-step look ahead

Now use the shortcut rows in [RecordGain §3](RecordGain.md), delaying eligibility slightly longer. For $b=\lfloor\log_2 x\rfloor\ge1$ let $m=\lfloor\log_2 b\rfloor$ and put
$$
   l_m=\left\lceil m\sqrt{\log_2(2+m)}\right\rceil,\qquad
                    f(b)=b+l_m .
$$
Admit $x>1$ at $j=f(b)$ only if the respective path test still holds through $j$. Keep it until the first violation. Each admitted $x$ contributes $1/x$. Write $A_j,D_j$ for **these** rows from here on. Their limits and unrestricted series criterion are unchanged since the admissions are summable and the new date is finite for each start. For example, for all sufficiently large $b$ this date is later than the date in RecordGain (5).

At date $j$ keep in $D_j^\dagger$ only the departures satisfying
$$
                  A_{j+1}\, x^{1-p}2^{l_m/25}<1.                    \tag{6}
$$
The next total is used only in this filter. The denominator remains the current total. With the same empty convention we obtain
$$
 \boxed{\displaystyle
        \text{all starts reach 1}\quad\Longleftrightarrow\quad
                    \sum_j D_j^\dagger/A_j=\infty.}                 \tag{7}
$$
The factor $2^{l_m/25}$ eventually dominates $(1+\log_2 x)^a$ for each fixed $a$. The two changes in the rule, the delayed admissions and the use of the next total, are part of the statement.

**Proof.** Write $\delta=1-p>.05$. We first find arbitrarily large integers $b$ in dyadic blocks $B=2^m\le b<2B$ such that the total weight of **all ever admitted** $x\ge2^b$ is
$$
                   o(q_b),\qquad q_b=2^{-\delta b-l_m/25}.           \tag{8}
$$
In [ParityExtension (1)](ParityExtension.md) use $L=l_m$, $F=0$ and $\epsilon=1/256$. A good octave $u$ supplies at most $O(2^{-\delta u-(\delta-\epsilon)l_m})$ admissions in weight, by testing only the endpoint at $f(u)$. As there are $O(B^\epsilon)$ exceptions, in every sufficiently large block there is an interval $b\le u<b+2l_m$ entirely of good indices. Indeed each exception spoils at most $2l_m$ choices and we lose at most $2l_m$ at the right edge. Sum that upper geometrically there. At all later octaves $u\ge b+2l_m$, use the ordinary $O(2^{-\delta u})$ upper from survival through $u$ alone, including for later blocks. Since $\delta-\epsilon>1/25$ and $2\delta>1/25$, this proves (8).

If one failure exists the full series converges. Otherwise suppose the rows are eventually nonempty. For each of (8) take the **last** $n$ with $A_n\ge q_b$. This exists for sufficiently large $b$ since $A_j\to0$ and some row is positive. These dates tend to infinity. For every $j\ge n$, $A_j\le A_n$ and $A_{j+1}<q_b$. Hence every loss with $x<2^b$ is retained from $n$ onward by monotonicity of $l_m$. The other losses after and including $n$ weigh at most $o(q_b)$ together by (8). Thus
$$
           \sum_{j\ge n} D_j^\dagger/A_j\ \ge\
                  \frac{A_n-o(q_b)}{A_n}\ \ge\ 1-o(1).
$$
This proves (7). The last crossing can be an arbitrarily large downward jump. The use of $A_{j+1}$ covers the departure **at** that crossing.

Under one permanent failure both totals would stay bounded below and the allowed starts would eventually belong to a bounded set. The estimates do not force a loss from any such fixed set. This is the outstanding part of the test.

## 3. Scope of the checks

After clearing denominators on a finite interval, [Lean](Relaunch/LossThreshold.lean) checks both finite estimates. The hypotheses are the total loss budget with the remaining mass accounted for, the tail bounds and the gate inequalities. The peak and limiting arguments are written proofs. [The replay](check_loss_threshold.py) checks (1) through $r=119$ for the monotone inequality, the two actual rows through depth 10, and synthetic finite lists that include renewed admissions and simultaneous drops. The 2,132 rows are finite tests with artificial final drainage. Among them are 654 positive tail maxima. The replay also tests the last crossing inequality at 118 levels with known tail budgets. It makes no inference about permanent outcomes from these counts.
