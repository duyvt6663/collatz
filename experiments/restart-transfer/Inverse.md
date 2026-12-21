# What the anchored list sees in the ordinary Collatz graph

**Written proof for review.** The [anchored lists](Weights.md) concern shortcut words made of A $=1$ and B $=110$. We can locate those paths exactly using an unrestricted inverse search. The distinction between their escape question and ordinary Collatz escape is how long one waits for a smaller predecessor. The difference can be arbitrarily large even with a prescribed finite list of A and B rows.

Use $T(z)=z/2$ on even inputs and $(3z+1)/2$ on odd inputs. For positive integer $q$ define
$$
 \mu_t(q)=\min\{z\ge1:T^j(z)=q\text{ for some }0\le j\le t\}.
$$
Search **all** parity words in this definition. Start at $\mu_0=q$. Each strict decrease is a record. Let $R(q)$ be the current minimum when three consecutive steps of this search first pass without a new record. Let $L(q)$ be the eventual minimum if we never stop. Both exist by positivity and monotonicity.

## Exact record rule

At each record $m$, including $q$ at time zero, apply the following table until it says to stop. It gives exactly the initial records counted by $R$.

| Current record | Steps to next record | New minimum | Forward word to $m$ |
|---|---:|---:|---|
| $m\equiv2\bmod3$ | 1 | $(2m-1)/3$ | A |
| $m\equiv4\bmod9$ | 3 | $(8m-5)/9$ | B |
| otherwise | stop after three unchanged steps | $m$ | |

In particular, if $q=4y-5$ with $y\ge2$, the successive values are precisely $4x-5$ for the actual predecessors $x$ of $y$ under the [partial map](README.md), read in order until no further predecessor exists. The formulas give the unique inverse A on $y\equiv1\bmod3$ and B on $9\mid y$. The exact records therefore filter the [short list](Weights.md) using the original Collatz graph. A true return $x\equiv9\bmod18$ has record $m\equiv31\bmod72$, so the next change is exactly three steps later.

### Comparing arbitrary paths

Suppose a word in A and B takes $m$ to $q$ in $D$ steps with $H$ odd inputs. Every nonempty prefix ends strictly above $m$, because each complete row has slope at least $9/8$ and a partial row consists only of odd steps.

Write the word as blocks $10^{e-1}$. In reverse order all lengths $e$ are 1 or 2, with no adjacent twos. The final reversed length is 1 if $H>0$. On a rival path to $q$, pair its last odd blocks, in reverse order, against ours, until one side has no odd block left. The rival lengths $f$ are arbitrary positive integers. Leading zeros are left aside. Starting at $X=Y=q$, the reversed steps give
$$
 X'=(2^e X-1)/3,\qquad Y'=(2^f Y-1)/3 .
$$
Write $p$ for the excess length used by the rival so far, $p'=p+f-e$. Initially $p=0$. As long as $p\ge0$ put $d=Y-2^p X$. If also $p'\ge0$ then
$$
 3d'=2^{p'}-1+2^f d.
$$

We include the aligned comparison to make clear which paths the time test covers. Before any first negative $p$, $d\ge0$ and it stays positive after any positive $p$. For $Z=(d+1)/2^p-1$ we have
$$
 Z'=\tfrac{2^e}3 Z+\tfrac{2^e-2}3-\tfrac{2^f-2}{3\cdot2^{p'}}.
$$
Thus $Z<6$ always and $Z<4$ after a step with $e=1$. Indeed $e=1$ multiplies the upper bound by $2/3$, and $e=2$ starts below 4 by nonadjacency and sends the bound to 6.

In fact the comparison satisfies the following joint invariant.

* $p\ge0$, with $d=0$ at $p=0$ and $d=1$ at $p=1$.
* At $p=2$, we have $d\in\{1,3\}$ after $e=1$ and $d\notin\{9,15,21\}$ after $e=2$.
* At $p=3$ after $e=1$, we have $d\ne21$.

Initially these claims hold. A negative $p'$ requires $p=0$, $e=2$, $f=1$. Then $X=Y$, impossible because a common state would have to satisfy both $4X\equiv1$ and $2X\equiv1\bmod3$. For $p'=0$, either $p=0$ and $d'=0$, or $p=1,e=2,f=1$ and $3d'=2$, impossible. Whenever the current $p$ is positive, a step has already occurred and both current inputs are odd, so $d$ is odd.

For $p'=1$ we must have $p>0$ since $d=0$ would give $3d'=1$. If $p=1$ then $f=e$ and $3d'=1+2^e$, giving only $d'=1$ as an integer. Otherwise $p=2$, $e=2$, $f=1$. The preceding step had $e=1$, so $d=1$ or $3$, giving only $d'=1$ as an integer.

For $p'=2$ and $e=1$, the possibilities $p=0,1,2$ have $f=3,2,1$ respectively. At $p=0$ we obtain $d'=1$. At $p=1$ we would have $3d'=7$. At $p=2$ we have $3d'=3+2d$. Oddness and $d<27$ by the bound on $Z$ restrict $d$ to $3,9,15,21$. The preceding step permits only $3$, giving $d'=3$.

For $p'=2$ and $e=2$, a forbidden $d'=9,15,21$ would give $2^f d=24,42,60$ respectively. Since $d$ must be odd, this forces $(f,p,d)$ to be $(3,1,3),(1,3,21),(2,2,15)$ respectively. All are excluded because the preceding step had $e=1$. Finally $p'=3,e=1,d'=21$ would give $2^f d=56$, forcing $(f,p,d)=(3,1,7)$, impossible. This completes the induction.

Consequently $\mu_D(q)=m$. A rival using more than $H$ odd inputs would spend at least $D$ steps just on the last $H$. One using fewer than $H$ starts at or above the corresponding suffix input, strictly above $m$. For exactly $H$ the full aligned comparison gives $Y\ge m$ and any omitted leading zeros only increase the start. The actual word realizes $m$. The argument includes the empty word, and it uses no assumption that a first visit is a last visit.

### The next three steps

For an improvement by time $D+3$, the rival must use more than $H$ odd inputs. Align its last $H$ blocks. The remaining prefix has at most $3-p$ steps. At $p=0$ the aligned input is exactly $m$ since the last compared $e$ is 1, or the word was empty. For $p\ge2$ the prefix has at most one step and its endpoint is at least $4m$, impossible from a smaller start.

At $p=1$ the aligned input is **exactly** $2m+1$ by the joint invariant. To start below $m$ the remaining at most two steps would both have to be odd. This would require $2m+1\equiv8\bmod9$, so $m\equiv2\bmod3$ and the table already supplies a one-step improvement.

For a prefix ending at $m$ itself, one step improves exactly for $m\equiv2\bmod3$. Otherwise the only one-step predecessor is $2m$. In two steps the possible new predecessor $(4m-1)/3$ is at least $m$. At three steps an improvement from that branch must use its immediate odd predecessor $(8m-5)/9$, possible exactly when $m\equiv4\bmod9$. All paths through $4m$ in the reverse search are still above $m$. Each improving prefix is A or B, so its concatenation with the original word has the same form. The $\mu_D$ identity at the new length proves it realizes the new minimum. This proves the table by induction.

## The first possible later record

Let $m=R(q)$ first occur at time $D$ and let $v$ be its forward word in A and B to $q$. We have a longer delay than the stopping rule requires. Every $\mu_{D+j}(q)$ for $0\le j\le5$ equals $m$. At the next step,
$$
 \mu_{D+6}(q)=
 \begin{cases}
 (64m-73)/81 & m\equiv10\pmod{81},\\
 (64m-33)/81 & m\equiv60\pmod{81}\text{ and some B in }v\text{ is not the last row},\\
 m &\text{otherwise}.
 \end{cases}
$$
The formula applies at the first interruption of the table. No later sequence of records is assumed to obey it.

**Proof.** We can discard any leading even steps of a rival reaching $q$ from a smaller start, since this further reduces the start. As above, it must have more odd inputs than $v$. After aligning the suffix, the remaining prefix has at most $6-p$ steps and ends at $Y=2^p m+d$. From a start below $m$, $k$ odd inputs and any number of halvings give an endpoint at most $(3/2)^k m-1$, by ignoring the halvings.

* At $p\ge3$ this is too small since $k\le3$. At $p=2$ all four remaining steps must be odd. The aligned suffix is nonempty and ends in reverse with $e=1$, so $d=1$ or $3$. Four odd inputs force $81\mid4m+d+1$, requiring $m\equiv4$ or $8\bmod9$. Neither permits a terminal record.
* At $p=0$ the prefix must reach $m$ itself. For $3\mid m$ no path containing an odd input can end there. Otherwise $m\equiv1$ or $7\bmod9$. The first reversed odd block must have even length at least two. A length at least four would give a predecessor at least $(16m-1)/3$ with at most two steps left, too large. Taking length two gives $(4m-1)/3$, divisible by three for $m\equiv7\bmod9$ and $1\bmod3$ for $m\equiv1\bmod9$. In the latter case the next length must again be two to allow an improvement. This gives $(16m-7)/9$. We can assume $m>1$, hence $m\ge10$ in this case. Even a length-one reversal now gives $(32m-23)/27>m$, so both remaining steps must be odd. The resulting start is $(64m-73)/81$, integral exactly at $m\equiv10\bmod81$. It is positive, smaller and reads $111010$ into $m$.
* At $p=1$ we have $Y=2m+1$. If $m\equiv1\bmod3$, this is divisible by three, impossible for a prefix containing an odd input. Otherwise $3\mid m$ and the last step into $Y$ must be even. To reach $2Y$ in at most four preceding steps from below $m$ requires all four odd. The word $11110$ gives $(64m-33)/81$, integral exactly at $m\equiv60\bmod81$ and then positive and smaller.

It remains to check when the last suffix with excess one is possible. The first entrance to $p'=1$ requires $p=2,e=2,f=1$ as in the joint invariant. Hence there was already an earlier reversed step before this $e=2$. In forward order there must be a B followed by another row. Conversely take the first such B. Write the bits as some initial ones followed by $101$ and the remaining tail, splitting at the second one of that B. From $2m+1$ the same initial ones preserve the relation $Y=2X+1$. The actual $101$ input $X$ is $1\bmod8$, so $Y=2X+1$ is $3\bmod16$. From there $1100$ carries $Y$ to exactly the same state as $101$ carries $X$, namely $(9X+7)/8$. Follow the same tail. This constructs the required aligned suffix, with the same odd count and one extra step.

For example $q=1615$ has the initial sequence $1615,1435,1275$ at times $0,3,6$. The second case gives the new minimum $1007$ at time $12$.

## The exact difference between the two escape tests

Let $I_K$ be the integers in $(K,(3K+1)/2]$. The two statements below follow without a density estimate.

* $\min_{q\in I_K} R(q)\to\infty$ exactly when the partial map has no permanent survivor above one.
* $\min_{q\in I_K} L(q)\to\infty$ exactly when every positive shortcut orbit is bounded.

In each case it suffices for the minimum to be unbounded along any sequence $K\to\infty$. An unbounded orbit crosses every sufficiently high level $K$ into $I_K$ on its first passage, since $T(z)\le(3z+1)/2$. This proves the necessary uniform upper bound on the minima if there is an escape. For the restricted case use the row boundaries of $4u-5$ along a surviving path. Rows increase and are bounded above by the all-odd single step, since B has value $(9m+5)/8$ from $m$. Reversing the rows gives the required records by the table.

Conversely, if a minimum does not tend to infinity, some fixed positive start reaches arbitrarily large such targets, by taking a subsequence. For $L$ this is an unbounded ordinary orbit. For $R$ all those paths are made solely of A and B, so the fixed start admits arbitrarily many successive legal rows. The actual forward parity sequence has at most one infinite parsing. If its next three bits are $110$ the first block must be B, since A would leave $10$ which cannot begin any infinite parsing. Otherwise it must be A. More directly, one may choose an infinite parsing by repeatedly retaining a first block with arbitrarily long continuations. At each boundary there are two consecutive odd inputs, so every boundary value is $3\bmod4$ and the partial map applies.

The unrestricted criterion concerns unbounded orbits only. Nontrivial cycles remain a separate issue for the full Collatz conjecture.

## How far the two minima can separate

Even after fixing **any** nonempty row word ending in B, one cannot compare the two minima by a constant factor. Let $D$ be the length in shortcut steps. Prescribe its parity bits and require the terminal state $q\equiv7\bmod8$. This specifies one residue $m\bmod 2^{D+3}$ by working backwards. For an even bit use $2z$, for an odd bit use $(2z-1)/3$ with the odd denominator inverted modulo the enlarged power of two. At each step the prescribed input bit and the next residue are both enforced.

For every $h\ge2$ take the positive odd $r<2^{D+6}$ making
$$
 m=(3^h r-1)/8
$$
a member of that residue class. It exists since $3^h$ is an odd unit. The terminal B gives $q\equiv4\bmod9$ and therefore $q\equiv31\bmod72$. Our start has $m\equiv1\bmod9$, so the table stops at $R(q)=m$. However $z=2^h r-1$ follows $h$ odd inputs to $8m$ and then three halvings to $m$. Thus
$$
 L(q)\le z\ll_{D} R(q)^{\log_3 2},\qquad R(q)\longrightarrow\infty .
$$
The ratio $R(q)/L(q)$ is unbounded even with the entire specified finite history. This construction changes the start. It cannot supply a single permanent survivor.

[Exact checks](check_inverse.py) compare the table against unrestricted shortcut iteration at all 340,730 required dates for targets 1 through 65,536. For example $q=103$ gives $R(q)=91$ at time 3. Smaller starts 71, 47, 31 and 27 reach 103 at times 9, 10, 11 and 14. The additional three ticks per target gave 1,469 direct and 102 alternative improvements at delay six. These checks concern individual finite graphs. The check also includes the $1,2$ cycle and the separation construction.
