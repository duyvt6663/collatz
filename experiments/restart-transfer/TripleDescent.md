# A smaller positive tripling witness, or a sparse set of possible first witnesses

**Written proof with a finite affine certificate for independent review under [N4847](OneResidue.md).** Let $T$ be the shortcut Collatz map, $c(x)$ the indicator of never reaching one, and $E(n)=c(3n)-c(n)$. Call $n$ a positive witness if $E(n)=1$. In this note the main test uses
$$
                           n\equiv1\pmod4.
$$

The [Lean file](Relaunch/Tripling.lean) proves the fork, existence and size of the positive witness, the least-index bound against any failed value, and the equivalence with Collatz for actual shortcut trajectories. The [finite checker](check_triple_descent.py) covers the arithmetic and affine certificates. The counting estimates below are written proofs.

Two different conclusions hold.

* **Counting all switches.** For either sign separately, the weighted sum in N4847 restricted to this progression still diverges if one positive integer fails. This uses the inputs of N4847. The restricted upper bound at the required rate remains open.
* **Excluding a single failure.** With no density or meeting inputs, every failure $x$ gives a positive witness $n\le (2x+1)/3$ on this progression. The least such witness $N$ would have every $T^t(3N)\ge(3N-1)/2$. A finite search up to $H$ for that first witness only needs to retain
$$
      O\!\left(\frac{H^{h(p)}}{(\log H)^{3/2}}\right),\qquad
      p=1/\log_2 3,\qquad h(p)=-p\log_2 p-(1-p)\log_2(1-p)
                        =0.9499555\ldots
$$
candidates, using the first $\lfloor\log_2 n\rfloor$ shortcut steps. The count is for possible **first** witnesses. It does not bound the count of all switches. A single first witness could suffice for failure, and the argument does not exclude one.

## 1. A descending identity using only one direction

For odd $x>1$ write $x+1=2^k s$ with $s$ odd. The first $k$ steps are odd. We have
$$
 \begin{array}{ll}
 3^k s\equiv1\pmod4 &\Longrightarrow c(x)=c((x-1)/2),\\
 3^k s\equiv3\pmod4 &\Longrightarrow c(x)=c(2x+1).
 \end{array}                                                     \tag{1}
$$
Indeed $T^k x=3^k s-1$. For any $a\equiv3\bmod4$, put $a=2r+1$ with $r$ odd. Then $a-1=2r$ and $3a-1=2(3r+1)$ both reach $(3r+1)/2$. Apply this with $a=3^{k-1}s$ in the first case or $a=3^k s$ in the second. In the first case $(x-1)/2$ has $k-1$ initial odd steps. In the second, $2x+1$ has $k+1$.

Build a decreasing chain starting from any $x$ and stopping at one. At every step replace the current $x>1$ by $y$ as follows.

1. For even $x$, halve. For $x\equiv1\bmod4$, take $y=(3x+1)/4$. In both cases $c(x)=c(y)$.
2. For $x\equiv3\bmod4$ with $3^k s\equiv1\bmod4$, take $y=(x-1)/2$ by (1).
3. In the remaining case, if $x\equiv2\bmod3$ take $y=(2x-1)/3$, an odd predecessor, so again $c(x)=c(y)$.
4. Otherwise, exactly one of $x,2x+1$ is divisible by three. Take that number divided by three as $y$. Now $y\equiv1\bmod4$ because the numerator is three modulo four. By (1),
$$
             c(x)=c(3y)=c(y)+E(y).
$$

Each step reduces the size by at least a factor $5/4$, and the indices used in step 4 are at most $(2x+1)/3$. The entire chain is determined arithmetically before reading any permanent labels. Since $c(1)=0$, telescoping gives the exact identity
$$
              c(x_{\rm start})=\sum_{\text{steps of type 4}} E(y).       \tag{2}
$$
Thus a failure supplies at least one positive witness in a computable list of $O(\log x)$ candidates. This is an existence claim about the list. It need not identify which candidate is positive.

## 2. Necessary conditions on the first witness

If one failure exists, let $N$ be the least positive witness on the progression. Equivalently $N$ is the least $n\equiv1\bmod4$ with $c(3n)=1$. Indeed if such an $n$ also fails, (2) produces a smaller positive witness. The value $N=1$ is impossible since three reaches one.

Since $3N$ fails and any failure smaller than $(3N-1)/2$ would give a smaller witness by (2), we have
$$
                T^t(3N)\ge(3N-1)/2\quad(t\ge0).                       \tag{3}
$$
In fact every positive integer that meets this trajectory has the same lower bound. For a general positive witness $n$, finding a single violation of (3) suffices to give a smaller positive witness by applying (2) at the violating value. In particular, if the state is at most $n$ the new index is at most $(2n+1)/3$.

There is a further check on the boundary case. Write $3N+1=2^k s$, $s$ odd. We have $k\ge2$. If $3^k s\equiv1\bmod4$, (1) forces $z=(3N-1)/2$ to be the **least failed positive integer**, using (3) and its proof. Then $z\equiv3\bmod4$ by ordinary descent, and $z\equiv1\bmod3$. The possibility $z\equiv31\bmod36$ is excluded since $(8z-5)/9<z$ is an odd integer reaching $2z$ in two steps. Thus
$$
 z\equiv7\text{ or }19\pmod{36},\qquad
 N\equiv5\text{ or }13\pmod{24},
$$
respectively. There is a simultaneous second positive witness, at $(4z-1)/9$ in the first case or $(8z+1)/9$ in the second. Both formulas, in their respective cases, give odd integers smaller than $z$. Their triples reach $2z$ or $4z+1$ in one step, and $c(4z+1)=c(z)$ for odd $z$. The first additional index is three modulo four, so it does not contradict minimality on the chosen progression.

## 3. How many indices can pass the prefix test?

On $2^r\le n<2^{r+1}$ let $K_t$ count the odd inputs from $3n$ through $t$ steps. If (3) holds through date $r$, then for $0\le t\le r$,
$$
 \frac{2^t T^t(3n)}{3^{K_t}3n}
   =\prod_{0\le i<t,\ T^i(3n)\text{ odd}}
         \left(1+\frac{1}{3T^i(3n)}\right)
   \le \exp\left(\frac{2r}{3(3n-1)}\right)\le2
$$
for large $r$. Consequently $3^{K_t}2^{-t}\ge(3n-1)/(12n)\ge1/6$, so necessarily
$$
                K_t-pt\ge-2\quad(0\le t\le r).                         \tag{4}
$$
Even the weaker floor $T^t(3n)>n$ gives (4). Hence outside the following exception count one can force a new index at most $(2n+1)/3$ whenever the original triple fails.

Length-$r$ parity words of $3n$ correspond bijectively to $n$ modulo $2^r$, since the unexposed high digits always have odd slope. We count words satisfying (4) under independent bits of parameter $p$. Write $D_t=K_t-pt$. We give the elementary estimate
$$
 \Pr(\min_{0\le t\le r}D_t\ge-B)\ll (B+1)/\sqrt{r+1}\quad(B\ge0),      \tag{5}
$$
also valid for $-D_t$.

To see this, call the probability $q_r$. Stop at the first crossing below $-B$ or at $r$, whichever comes first. Bounded overshoot and zero mean give
$\mathbb E[(D_r+B)\mathbf1_{\rm survival}]\le B+1$.
For fixed small $d>0$, surviving endpoints above $-B+d\sqrt r$ cost at most $(B+1)/(d\sqrt r)$. For the others, first require survival through $\lfloor r/2\rfloor$. Given the first half, the remaining centered binomial lies in an interval of length $d\sqrt r$ with probability at most $C(d+1/\sqrt r)$ by the maximum binomial mass bound from Stirling's formula. Choose $d$ small and then $r$ large enough to make this factor at most $1/3$. The resulting recurrence
$q_r\le(B+1)/(d\sqrt r)+q_{\lfloor r/2\rfloor}/3$
gives (5) by induction. The reflected argument is identical.

Split the word into three independent blocks with first and last lengths $\lfloor r/3\rfloor$. For $j=0,1,\ldots$, impose (4) and $j-2\le D_r<j-1$. The first block stays above $-2$. In reverse order the centered partial sums of the last block stay below $j+1$, since $D_r-D_{r-i}< j+1$. By (5) these two restrictions jointly cost $O((j+2)/r)$. Given these two blocks, the middle block must put the total in an interval of length one, costing $O(1/\sqrt r)$. Finally each word with this endpoint has reciprocal probability
$$
          2^{rh(p)}\left(\frac{1-p}{p}\right)^{D_r}.
$$
As $p>1/2$, summing over $j$ bounds the count by $O(2^{rh(p)}/r^{3/2})$. Summing over shells proves the stated bound.

### Constructing the list

Generate the low bits of $n$ one by one. For $0\le z<2^t$, store $u=T^t(3z)$ (extend $T$ to zero) and $P=3^{K_t}$. On appending bit $e$ at position $t$ the next input is $y=u+3Pe$, and the new record is
$$
       z+2^t e,\qquad T(y),\qquad P\cdot3^{y\bmod2}.
$$
Keep only nodes satisfying $9P\ge2^t$ at the current depth, exactly (4). At depth $r$ set $n=2^r+z$, impose the progression and check the actual floor (3) through $r$. One may also use the boundary test of §2. The number of nodes up to depth $r$ is $O(2^{rh(p)}/r^{3/2})$ by the same count at each depth and geometric summation. Each node and final floor test uses polynomially many bit operations in $r$. Finite small shells can simply be enumerated.

If all triples on the resulting lists up to index $H$ reach one, then all $x$ with $2x+1\le3H$ reach one by (2) and minimality. This still requires actual convergence of the retained triples. The procedure alone only constructs candidates.

## 4. The one-direction weighted test survives on the same progression

For every $n\equiv3\bmod4$ we have a sum of at most three terms
$$
                      E(n)=\sum_i E(m_i),\qquad m_i\equiv1\pmod4,       \tag{6}
$$
where $m_i$ are positive affine functions of $n$ on fixed progressions, with positive slope. For example, $n=8j+3$ gives
$$
                 E(8j+3)=E(32j+13)+E(512j+209)+E(1024j+417).
$$

Here is a finite certificate of (6). Read the twelve rows of `ROWS` in [the checker](check_triple_descent.py). A row $(a,b,L,R)$ acts on $n=aj+b$ with $j\ge0$. Use $L$ starting at $n$ and $R$ starting at $3n$. Read from left to right. The letter $d$ doubles the argument and $t$ applies the odd shortcut step, with uppercase letters for the inverse operations. These preserve the label. On the left, $+$ triples an argument $m\equiv1\bmod4$, increasing the label by $E(m)$. On the right, $-$ takes $3m$ back to $m\equiv1\bmod4$, decreasing the label by $E(m)$. The paths stop at a common value. Equating its two expressions gives (6). The checker uses integer coefficients and constant terms to verify divisibility, parity, positivity, the residues of all charged arguments and equality of the endpoints. The twelve progressions partition the 54 classes three modulo four within modulus 216.

For each sign separately, $E(n)^\pm\le\sum_i E(m_i)^\pm$. Each affine argument has bounded multiplicity and comparable height on its row. For either weight of [N4847](OneResidue.md), it follows that the sum of $w(n)E(n)^\pm$ on all odd indices up to $X$ is bounded by a constant times the corresponding sum on indices one modulo four up to $CX$. Inclusion gives the reverse direction. In particular the N4847 divergence with $w(n)=\sqrt{\log\log\log n}/(n\sqrt{\log n})$ transfers for **each** orientation. The same sustained-lead restriction applies to the adjacent pair $16n,16n+1$ by the summable exclusion bound there.

The transfer in §4 changes height by bounded factors. The descent in sections 1–3 can reduce many starts to one small witness. We have no weighted divergence claim on the sparse candidate lists of §3.
