# Ordinary prefixes can attain the minimum and outlast the windows

**Written proof with an exact example.** Fix a path from the [minimum-ratio construction](Minimum.md) and any initial position $d$. For every integer $R\ge0$ there are arbitrarily long **terminating ordinary readings** agreeing with this path through $d$, with the following properties.

* Their maximum repeat ratio over **all** matching pairs is exactly $8192/2187$.
* They contain at least $R$ legal edges strictly after both candidate dates for every restart at or before $d$.
* On a sequence with $R$ increasing, all repeated words have length $O(\log(2+b))$ at second position $b$, with a uniform constant.

The initial segment can include arbitrarily many restarts because the path has no eventually constant tail. The window conclusion is restricted to the initial batch. Later restarts have their own windows. The starting integer changes with the construction.

## A covering lemma for a short stopping word

Let $m=m_d=P_d/27$. Choose $g$ with $2^g\ge42m$, and put
$$
 r=g+R+4,\qquad k=2r+1,\qquad B=8^k,\qquad D=B2^r.
$$
Consider all $2^k$ choices of $k$ blocks, each AAA or B, followed by $g+R+1$ As and then a stop at $2\bmod8$. Each block has width eight. Inverting the rows as in the [finite construction](ForcedMatches.md#why-the-count-is-sharp) prescribes a single input residue $v_i\bmod D$ for each choice. If the first disagreement occurs after $j$ common blocks, $\nu_2(v_i-v_\ell)=3j\le3k-3$. Indeed the two choices require opposite parity at the disagreement, and the $j$ common inverse maps multiply differences by $8^j$ times an odd unit.

**Claim.** There exists a power of three $P\bmod D$ such that, for every initial base $y$, some $0\le z<2B$ has $y+Pz\equiv v_i\bmod D$ for one of these stopping words.

Choose $A$ uniformly from powers of three modulo $D$ and $c$ independently uniform modulo $D$. Place $A v_i+c$ into the $2^r$ consecutive bins of size $B$ on this circle. Individual bin labels are uniform, and labels of distinct points are pairwise independent. To see this, powers of three modulo $2^T$ for $T\ge3$ fill exactly the classes $1,3\bmod8$. Indeed $\nu_2(3^{2^j}-1)=j+2$ for $j\ge1$ by repeated squaring, so their order is $2^{T-2}$. Conditional on one point $A v_i+c$, the multiplier is still uniform. For $\nu=\nu_2(v_\ell-v_i)$, the difference $A(v_\ell-v_i)$ has uniform high bits above its lowest $\nu+3$ bits, even conditional on those low bits. Since $\nu+3\le3k$, adding the known point leaves a uniform bin label, including any carry.

Each bin has mean occupancy $\mu=2^{k-r}$ and variance at most $\mu$. Its probability of being empty is at most $1/\mu$ by Chebyshev's inequality. The probability of any empty bin is at most $2^{2r-k}=1/2$. Thus some choice fills every bin. Every circular interval of length $2B$ contains a full bin. Undo the translation and take $P=A^{-1}$, again a power of three. Applying this interval property starting at $Ay$ proves the claim.

## Attaching the suffix

Follow the fixed path until its scale exponent in base three reaches any sufficiently large $E$ with $3^E\equiv P\bmod D$. If the exponent would skip $E$, stop one below it and append one A. This is possible since increments are one or two. At this boundary $N$ the lifted base is $y$ and the scale is $3^E$. For every $z\ge0$, the state $y+3^E z$ is realized by an ordinary input
$$
 X=13+27(j+W_Nz),\qquad 0\le j<W_N.
$$
Choose $z<2B$ by the claim. The corresponding $u=9+18(j+W_Nz)$ realizes the prefix, the chosen blocks, the final As, and the prescribed stop. At the date $t$ after the blocks and the first $g$ final As,
$$
 W_t=W_N B2^g,\qquad
 21m_i X<21m\cdot27W_N\,2B\le27W_t\quad(i\le d).
$$
At any earlier restart $i$, $27W_i\le27m_i\le12m_i(X-1)$ since $X\ge13$. The crossing edge for each such restart is therefore at most $t-1$. Both [candidate dates](Window.md) are at most $t$, leaving $R$ legal edges after them.

## Why late edits preserve the exact minimum

Let $n$ be the length copied from the fixed path before any adjustment. For fixed $R$, the new part has bounded length. For a sequence with $R\to\infty$, choose $2^{T-2}\le E<2^{T-1}$ where $T=\log_2 D=7r+3$. This interval covers a complete period. Then $n$ is of order $2^T$, and the new part has length $O(\log n)$.

Any new repeat ending after $n$ and starting its second copy at $b<n$ already matched through the first $n-b$ rows of that copy. Thus $n-b=O(\log(2+b))$ by the original path's bound. In particular $b\to\infty$ and the new full repeat has length $O(\log(2+b))$. The same bound holds directly for $b\ge n$. Its width is at most a fixed power of $2+b$, while $m_b/W_b\ge(9/8)^b$. Every new ratio is therefore below one for sufficiently large $n$. The protected first 16 rows already attain $8192/2187$.

For fixed $d$ this sequence even satisfies $R\ge\frac17\log_2\log_2 u-O_d(1)$, since $\log_2 u=O(2^T)$. This quantifies a limitation on finite tests. It does not provide a permanent survivor.

[check_delayed.py](check_delayed.py) verifies a covering of all 16,384 bins for one smaller choice of parameters. Independently, it constructs a 388-bit ordinary $u$ with 252 legal rows after the initial forced A, then a stop at $2\bmod8$. The maximum ratio is exactly $8192/2187$. There are 18 further edges after both root candidates, and five after both candidates for the restart at offset six.
