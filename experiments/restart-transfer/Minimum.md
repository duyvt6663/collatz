# How small can all repeated widths be at once?

**Written proof with a finite certificate.** On a symbolic reading put $m_b=P_b/27$ and let $W_i$ be the width product before edge $i$. For each pair of equal row words of positive length $L$ beginning at $a<b$, form $W_{b+L}/m_b$. Over all infinite readings, the minimum possible supremum of these ratios is
$$
 B_*=\frac{8192}{2187}.
$$
A single **qualifying** reading attains this minimum. Moreover, it can be chosen so that every such match satisfies
$$
 \frac{W_{b+L}}{W_b}=O\!\left((b\log(2+b))^\alpha\right),
 \qquad \alpha=\log_\lambda 2,\quad \lambda^3=\lambda^2+1,\quad \lambda>1.
$$
The power agrees with the [forced short-match bound](ForcedMatches.md), up to a logarithmic factor inside the power. Thus a universal argument from the rows alone cannot force the [unbounded ratio](Beyond.md) even if it uses every scale. This reading has infinitely many nonzero lift digits, so its ordinary representatives must change as the prefix grows.

For the explicit sufficient threshold $5376 X$ with $X\ge13$, this guarantee reaches at most $(8192/2187)/69888<0.000054$ of the target. Indeed $2^{b+L}/3^b\le W_{b+L}/m_b$. So the explicit test cannot be forced on every qualifying path from the row alphabet alone. The comparison uses a supremum, with no addition of overlapping matches. It leaves open the extra force of a single fixed integer.

## The finite certificate

[check_minimum.py](check_minimum.py) appends A and B in turn, pruning precisely when a repeated suffix has ratio exceeding the bound. Earlier violations persist, and this checks overlapping copies as well. The counts still strictly below the bound at depths 1 to 16 are
$$
 2,3,4,6,7,6,5,4,3,3,2,1,1,1,1,0.
$$
Seven length-16 words attain equality. This proves the lower bound. The same script checks all pairs in a fixed 512-row word $S$ with supremum $B_*$. Its final 16 rows have no earlier occurrence, and the first 497 include 328 As. We will extend this word.

For comparison the ordinary integer $u=524405519721$ realizes 34 rows after its forced first A with exactly this maximum. The two root candidate dates are edges 26 and 27. Six further legal edges precede a stop at $4\bmod8$.

## Extending the certificate

Give each row binary cost $c(A)=1$, $c(B)=3$, so the width of a word is two to its cost. After $S$ choose independent rows with probabilities $\lambda^{-c}$, which sum to one. Forbid three kinds of events, each tested when a word first reaches its cost threshold.

1. For each $b\ge497$, forbid a repeat of any earlier word starting its second copy at $b$ and reaching cost $t_b=\lceil b/6\rceil+80$.
2. For each $b\ge512$, likewise forbid reaching cost
   $h_b=\lceil\log_\lambda(C(b+K)\ln(b+K))\rceil$, where $K=2^{128}$ and $C=2^{24}$.
3. For each $b\ge512$, also forbid a stretch starting at $b$ of all zero digits or all maximal digits reaching cost $h_b$.

Rule 1 protects the minimum. A repeat at $b\le496$ extending past $S$ would duplicate its final 16 rows. For $b\ge497$, each A contributes more than $1/2$ and each B more than $1/6$ to $\log_2(m_b/W_b)$. The 328 As already present give $\log_2(m_b/W_b)>t_b$. A match of cost below $t_b$ thus has ratio below one. Rule 2 gives the stated asymptotic bound, and rule 3 ensures qualification and infinitely many nonzero digits. Rule 3 also has deterministic continuations. At a node $(y,P)$ the required row domain is tested on $y$ for zero digits and on $y-P$ for maximal digits, since $y+(w-1)P\equiv y-P\bmod w$. The two domains are disjoint.

### Positive mass at each depth

Write $p_n$ for the probability that the prefix of length $n$ violates no rule. We show inductively for $n>512$ that
$$
 p_n\ \ge\ \exp(-1/\ln(n+K))\,p_{n-1}, \qquad p_{512}=1.
$$
Put $T=n+K$. A new violation ends at $n$, using rows through index $n-1$. Given the rows before a second copy at $b$ and a specified earlier position $a$, the entire matching continuation is forced, including overlaps. Any specified continuation after the exposed prefix of length at least 512, of additional cost $v$, has conditional probability $\lambda^{-v}$.

**Rule 1.** For fixed $b$ put $d=\max(b,512)$. At most 45 units of the matching cost have been paid since $b$ inside $S$. Given a good prefix of length $d$, the remaining cost $r$ to reach $t_b$ is at least $\lceil b/6\rceil+35$. If the event ends at $n$ then $n-d\le r$, since every row costs at least one. The inductive bound gives
$$
 \lambda^{-r}p_d/p_{n-1}\le(\exp(1/\ln K)/\lambda)^r <(7/10)^r.
$$
Here $\ln K>80$, $\exp(1/80)\le80/79$ and $\lambda>29/20$. There are $b$ earlier positions. Also $n\le b+t_b\le2b$ and $\ln T\le3b$ for any contributing $b$. The total loss as a fraction of $p_{n-1}$, multiplied by $\ln T$, is at most
$$
 3(7/10)^{35}\sum_{b\ge497} b^2(19/20)^b<1/8
$$
using $(19/20)^6>7/10$. The script checks this geometric sum by rational arithmetic.

**Rules 2 and 3.** Put $H=h_n$ and $d=\max(512,n-H)$. Every new suffix has length $j\le H$ and starts at $b=n-j\ge d$. Expose a good prefix of length $d$. For each earlier position $a\le n-2H$, its potential first copy is already visible. There is at most one possible $j$. Indeed its cost through $j-1$ must be below $h_{n-j}$ and through $j$ at least $h_{n-j}$. Costs increase with $j$ while this threshold is nonincreasing. This gives at most $n$ choices. The remaining positions contribute at most $2H^2$ pairs $(a,j)$. Rule 3 adds at most $2H$ choices. For each choice, exposing any gap up to $b$ leaves a forced continuation with probability at most $\lambda^{-h_d}$.

For these constants $H\le4\ln T$, using $\ln\lambda>1/3$, $\ln C<17$ and $\ln\ln T\le(\ln T)/16$. Consequently $n+2H^2+2H\le2T$, $d+K\ge T/2$ and $\ln(d+K)\ge(\ln T)/2$. The loss fraction is at most
$$
 2T\,\lambda^{-h_d}\,p_d/p_{n-1}
 \ \le\ 2T\,\frac{4}{CT\ln T}\exp(8)
 \ <\ \frac{1}{8\ln T}.
$$
The induction controls the ratio because $n-d\le H$. Combining the losses gives the induction step by $1-1/(4\ln T)\ge\exp(-1/\ln T)$.

Every depth now has an admissible extension of $S$. The tree is finitely branching and prefix closed, so an infinite admissible reading exists. The proof uses positive mass at each **finite** depth only. It makes no assertion that the event of avoiding all three rules forever has positive probability.

## Optional strengthening for approximate copies

The same reading can avoid even approximate matches. For $b\ge512$ add a fourth rule forbidding any two length-$j$ words beginning at $a<b$ with at most $j/5$ disagreements whenever $j\ge200\ln(b+K)$.

Fix $a,b$ and expose the rows strictly before $b$. At each comparison the earlier row is already visible, even for overlapping words. Conditional on everything exposed so far, the probability of a disagreement is therefore at least $\lambda^{-3}>31/100$, since $\lambda<147/100$. If $U$ counts disagreements, iterating conditional expectations gives
$$
 \mathbb E(2^{-U})\le(1-31/200)^j,\qquad
 \Pr[U\le j/5]\le\left(2^{1/5}(1-31/200)\right)^j.
$$
These inequalities hold for every exposed prefix at $b$. At $n=b+j$ we have $b\le\exp(j/200)$ possible earlier positions and $p_b/p_{n-1}\le\exp(j/80)$ by induction. Also $\ln(n+K)\le j$ in this range. Summing over $j$, the extra loss fraction multiplied by $\ln(n+K)$ is at most
$$
 \sum_{j\ge16000} j(99/100)^j<1/8.
$$
Indeed $2^{1/5}<23/20$ and $(23/20)(1-31/200)(80/79)(200/199)<99/100$. The total loss from all four rules is below $3/(8\ln T)$, which still gives the induction step.

In particular there is a constant $c$ such that any two distinct locations in a prefix of length $N$ disagree on more than one tenth of the compared rows whenever the common test length is at least $c\ln(2+N)$. This also holds on the sequence of [delayed ordinary prefixes](DelayedMinimum.md). Remove at most 512 comparisons at the beginning to put the second location at or beyond 512. In the finite examples also remove any comparisons entering the appended suffix, whose length is $O(\log N)$. For sufficiently large $c$, at least half the comparisons remain and the retained length exceeds the fourth rule's threshold. Applying that rule to the retained words proves the claim.
