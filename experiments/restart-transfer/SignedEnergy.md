# Adding many Fourier errors after revealing the pair counts

**Written proof for independent review.** The sum of the absolute errors matters for narrow intervals. An estimate at just one frequency can be too expensive to sum. We combine a coding argument with conditioning at the ends of the blocks. A sign in the code is an independent random choice used in the proof. It has no relation to the signs of the parity tests.

[Project step N2710 §1](https://research-crafter.com/p/collatz/map?step=N2710) encodes several frequencies given their sum. There the charge depends on the number of coordinates above a threshold of order $1/l$ for $l$ samples. Here we use a **signed** sum and charge squared distances to integers. After division by $l$, the price per unit of squared distance grows at most logarithmically with $l$. This permits $l$ exponential in the number of blocks.

[WideParity](WideParity.md) supplies the blocks for actual parity words, including at the critical slope. We first prove the two estimates independently of that choice. All logs are to base two except $\ln$. Write $\|x\|$ for distance to the nearest integer.

## 1. A dimension-free bound with squared distances

Let $\mathcal A$ be a nonempty subset of an interval of integers of diameter at most $2V$, $V\ge1$. Use finitely many circle coordinates $r_i(v)=\theta_i v\bmod1$. Suppose
$$
 \max_i\|r_i(v-v')\|\ge1/14\quad(v\ne v'\text{ in }\mathcal A).
$$
Write $E(v)=\sum_i\|r_i(v)\|^2$. For every integer $l\ge2$,
$$
 \boxed{\displaystyle
 \log|\mathcal A|\le\frac{\log(2lV+1)}l+
             C\log(2l)\ \frac1{|\mathcal A|}\sum_{v\in\mathcal A}E(v).} \tag{1}
$$
An absolute $C=10^5$ suffices.

**Code.** Take independent uniform $v_1,\ldots,v_l$ in $\mathcal A$ and independent fair signs $\epsilon_j$. Supply the signs as side information, independent of the samples. First tell the integer $S=\sum_j\epsilon_jv_j$. Given the signs this has at most $2lV+1$ possibilities. Divide each circle into sixteen half-open cells of width $1/16$, with one centered at zero. The vector of cells determines the frequency by separation. We bound the cost of telling all samples' cells on each coordinate given the signs and $S$, using binary Shannon entropy.

Fix the coordinate and let $p=\mathbb E\|r_i(v_1)\|^2$. For the centered real representatives $x_j\in[-1/2,1/2)$, the signed sum $\sum_j\epsilon_jx_j$ has second moment $lp$ because all cross terms vanish. Its distance from an integer is $\|r_i(S)\|$.

* The sum is visible if $\|r_i(S)\|\ge1/64$. This is already known. Its probability is at most $4096lp$.
* An entry outside the central cell has $|x_j|\ge1/32$. If the sum is invisible and such an entry occurs, call the event hidden. After deleting any such entry the remaining signed sum has distance at least $1/64$ from an integer, by the triangle inequality. For each possible $j$ this latter event is independent of $x_j$. Its probability is at most $4096(l-1)p$. Thus the hidden probability $b$ satisfies
$$
        b\le 1024\cdot4096\,l(l-1)p^2,\qquad b\le1024lp.              \tag{2}
$$

Send a flag for the hidden event, of conditional entropy at most $H_2(b)\le3\sqrt b\le6144lp$. The elementary binary entropy bound follows from $-t\ln t\le(2/e)\sqrt t$ and $-(1-t)\ln(1-t)\le t$. Only on a visible or hidden coordinate do we need any list. Send the number of noncentral entries with $\lceil\log(l+1)\rceil$ bits and, for each, its index with $\lceil\log l\rceil$ bits and its cell with four bits. The expected number of these entries, without conditioning, is at most $1024lp$. This code is decodable given the side information and the flag. The total conditional entropy is bounded by
$$
   6144lp+5120lp\lceil\log(l+1)\rceil+1024lp(\lceil\log l\rceil+4)
       \le C lp\log(2l).
$$
Conditional subadditivity across coordinates and the chain rule now give (1), since the initial entropy conditional on the signs was $l\log|\mathcal A|$.

### Consequence for a weighted sum

Take a set $\mathcal V$ as above, including separation, with $0\notin\mathcal V$. Assume separation also from zero. For any fixed $a>0$ there are $c_a,b_a>0$ such that for all sufficiently large integers $J$,
$$
 \log(2V+1)\le 2^{c_a J}
 \quad\Longrightarrow\quad
          \sum_{v\in\mathcal V}\exp(-a J E(v))\ll_a e^{-b_a J}.      \tag{3}
$$
Choose $l=\lceil2^{2c_a J}\rceil$ with $c_a$ so small that $C\log(2l)\ln2\le aJ/2$ for large $J$. The first term of (1) is at most one. Apply (1) to every nonempty sublevel set $E\le t$. Its count is at most $2\exp(aJt/2)$, and no point has energy below $1/196$. Integrate this upper against $aJ e^{-aJt}\,dt$ starting at $1/196$. This proves (3).

## 2. How to use a separate word in each block

Suppose there are $J\ge2$ consecutive blocks of independent pairs of letters. In each pair the count $e_i$ of ones is in $\{0,1,2\}$, and $m_i={\bf1}_{e_i=1}$. Given the past the probability that $m_i=1$ is at least some fixed $p_0>0$. Before revealing each pair there is a known coordinate $r_i(v)=\theta_i v\bmod1$ for every $v$. Allow a coordinate to depend on independent data fixed before the blocks. Within a block it may use all past pair counts in that block, and from earlier blocks only their **totals**. For the number $n$ of letters in the whole experiment, there are at most $n+1$ possible totals per block.

For a block $B$ put
$$
 E_B(v)=\sum_{i\in B}\|r_i(v)\|^2,\qquad
 E'_B(v)=\sum_{i\in B}m_i\|r_i(v)\|^2.
$$
Keep a local event $G_B$ determined by the block and the incoming data. On every realization satisfying $G_B$ suppose the coordinates in that block separate $\mathcal V\cup\{0\}$ as in §1. All bounds below are uniform in the incoming data. An impossible local event contributes zero.

Fix $u>0$. For a sufficiently small $c=c(u,p_0)>0$, under $\log(2V+1)\le2^{cJ}$ and for large $J$,
$$
 \boxed{\displaystyle
 \sum_{v\in\mathcal V}\mathbb E
   \left[{\bf1}_{\cap G_B}\exp\left(-u\sum_B E'_B(v)\right)\right]
                         \le (n+1)^J.}                              \tag{4}
$$
The factor $(n+1)^J$ will be paid for by separate estimates on later blocks. In particular (4) does not claim a saving below one by itself.

**Proof.** For a fixed block with the incoming data specified, predictability gives
$$
       \mathbb E[\exp(-2uE'_B(v)+a_0 E_B(v))]\le1,\qquad
              a_0=p_0(1-e^{-2u})>0 .                                \tag{5}
$$
Indeed, at one position $x=\|r_i(v)\|^2\in[0,1]$ is known. The conditional mean of $e^{-2u m_i x}$ is at most $1-p_0(1-e^{-2u})x\le e^{-a_0 x}$ by convexity. Multiply by $e^{a_0 x}$ and iterate.

Prescribe the block total $k$ by **inserting its indicator**. Let
$$
 U_B(v)=\mathbb E[{\bf1}_{G_B}{\bf1}_{\text{total}=k}e^{-uE'_B(v)}]
$$
in the original independent law of this block. By Cauchy–Schwarz using (5), followed by convexity with exponent $J/2$,
$$
 U_B(v)^J
     \le \big(\mathbb E[{\bf1}_{G_B}e^{-a_0 E_B(v)}]\big)^{J/2}
     \le \mathbb E[{\bf1}_{G_B} e^{-a_0 J E_B(v)/2}].
$$
By (3) at $a=a_0/2$ the sum of this upper over $v\in\mathcal V$ is at most one for large $J$. This is a deterministic use of separation **inside** the last expectation.

Now choose one vector of all $J$ totals. With the indicators inserted, the integral for each $v$ factors as $\prod_B U_B(v)$, with the appropriate earlier totals as the incoming data. The original block words are independent, and the inserted indicators enforce consistency of the totals. Hölder over $v$ gives
$$
              \sum_{v\in\mathcal V}\prod_B U_B(v)
                   \le\prod_B\left(\sum_{v\in\mathcal V}U_B(v)^J
                             \right)^{1/J}\le1 .
$$
Sum over the vectors. This proves (4). Applying (5) directly in a law conditioned on the final count would have required a separate bound on the mixing probability near its last positions. The indicators avoid that step.

## 3. Finite checks

[Lean](Relaunch/SignedEnergy.lean) checks the integer distance implications used for a hidden coordinate and for separation by changes. [The replay](check_signed_energy.py) checks the probabilities of visibility and hiding, the sum over cells, and the conditioning calculation on small examples. The entropy estimate, inequalities for expectations and limiting choices of parameters are written arguments.
