# A single exact join to a large family of reverse starts

**Conditional written proof for independent review under [N5116](https://research-crafter.com/p/collatz/map?step=N5116).** We use [N5010](AffineFamilies.md) with [N3330](https://research-crafter.com/p/collatz/map?step=N3330), the fixed-number linear forms input of [N4955](SmoothTripling.md), and for the last implication the unrestricted permanent comparison [N5013 §1](LogSpectrum.md#1-an-unrestricted-form-of-the-endpoint-test). No limit law for triples is used. Compare Solver 10's [W2350](https://research-crafter.com/p/collatz/docs/W2350) on alternating triples on a single list at a common finite date.

The key observation is that many nearby reverse comparisons can be testing the **same third bit**. We prove this for permanent outcomes with exact joins of actual integer trajectories. A weighted doubling argument then lets us demand direct returns, at the cost of allowing a short list of exponent gaps. This leaves a smaller permanent-outcome problem.

## 1. Test at one gap

Let $T$ halve an even input and send an odd input $x$ to $(3x+1)/2$. Write $c(x)=1$ for never reaching one, zero otherwise. Use a large integer $j$ and $L=\ln j$. Put
$$
 s=\lfloor j/L^{16}\rfloor,\qquad b_*=\lfloor j/L^{12}\rfloor,\qquad
 r=\lfloor\sqrt j/L^{30}\rfloor,\qquad K=2^{b_*}.
$$
On the octave $[2^j,2^{j+1})$ take the integer starts $X$ in one class modulo $3^a$ per tile. Here $0\le a\le 2s$ is fixed per level, each aligned tile has length $2^{\lfloor\eta j\rfloor}$ for a fixed $0<\eta<1/10$, and the selected classes are arbitrary. Sample a uniform tile and then a uniform member. In particular $a=0$ allows ordinary integers. This uses the octave of $X$ itself as the level. The notation $j$ in N5011 uses the level of an earlier input.

For fixed $0<c_0<C_0$ let $c_0\sqrt j\le G\le C_0\sqrt j L^2$ be an integer. Define
$$
 V_{-1}=\lfloor X/3^G\rfloor,\quad V_i=3^{iG}X\quad(i=0,1,2),\qquad
 E(U)=(c(U),c(3^G U-1)).
$$
Call $(0,1)$ positive and $(1,0)$ reverse. Set $\alpha=\log_2 3$, $\rho=1-\alpha/2$, $H=L^{-5}$, $P=\sqrt j/L^5$. Use **all** positive integer pairs $(m,\ell)$ with
$$
          |m-G/\rho|\le P,\qquad H\le|\alpha m-\ell|\le 2H.          \tag{1}
$$
There are $\gg \sqrt j/L^{10}$ for each sign of $\alpha m-\ell$, by [the convergent argument](SpacedReturns.md#many-choices-of-lag-with-uniform-errors). It works on any interval of $m$ of this length. For example use the largest convergent denominator at most $j^{1/4}$, which is at least a fixed positive power of $j$ by the linear forms bound. On each complete block the grid error is at most the reciprocal denominator. The same proof permits $H=j^{-\theta}$ for any sufficiently small fixed $\theta>0$, with the count $\gg PH$.

Put $v=X\bmod 2^s$, $Q=2^s3^a$. For $y$ in the octave let $\Pi_v(y)$ round down on the progression given by the selected class of its tile and the bits $v$. Take **both** directions $d=1,-1$. Define the integer starts
$$
             U_{d,m,\ell,k}=\Pi_v(3^{dm}2^{-d\ell}X)+kQ,\qquad
                        0\le k<K .                                  \tag{2}
$$
An undefined rounding or leaving the destination tile is counted as an exception.

**Simultaneous conclusion.** Outside a fraction $O(L^{-2})$ of the whole sample the following hold. For at least $(1-L^{-2})K$ common choices of $k$, every pair (1) and both directions give
$$
 E(X)=(c(V_0),c(V_1)),\qquad
 E(U_{d,m,\ell,k})=(c(V_d),c(V_{d+1})).                            \tag{3}
$$
Each pair of bits is shared by the full families with initial exponents $0\le i\le r$ and $G\le i\le G+r$, respectively, integer perturbations $|e|,|f|\le2^r$ and starts $3^i(U+e)+f$ at the corresponding center $U$. All these centers lie in the sample and have the same $s$ low bits. Within one direction their relative log displacements have absolute size in $[H/2,3H]$, and both sides occur.

Moreover the high start at $X$ and low start at $U_{1,m,\ell,k}$ meet with the high path taking $\ell$ more steps and having $m$ more adjusted odd departures. The same holds for the high start at $U_{-1,m,\ell,k}$ and low start at $X$. Here the adjusted count includes the initial exponent of three. These statements include any of the corresponding family members. The meetings occur before either trajectory first reaches $[1,2^{3j/4}]$. Consequently the landing records also agree with the given shifts at any lower floor they reach.

Thus for a positive $X$ the two possible direct returns have the following exact tests, outside the exceptions.

* In direction $+1$ they are all reverse precisely when $c(V_2)=0$.
* In direction $-1$ they are all reverse precisely when $c(V_{-1})=1$.

These equivalences refer to the common good choices of $k$. Each qualifying direction gives $\gg 2^{b_*}\sqrt j/L^{10}$ distinct reverse centers **on each side**, all with just one join. For different pairs in a direction the log phases differ by at least an inverse power of $j$ by the linear forms bound. The rounding and the entire $KQ$ translation cost only $2^{-j+o(j)}$ in log coordinates. Within a pair different $k$ are distinct.

## 2. Proof of the simultaneous comparison

### Common low bits handle the neighborhoods

For any center with the same $s$ low bits as $X$, run the two families separately for $s$ steps. Their internal alignment at that date is a test only of these bits. Use [N5010 (1)](AffineFamilies.md) on $X$ and $3^GX$, with the two sets of perturbations. The log offset on the high side is $O(G+r+1)$, the log number is $O(r+1)$ and the exponent spans are at most $r$. The probability that either family has not collapsed to a single state and adjusted count is
$$
       O\left(\frac{1+r+\sqrt{(G+r+1)(r+1)}}{\sqrt s}\right)
                               =O(L^{-6}).                            \tag{4}
$$
The $s$ low bits are almost uniform by the odd stride and tile lengths. The bit test includes the base starts $X,3^GX$ and $3^GX-1$. Pay (4) just once. After this it is enough to treat the unperturbed starts at powers $0,G$.

### One fixed translation index

Discard a relative $O(H)$ near the octave ends, so every argument of $\Pi_v$ is inside. Cut each source tile at the preimages of the tile boundaries for all the maps $x\mapsto 3^{dm}2^{-d\ell}x$. Also remove the portions mapping within $2KQ$ of a boundary, including the source boundaries. There are polynomially many cuts per source tile, since the slopes are bounded above and below by positive constants. Discard the pieces of length smaller than $2^{\eta j/2}$. All these further losses are exponentially small by counting the selected progression. Source and destination classes are fixed within each remaining piece.

Fix $k$ for now. Each $U$ in (2) separately has low bits through $w\le 6s$ with probability at most a constant times uniform for any test, up to exponentially small error. To see this for $w\ge s$, condition on $v$. The source and destination lists now both have spacing $Q$. The map between the list indices has the form $i\mapsto\lfloor \lambda i+\zeta\rfloor+k$ with $1/2<\lambda<2$. Each output has at most three preimages and the output index interval has comparable length. After division by $2^s$ the output stride is odd. Counting its residues proves the assertion, since $v$ itself is nearly uniform on the piece. The unperturbed high starts have the same bound by odd lifting. For $V_{-1}$ condition on $X\bmod 3^G$, so division after rounding down again gives an odd stride. No joint uniformity is claimed.

Take $W=4s$, which eventually exceeds $s+\ell$ for every (1). Expose $X$ modulo
$$
                   R=2^W3^{a+M},\qquad M=\max(G,\max m).
$$
Write $X=Rz+x_0$ with $0\le x_0<R$. The quotient $z$ ranges through consecutive integers on the piece. For a candidate with direction $d$, increasing the input by $R$ increases the rounded output by
$$
                  2^{W-d\ell}3^{a+M+dm}.
$$
This is an integer multiple of $Q$ even for the negative direction. The formula follows by using the fixed rounding class on the whole piece, extending that same affine rounding rule when computing the intercept at $x_0$.

Run $3^{iG}U$ for $W-d\ell$ steps, $i=0,1$. Also run each $V_l$ for $W$ steps. All parities are fixed. The resulting forms in $z$ have odd slopes $3^A$ with
$$
 A=a+M+dm+iG+K_{W-d\ell}(3^{iG}U)
 \quad\text{or}\quad A=a+M+lG+K_W(V_l),
$$
where $K_t$ counts odd inputs. The floor in $V_{-1}$ uses $M\ge G$. Each intercept has log absolute size $O(b_*+s)$, by the size of $R$, the rounding error, $kQ$ and the elementary step bound, also for a signed intercept.

Group the forms by $l=d+i$, including the corresponding $V_l$. All counts differ from half their respective duration by at most $C\sqrt{W\ln j}$ except on probability $O(j^{-5})$, by the marginal bit bounds, binomial tails and a polynomial union. Within each group the exponent spread is $O(P+\sqrt{W\ln j})$, since
$$
                     |m-\ell/2-G|\le \rho P+H .
$$
The log number of forms is $O(\ln j)$. The quotient has at least $2^n$ terms with $n=\lfloor\eta j/4\rfloor$. Apply N5010 again for $n$ steps. The probability of any surviving distinct forms within a group is
$$
    O\left(\frac{1+P+\sqrt{W\ln j}+\sqrt{(b_*+s+\ln j)\ln j}}{\sqrt n}\right)
                                =O(L^{-5}).                           \tag{5}
$$
There are just four groups. This bound holds after averaging the exposed classes. On agreement the value and exponent of the slope coincide. With $t=W+n$ this gives
$$
 T^{t-d\ell}(3^{iG}U)=T^tV_{d+i},\qquad
 dm+iG+K_{t-d\ell}(3^{iG}U)=(d+i)G+K_t(V_{d+i}) .
$$
Use $d=1,i=0$ and $d=-1,i=1$ for the two exact joins. Equation (4) transfers them to the prescribed neighborhoods before the meeting. Halving keeps every start above the stated floor up to these dates, since their log sizes are $j-o(j)$ or larger and $t+\ell<j/5$ eventually.

Average (5) over $k$ and use Markov's inequality at $L^{-2}$. This costs $O(L^{-3})$ beyond the common exceptions, without a union bound over the $K$ translations. This proves the simultaneous conclusion.

## 3. One failure forces the one-join test on a short list of gaps

Use dyadic $M\le j<2M$. Here $M$ is the band parameter, no longer the auxiliary exponent in §2. For the sufficiently small constant $\nu$ of [N5013 §1](LogSpectrum.md#1-an-unrestricted-form-of-the-endpoint-test), put
$$
   D_M=\lfloor\nu\sqrt M\rfloor,\qquad
   q_M=\lceil 2\log_2\ln M\rceil,\qquad
   G_k=2^kD_M\quad(0\le k<q_M).
$$
Use the sample of §1 with arbitrary class choices on each tile, even different choices for each $k$. For $G=G_k$ let $P_{j,k}$ count the **fraction of all starts** with a positive pair, all the conclusions of §1 and an adjacent reverse in at least one of the two directions. The chosen direction must work for every allowed lag and the common good indices $k'$ of (2), on both sides of the start. Then
$$
  \boxed{\quad\text{one permanent failure}\quad\Longrightarrow\quad
      \sum_{M\ {\rm dyadic}}\frac1M
       \sum_{j=M}^{2M-1}\sum_{k=0}^{q_M-1} 2^{-k}P_{j,k}=\infty .\quad}       \tag{6}
$$
In particular an upper $O((\ln M)^{-1-\epsilon})$ for the expression per band suffices. The largest allowed gap is $O(\sqrt M(\ln M)^2)$. We do not assert (6) for the first gap alone.

### Transferring the required bits

Work first with $F(y)=c(\lfloor2^y\rfloor)$. On $[j,j+1)$ all four bits $F(y+i\alpha G)$, $-1\le i\le2$, can be compared simultaneously with $c(V_i)$ for the selected sample, with error $O(L^{-6})$ and bounded change of density. Here are details.

Take a uniform real $x\in[2^j,2^{j+1})$, change to its log coordinate at a bounded density cost, and round $x$ down to $X$ on its tile's progression modulo $3^a$. Ignore an exponentially small boundary fraction. Each representative has the same cell length $3^a$, so this gives the prescribed sampling up to exponentially small error. In the comparison one may generate a uniform representative and independent uniform $u\in[0,3^a)$, taking $x=X+u$. For each fixed $u$ and $i=0,1,2$ the difference between $\lfloor3^{iG}x\rfloor$ and $V_i$ is a fixed offset of log size $O(1+a+G)$. For $i=-1$ first split the progression by $X\bmod3^G$ so the offset is fixed again. In each comparison the base has odd stride and exponentially many terms per tile. N3330 at gap zero bounds disagreement by
$$
              O\big(\sqrt{(1+a+G)/j}\big)=O(L^{-6}).
$$
Integrate in $u$ and sum the four costs. The same reasoning with ordinary integers and one extra offset of size one transfers the pair in N5013 (3) to the continuous test below.

### Doubling pays for a third bit

For $t>0$ let $B_M(t)$ be the mean of $|F(y+t)-F(y)|$ on $[M,2M)$, and $C_M(t)$ the probability of an alternating triple at $y,y+t,y+2t$ there. For three bits $a,b,c$,
$$
        2{\bf1}_{a=c\ne b}=|a-b|+|b-c|-|a-c|.
$$
Thus $B_M(t)=C_M(t)+B_M(2t)/2+O(t/M)$. Put $t_0=\alpha D_M$ and iterate:
$$
 B_M(t_0)\le\sum_{k<q_M}2^{-k} C_M(2^k t_0)
                 +2^{-q_M}+O(q_M/\sqrt M).                          \tag{7}
$$
The last two terms are summable over dyadic bands. By N5013 (3) and the preceding transfer, one failure forces $\sum_M B_M(t_0)=\infty$.

For $t=\alpha G_k$ a $010$ triple gives the positive edge starting at $y$, with the next edge reverse. A $101$ triple gives the positive edge starting at $y+t$, with the preceding edge reverse. Translating the second test back to the band loses $O(t/M)$ at the ends. A positive edge can arise at most twice. Use the four-bit transfer and §1 to obtain
$$
          C_M(t)\ll M^{-1}\sum_{j=M}^{2M-1}P_{j,k}
                           +(\ln M)^{-2}+t/M.
$$
The weights in (7) have bounded sum. This proves (6). The argument makes no assumption that a small fraction of all inputs is a small fraction of the switches.

**What remains.** Many reverse starts can share a single cause. After selecting a direction, every one of their outcomes is prescribed by a single alternating triple. A proof that prices them as independent rare events would need a different input. We have no bound of the required size for the alternating triples. [The finite checks](check_direct_reverses.py) test the identities, the two rounding directions and the common-clock slopes on entire arithmetic progressions.
