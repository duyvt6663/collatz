# Large finite jumps occur even without assuming a failure

**Written obstruction for independent review under [N4735](https://research-crafter.com/p/collatz/map?step=N4735).** Use the shortcut step $T$, the first time $D$ to one (possibly infinite) and the list of all integers prime to three in $[aH,bH]$, for fixed $1/2<a<b\le1$. Put $L=\log_2 H$ and $D_M=\min(D,M)$.

**The threshold in the finite test matters.** At every sufficiently large $H$, for each of the two gap patterns $(1,2)$ and $(2,1)$, there are
$$
                       \gg H^{0.4456557}
$$
triples $x<y<z$ of consecutive list entries with that pattern and
$$
  D(y)\le1.574L,\qquad
  D_M(x)-D_M(y)>0.89L,\qquad D_M(z)-D_M(y)>0.89L
                    \quad (M\ge2.47L).
$$
Thus even if Collatz holds, the finite $o(H^{0.445})$ upper bound of [the neighbor test](LandingPairs.md) cannot hold for $A\le0.89\log_2 H$ on the chosen scales. Restricting to either sign or to differences of one or two separately does not remove the obstruction. At the larger count exponent $0.5000625$ the conclusion holds with $0.80L$ replacing $0.89L$ and $D(y)\le1.644L$. The true permanent-disagreement upper bound and the finite test with sufficiently larger $A$ are open. This proof does **not** show that any of the slower neighbors fails.

## A fast middle value

Put $u=0.557$ (or $u=0.625$ for the second assertion), $R=H^u$ and $k=(1-u)L+O(1)$ an integer. Choose $(r,k\bmod6)$ equal to $(3,5)$ or $(7,1)$. Take
$$
         m\equiv535\bmod576,\qquad y=(2^k m-2^r)/3
$$
with $y$ in a fixed strict inner band $[a'H,b'H]$. We can arrange
$$
 D(m)\le2.03\log_2 R+O(1)
$$
for $\gg R^{0.8001}$ distinct $m$. Indeed choose a fixed sufficiently large odd unit $r_0=(2^{6j+2}-1)/3$ reaching one. Use [the bounded-time estimate](Clock.md#bounded-time-error) at $c=2.03$ at a small fixed multiple of $R$. Place its odd leaves in the prescribed interval for $m$ as in [the class placement argument](Pressure.md#placing-the-starts-in-the-exact-class). Choose the small multiple so the entire factor-$2^{64}$ leaf interval lies below the cutoff for the [bounded-multiplicity construction](Local.md#a-bounded-multiplicity-construction) with one row A. This is possible uniformly, since $H/2^k\asymp R$ and one may use any fixed relative width strictly between zero and $b'/a'-1$. Placement has bounded multiplicity and adds bounded time since $m$ and the leaf have comparable sizes. The fixed root costs bounded time too.

## Both neighbors start with long runs of odd steps after a fixed prefix

We have $m\equiv4\pmod9$, so $y$ is an integer. The first choice gives $y\equiv1\pmod3$ and the second $y\equiv2\pmod3$. Thus the gap patterns are $(2,1)$ and $(1,2)$ respectively. The inner band leaves room for both neighbors. The center has exactly $r$ initial halvings, followed by one odd step and $k-r-1$ further halvings to $m$.

For either neighbor $w$, after $j$ initial steps it has the form $2^{k-j}m+c$ shown below. Compute the next $t$ parities from the offset $c$ by the same shortcut formulas extended to integers. In each case this gives $T^t c=-1$ with $h$ odd inputs.

| $r$ | Neighbor $w$ | $j$ | $c$ | $t$ | $h$ | $K=k-j-t+h$ |
|---|---|---:|---:|---:|---:|---:|
| 3 | $x=y-2$ | 2 | $-3$ | 3 | 1 | $k-4$ |
| 3 | $z=y+1$ | 1 | $-2$ | 1 | 0 | $k-2$ |
| 7 | $x=y-1$ | 1 | $-65$ | 25 | 12 | $k-14$ |
| 7 | $z=y+2$ | 2 | $-30$ | 8 | 2 | $k-8$ |

For $k>26$ the positive trajectory therefore reaches $3^h 2^{k-j-t}m-1$ at step $j+t$. This follows by induction since the high part remains even before every step in that prefix. The remaining $k-j-t$ steps are odd by $T(2v-1)=3v-1$. Hence
$$
              T^k y=m,\qquad T^k w=3^K m-1 .
$$
All paths stay above one through date $k$ by size. At input dates $26\le i<k$ each neighbor uses only odd steps, while the center uses only even steps. Thus at every date from 30 through $k$ the two odd counts on either edge differ by at least two. In particular $D(y)\le(1+1.03u)L+O(1)$.

## How quickly can either neighbor get back down?

Write $s=3^K m-1$ for either neighbor's state after $k$ steps. Let $J$ be its first entry at or below $R$ and $h_i$ the number of odd inputs by time $i$ from $s$. For fixed $K$, a length-$i$ parity word specifies at most one residue of $m$ modulo $2^i$. Indeed identical words force $2^i$ to divide $3^{K+h_i}$ times the input difference in $m$. Take $B=\lfloor\log_2 R\rfloor$, $p=0.24$, $\lambda=p/(1-p)$ and $\alpha=\log_2 3$.

Except for $O(R^{\mathcal H(p)})$ integers $m$ in the entire interval, $h_B\ge pB$, by the elementary binomial bound. Here $\mathcal H$ is binary entropy. The same exception bound covers $J\le B$. Indeed at a crossing $i\le B$ we have
$$
        R\ge T^i s\ge 3^{h_i}s/2^i,\qquad
        h_i\le i/\alpha-K+O(1)
$$
since $s\asymp 3^K R$. A word accounts for $O(R2^{-i})$ possible $m$. Weighting each word by $\lambda^{h_i}$ bounds the total for crossing times $i\le B$ by
$$
 \ll R\lambda^K\sum_{i=0}^B
       \left(\frac{1+\lambda}{2\lambda^{1/\alpha}}\right)^i
 \ll (1+\lambda)^B\lambda^{K-B/\alpha}
 \ll 2^{B\mathcal H(p)} .
$$
The ratio exceeds one since $\sqrt\lambda>\lambda^{1/\alpha}$. For the last inequality, each $K$ satisfies $\alpha(K+pB)\ge B$ for large $H$, since $1.5849(1-u+pu)>u$. Thus, outside these exceptions, any finite $J$ satisfies
$$
                      J\ge\alpha(K+pB)-O(1). \tag{1}
$$

## The remaining time still costs almost twice the log of the scale

Suppose $J\le 3L$ and write $w=T^J s$. The first-crossing condition $T^i s>R$ for $i<J$ gives
$$
  1\le\frac{2^J w}{3^{h_J}s}
    =\prod_{0\le i<J,\ T^i s\ {\rm odd}}(1+1/(3T^i s))
    \le \exp(J/(3R)).
$$
For fixed $(w,J,h_J)$ this pins $m$ to an interval of length $O(L)$ since $s=3^Km-1$, $m\asymp R$. Hence one $w$ accounts for only $O(L^3)$ original $m$.

The number of $w\le R$ prime to three with $D(w)\le1.99\log_2 R$ is $O(R^{0.799871})$. Indeed use [the upper weights](Boundary.md) in the [single-target estimate](Fast.md#proof-of-the-upper-bound) with target one. For odd $w$ the bound is $O(R^{0.217}2^{0.2929\cdot1.99\log_2 R})$. For $w=2^d w'$ with $w'$ odd take the size reduced by $2^d$ and deadline reduced by $d$, and sum geometrically. This estimate uses the whole interval, without a starting residue restriction. All our $w$ are prime to three since $s$ is, and $T$ preserves this property.

Removing $O(L^3R^{0.799871}+R^{\mathcal H(p)})=o(R^{0.8001})$ possibilities for **each** neighbor leaves $\gg R^{0.8001}$ centers. Here $\mathcal H(p)<0.8$. For every remaining center the two neighboring times are bounded below by
$$
        k+\alpha(K+pB)+1.99\log_2 R-O(1)
$$
using (1). If $J>3L$ or is infinite the same lower bound holds directly. Subtract the upper bound on $D(y)$. Even replacing $\alpha$ by $1.5849$ gives the following leading coefficients.

| $u$ | Count exponent $0.8001u$ | Center time $1+1.03u$ | Time gap $1.5849(1-u+pu)-0.04u$ |
|---|---:|---:|---:|
| $0.557$ | $0.4456557$ | $1.57371$ | $0.891700132$ |
| $0.625$ | $0.5000625$ | $1.64375$ | $0.8070725$ |

The respective gaps above $0.89L$ and $0.80L$ survive capping at $M\ge 2.47L$. [Exact checks](check_finite_neighbors.py) verify the constants, trajectory identities and small parity enumerations. The asymptotic argument is written.
