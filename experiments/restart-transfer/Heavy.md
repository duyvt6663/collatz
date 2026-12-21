# Few anchored candidates can begin with a long run

**Written proof for review.** Use the [list from the last return](Weights.md) at $K\ge2$, with any integer anchor $K<y\le K^{8/5}$. Let $S$ be the entries $x>K$ in that list that are $9\bmod18$ and complete $n$ ordinary rows. We do not require that they reach $y$. Put
$$
 L=1+\lfloor\log_2 y\rfloor,\qquad
 \delta=\log_2\lambda,\qquad \lambda^3=\lambda^2+1,\quad \lambda>1.
$$
For any integer $1\le h\le L$ and $n\ge L$,
$$
 \boxed{\quad
 \#\{x\in S:\nu_2(x-1)\ge h\ \text{or}\ \nu_3(x)\ge h\}
 \ll (1+L/h)^2h^\delta .
 \quad} \tag{1}
$$
The constant is absolute. With $h$ any fixed positive fraction of $L$, this is $O(L^{0.552})$. The two tests detect a long initial A run and a large power of three available for going backward through B. This leaves an open problem even on the short list. The estimate need not be bounded and places no restriction on the number with both valuations small.

## Compare candidates inside one square

Choose one representation for each entry and put
$$
 E=i+2j,\qquad D=i+3j,\qquad \sigma=3^E/2^D,\qquad x=\lceil y/\sigma\rceil .
$$
Both $E,D$ are $O(L)$ since each forward slope is at least $9/8$. Divide the exponent grid into squares of side $1+\lfloor h/4\rfloor$ integer sites. There are $O((1+L/h)^2)$ squares.

Here is a useful general comparison for a fixed reduced rational $\gamma=P/Q\in[0,1]$ with $Q>0$ prime to six. Work within one square and choose **one** prime $p\in\{2,3\}$. For entries with $\nu_p(Qx-P)\ge h$,
$$
 \sigma(Qx-P)=C \tag{2}
$$
is constant throughout the square, once $h>4\log_2(2Q)$. Indeed $|Qx-P-Qy/\sigma|\le Q$. For two entries let $e=E-E'$, $d=D-D'$, with $e_+=\max(e,0)$ and $e_-=\max(-e,0)$, and likewise for $d$. Then
$$
 3^{e_+}2^{d_-}(Qx-P)-3^{e_-}2^{d_+}(Qx'-P)
$$
is an integer divisible by $p^h$. Its absolute value is at most $2Q6^{\lfloor h/4\rfloor}<2^h$, so it vanishes. For the excluded bounded values of $h$ the whole square has $O_Q(1)$ sites.

We use one elementary counting fact from [the binary prefix bound](Counts.md). A set of distinct residues modulo $2^b$ realized by inputs that complete $b$ rows has size $O(2^{\delta b})$. Stop each word when its binary cost first reaches $b$. The cost is then $b,b+1$ or $b+2$. Each such word fixes the residue by its inverse affine map. The number of words of cost $d$ is at most $\lambda^d$, by induction on the last row with costs one and three.

## Two separate counts for (1)

**High valuation of $x-1$.** Take $\gamma=1$, $p=2$. Since $x-1$ is a unit at three, (2) forces $E$ to be constant. The entries in this square have the form
$$
 x=1+2^a t,\qquad a=\nu_2(x-1),\quad t\text{ fixed and odd}.
$$
In fact $a-D$ is fixed. Distinct $a$ lie in an interval of length $h/4$, and their differences are multiples of six, since $2^at\equiv-1\bmod9$ and two has order six modulo nine. Put $b=4+\lceil\log_2(h+1)\rceil$. Omit those with $a+1+b>n$. Since $a<L\le n$, there are at most $b+1$ such entries in the square.

Each remaining entry takes exactly $a$ initial A rows, reaching $1+3^a t$, which is even. Survival forces B next. Its output
$$
 z_a=9(1+3^a t)/8
$$
completes $b$ more rows. For distinct surviving $a,a'$ the valuation of $z_a-z_{a'}$ is $\nu_2(a-a')-1<b$, using $\nu_2(3^m-1)=2+\nu_2(m)$ for positive even $m$. The latter follows by squaring from $3^2-1=8$ and factoring off odd powers. Thus the outputs are distinct modulo $2^b$, and there are $O(2^{\delta b})=O(h^\delta)$ by the prefix bound. The omitted $O(\log(2h))$ entries fit the same estimate.

**High valuation of $x$.** Take $\gamma=0$, $p=3$. Every entry is odd, so (2) now forces $D$ to be constant. Comparing two entries, the larger is the smaller multiplied by $3^{|E-E'|}$. Their difference has valuation at most $2+\log_2 h<b$ (for an odd exponent the valuation is one). Apply the prefix bound directly to these entries. Here $b\le n$ for all sufficiently large $L$ as $h\le L$, and the finitely many small $L$ are harmless. Summing both estimates over the squares proves (1).

## Repeating patterns and distinct paths

More generally take any fixed nonempty row word $U$ of length $l$, binary cost $D_0$ and ternary cost $E_0$. Let $\gamma=P/Q$ be its rational affine fixed point. The composition has the form $(3^{E_0}x-c)/2^{D_0}$ and $0\le c\le3^{E_0}-2^{D_0}$ by the two inverse formulas. Thus $\gamma\in[0,1]$ and the reduced denominator is prime to six. The cyclically shifted fixed points have the same properties. Each is legal for its next row in the sense of residues modulo powers of two. Indeed each is obtained by applying the inverse branch $v\mapsto(2v+1)/3$ or $v\mapsto8v/9$ to the next fixed point, hence is odd or divisible by eight respectively.

For $1\le h\le L$ and either prime $p=2,3$, consider entries with $\nu_p(Qx-P)\ge h$. Suppose
$$
 n\ge l\left\lfloor\frac{\log_2(Qy)}{D_0}\right\rfloor
          + B,\qquad B=D_0+3+\lceil\log_2(h+1)\rceil .
$$
They can be covered by $O_U((1+L/h)^2 h^\delta)$ **chains**. On one chain each earlier entry reaches each later one by a whole number of copies of $U$. This bounds the number of chains only, as a long periodic segment can supply many entries on the same chain.

To prove this, fix one square as in (2), and write
$$
 \nu_2(Qx-P)=qD_0+r,\quad 0\le r<D_0.
$$
The initial $q$ copies of $U$ are legal by agreement with the fixed point modulo $2^{qD_0}$. Each row consumes precisely its binary cost in this congruence. After these copies the state
$$
 z=\gamma+\frac{C}{Q}2^{D-qD_0}3^{qE_0-E}
$$
completes at least $B$ further rows by the displayed depth bound. Group by $r$. Then $D-qD_0$ is constant by (2), so $z=\gamma+V3^t$ for fixed $V$ with $\nu_2(V)=r$ and integer $t=qE_0-E$. The range of $t$ has length at most $h/2$ since $E_0\le D_0$ and $D-D'=(q-q')D_0$. Distinct $t$ give outputs whose difference has valuation at most $r+2+\log_2 h<B$. Thus there are $O_U(h^\delta)$ outputs by the prefix bound.

Equal outputs give the claimed chain. Inverting $q$ full copies is unique. If $q\ge q'$, applying $q-q'$ copies to the first entry reaches the second. Finally sum over the $D_0$ choices of $r$ and the squares.

The [integer checks](check_heavy.py) exercise the comparisons and the periodic chains on five words. They include 41 entries in the two special comparisons, 260 pairs reaching the same endpoint after complete periods and 407 pairs with separate endpoints. The estimates above are written proofs.

## If the entries really reach the anchor

For a genuine predecessor chain use the actual exponents $E,D$ for the remaining path to $y$. They decrease strictly as one moves along it, so only $O(1+L/h)$ squares are visited. This gives a stronger conclusion without any continuation assumption at $y$.

Fix a reduced rational $\gamma=P/Q\in[0,1]$ with $Q$ prime to six and $4\log_2(2Q)<h$. For a fixed prime $p\in\{2,3\}$, mark the return entries with $\nu_p(Qx-P)\ge h$. Between any two marked entries in one square the actual word must fix $\gamma$. Indeed, the segment from $x$ to $x'$ acts by an affine map of slope $\sigma/\sigma'$, and (2) gives $x'-\gamma=(\sigma/\sigma')(x-\gamma)$. The fixed point is legal along its word by the cyclic inverse argument above. Its deterministic row sequence has a shortest period dividing the word length. Thus within one square all the marked entries lie along repetitions of this one period, or there is at most one mark if no legal word fixes $\gamma$.

In particular for $\gamma=1$ and $\gamma=0$ the words would consist of A alone or B alone, respectively. Neither can lead from one return to a later return. Hence the bound in (1) improves to $O(1+L/h)$ on genuine lists even at depth zero. Bounded $h$ follow from the $O(L)$ bound on the total number of rows by strict growth.
