# A necessary gap for two opposite intervals

**Written proof for independent review under [N5011](EndpointBoxes.md).** Use the shortcut map $T$ and any label $c$ with $c(Tx)=c(x)$. Let $X>2^{r+1}$ with integers $r\ge4$ and $G>0$. Suppose for every $0\le i\le r$ and $|e|,|b|\le2^r$,
$$
            c(3^i(X+e)+b)=0,\qquad c(3^{G+i}(X+e)+b)=1 .             \tag{1}
$$

Then **$G\ge2r+2$**, with no probabilistic input. More generally, for the level and tile progressions of [N4953](TileChoice.md), the fraction of centers satisfying (1) has the upper bound
$$
                 O\left(\min\left(1,\frac{G-2r}{\sqrt j}\right)\right)
                 \qquad(G\ge2r+2).                                  \tag{2}
$$
This part uses [N3330](https://research-crafter.com/p/collatz/map?step=N3330). Both results hold after reversing the two labels. In particular the contributions to the N5011 series from any levels with $G-2r=O(\sqrt j/(\log j)^{1+\epsilon})$ are summable for fixed $\epsilon>0$. In N5011 the radius exponent $r$ may be much smaller than $G$, so (2) does not settle that test.

## Two runs of twice the length

For either of two consecutive integers $Z$ with $|2^r Z-X|\le2^r$, put $X+e=2^r Z$. For every $0\le q\le r$ choose $b=-2^{r-q}$. Starting from $3^i(X+e)+b$, the first $r-q$ steps halve and the next $q$ inputs are odd. Thus at date $r$ the two starts in (1) give
$$
                         3^{i+q}Z-1,\qquad 3^{G+i+q}Z-1 .
$$
Consequently the entire list $3^a Z-1$ has label zero for $0\le a\le 2r$ and label one for $G\le a\le G+2r$. This already excludes $G\le2r$.

Take $G>2r$ and write $g=G-2r$. The last zero and first one are
$$
                  V=3^{2r}Z-1,\qquad 3^g V+(3^g-1).
$$
They cannot have an aligned meeting. For the fraction estimate choose $Z=\lfloor X/2^r\rfloor$. On each N4953 level-$j$ tile in the selected class, $X$ runs over a progression of odd stride $3^{3h/2}$ with at least $2^{c j}$ terms for a fixed $c>0$. Here $G,r=O(\sqrt j)$. For $t=\lfloor cj/2\rfloor$, the low $r+t$ bits of $X$ are uniform up to exponentially small total variation error. Thus the low $t$ bits of $Z$, and then of $V$ by the odd slope, have the same property. The affine estimate of N3330 bounds the proportion avoiding an aligned meeting through $t$ by
$$
                 O\left(\frac{g+\sqrt{\log(2+3^g-1)}}{\sqrt t}\right),
$$
which proves (2).

## The first disjoint case is impossible too

Let $G=2r+1$. Of the two consecutive $Z$ choose one congruent to $0,2,3,5$ or $7$ modulo eight. This is possible since the three missing classes $1,4,6$ have no consecutive pair. Use just the success at $i=r,b=-1$ and the failure at $i=0,b=2^{r-4}d$ with $d$ from the table below. After $r-4$ steps these have values
$$
             W-1,\qquad 243W+d,\qquad W=16\cdot3^{2r-4}Z.
$$
The first arm has taken only odd steps and the second only even steps to this date. We have $W\equiv16Z\pmod{128}$ because $3^{2r-4}\equiv1\pmod8$. Writing $W=128v+16z$ with $z=Z\bmod8$, direct iteration gives the same value on both arms after the following additional steps.

| $z$ | $d$ | Steps | Common value |
|---:|---:|---:|---:|
| 0 | $-15$ | 7 | $2187v-1$ |
| 2 | $-16$ | 7 | $729v+182$ |
| 3 | $-16$ | 6 | $486v+182$ |
| 5 | $16$ | 7 | $243v+152$ |
| 7 | $-16$ | 6 | $486v+425$ |

Since $|d|\le16$, every move used is allowed in (1). The resulting equality contradicts the two different labels. [The affine checker](check_interval_gap.py) verifies the table on full progressions, as well as the two-run formula on small examples.
