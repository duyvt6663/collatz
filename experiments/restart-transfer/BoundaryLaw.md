# Local boundaries and the cost of long constant colors

**Analytic lemma for review.** This is about the limiting coalescing Brownian system of [N5499](RankLaw.md). There is no assertion about the error of the integer approximation. We derive the fixed-interval kernel here to specify whether to count cells or their boundaries, then use [FitzGerald, Tribe and Zaboronski, Corollary 7](https://arxiv.org/pdf/2107.14504#page=18) for an explicit rate. The estimates for local constraints in the presence of the two long intervals are in §§3–5.

## 1. The process and one-color probabilities

Use standard Brownian motions, with variance rate one, starting from every point of the real line and moving independently until they meet, after which they coincide. As in [W2472 §2](https://research-crafter.com/p/collatz/docs/W2472), use a countable dense set, then extend by right limits at fixed time. On each compact interval of length $L$ the mean number of distinct terminals at time $t>0$ is $1+L/\sqrt{\pi t}$ by refinement and the two-point reflection formula. Boundaries between the intervals of constant terminal are consequently locally finite, and fixed points are almost surely not boundaries. Write $\Xi_t$ for these **uncolored** boundaries in the initial coordinate. For deterministic times $0<s<t$ we have $\Xi_t\subseteq\Xi_s$ almost surely since equality persists.

Give distinct terminals at time one independent labels of fixed strictly positive probabilities. There can be more than two colors. Put
$$
 P_z(L)=\mathbb E\,z^{1+\#(\Xi_1\cap[0,L])},\qquad 0<z<1.
$$
This is the probability that an interval carries only a specified color of probability $z$. It is unchanged if a family of colors of total probability $z$ is allowed. The rate $\Gamma$ from W2472 §3 satisfies
$$
 \begin{aligned}
 P_z(L)&\asymp_z e^{-\Gamma(z)L},\\
 \Gamma(z)&=\frac{\operatorname{Li}_{3/2}(4z(1-z))}{4\sqrt\pi}
      +{\bf1}_{z<1/2}\sqrt{-\ln(4z(1-z))}.                           \tag{1}
 \end{aligned}
$$
Here $\operatorname{Li}_{3/2}(w)=\sum_{n\ge1} w^n/n^{3/2}$ and all logarithms in the probabilistic estimates are natural. The thinning parameter of the cited paper is $1-z$. The extra factor $z$ for the first cell matters for probabilities but does not change the rate.

## 2. The kernel and local repulsion

We give the details needed to use the cited asymptotic and to control two very close boundaries. For ordered distinct $x_1,\ldots,x_{2n}$ the probability of no boundary in each of the intervals $[x_{2i-1},x_{2i}]$ is the Pfaffian of the antisymmetric matrix with upper entries
$$
            F_t(x_j-x_i)=\operatorname{erfc}((x_j-x_i)/(2\sqrt t)).
$$
Indeed the event asks for equality of the terminal of each paired start. In each Pfaffian term the variables are paired without reuse, so it solves the backward heat equation of independent Brownian coordinates, with remaining time as argument. Stop at the first collision of adjacent starts or expiration of time. At collision the two equal rows, apart from their mutual entry one, give the smaller Pfaffian with these two indices deleted. The event reduces in exactly the same way, by order even when the touching paths were in different pairs. The other paths still have the coalescing law after deleting the common path. At expiration without collision the value is zero. The formula follows by induction and bounded stopping, first stopping short of expiration and then passing to the limit. The base is reflection for two paths. Touching test intervals follow by continuity at deterministic points.

For $n$ disjoint mesh intervals $[y_i,y_i+h]$ write $A$ for this matrix on their endpoints and $J$ for diagonal blocks $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Inclusion-exclusion gives $\operatorname{Pf}(J-A)$ for a boundary in every interval. Equivalently start with $A-J$ and change each pair of rows to the first row and the first minus the second, with the same column change. The block determinant $-1$ pays for the sign. Divide every second row and matching column by $h$. This gives the joint occupation probability divided by $h^n$. The diagonal upper entry is $(1-F_t(h))/h$. For $i<j$, writing $d=y_j-y_i$, the off-diagonal block is
$$
 \begin{pmatrix}
 F_t(d)&(F_t(d)-F_t(d+h))/h\\
 (F_t(d)-F_t(d-h))/h&(2F_t(d)-F_t(d+h)-F_t(d-h))/h^2
 \end{pmatrix}.
$$
All entries are bounded by a constant depending on $t$ uniformly in the mesh. The limit is the derived kernel (8)–(9) of the [cited paper](https://arxiv.org/pdf/2107.14504#page=9), with scalar part $K_t(x,y)=-\operatorname{erf}((y-x)/(2\sqrt t))$ and the Gaussian density of variance $2t$ in (9).

In particular the $n$-point factorial density of $\Xi_t$ is the Pfaffian of this limiting block matrix. To see the passage to densities, count occupied cells of refining dyadic meshes. These counts increase to the counts of actual points on compact intervals, and the normalized Pfaffians converge off the diagonals. Hadamard's bound on their squares gives a bound $(C_t\sqrt{2n})^n$ for the Pfaffians. It justifies integration and the expansion with coefficients $(-(1-z))^n/n!$ on every fixed compact interval. Thus $P_z(L)/z$ is exactly the Fredholm Pfaffian in Corollary 7 with time one and parameter $1-z$. This proves (1).

For each fixed number of positions the density on $0<t\le1$ is at most $C t^{-C}$. If a specified collection of **disjoint pairs of indices** have distances $d_i\le1$, the bound improves to
$$
                            C t^{-C}\prod_i d_i .                    \tag{2}
$$
Subtract the even row of one position in each pair from the even row of its partner, and do the same to the columns. This preserves the Pfaffian. The even rows have smooth entries including across coincidence, with derivatives bounded by a power of $1/t$. Between two changed indices use the mixed derivative. Only the odd-odd block has the sign jump. Thus each changed index pays its own distance factor in every Pfaffian term.

## 3. Local constraints with a long pure interval on each side

Let $r\to\infty$. Fix a central compact interval $[-S,S]$, and desired colors of probabilities $a,p$ on the left and right sides, respectively. Write
$$
                 Q(r)=P_a(r)P_p(r).
$$
Let $B$ require a bounded number of specified distinct boundaries in given short intervals of the line, possibly outside $[-S,S]$. The intervals can overlap. Let $V$ be the bound obtained by integrating (2) on the specified positions, omitting the time factor. We may add a fixed number of alternative configurations and sum their bounds. In particular a single interval of length $s$ costs $O(s)$, and requiring a boundary within $s$ of a point and another distinct one within $d$ of that point, $s\le d\le1/2$, costs $O(sd^2)$. Multiply these costs for disjoint groups of positions.

Choose a sufficiently large fixed $H$ depending on the label probabilities. Suppose that on each of
$$
               [-r+H,-S],\qquad [S,r-H]
$$
the total length of wrong color is at most $\eta=e^{-Hr/2}$. Denote this condition by $U$. Then
$$
                          \Pr(B,U)\ll V Q(r).                        \tag{3}
$$
Constants can depend on $S,H$, the number of intervals and a fixed bound on their lengths, but not on their locations, or the small distances within them. We will also use (3) with boundedly many extra specified paths. In that case the probability on the left of (3) may be weighted by any fixed exponential of the maximum displacement of the specified paths up to time one. Requiring in addition a displacement of at least $b>0$ through time $0<\tau\le1$ on any of these paths improves the bound by a factor tending to zero as $\tau\downarrow0$ at fixed $b$. We prove these assertions next.

**Displacements on the local event.** Include the closed intervals carrying $B$, the central compact and the specified points in a union of bounded total length with boundedly many endpoints. Give paths from this set priority in the coalescing construction. Denote by $M$ the maximum absolute displacement of these endpoints and specified paths, and by $M_\tau$ that up to time $\tau$. We have at most a bounded number of tagged paths. By order their motion bounds the displacements of other paths of the priority intervals up to an additive constant. If $B$ holds, the same uncolored boundary conditions hold at every earlier positive dyadic time by nesting. The probability of these conditions at time $s$ is at most $C s^{-C} V$ by §2.

On $[0,\tau]$ split into $[2^{-j-1}\tau,2^{-j}\tau]$, $j\ge0$. For $M_\tau>b$ at least one tagged path has a displacement from the beginning of one interval exceeding $c b\,2^{-j/4}$ for a sufficiently small absolute $c$. Given the past there, the marginal motion is Brownian, even if it has coalesced. By reflection and the preceding bound,
$$
 \Pr(B,M_\tau>b)\le C V\sum_{j\ge0}
 (2^{j+1}/\tau)^C\exp(-c' b^2 2^{j/2}/\tau).                          \tag{4}
$$
In particular $\mathbb E[{\bf1}_B e^{D M}]\ll_D V$ for every fixed $D$. With $M_\tau>b$ inserted the bound is $o_{\tau\downarrow0}(V)$ by Cauchy–Schwarz and (4).

**An independent interval.** On a standalone interval of length $l\le 2r$, the probability of wrong length at most $\eta$ for desired color probability $z=a$ or $p$ is $O(P_z(l))$. As in [BoxTails §3](BoxTails.md), use an independently shifted grid of spacing $s=e^{-Hr/4}$. Conditional on a nearly pure field, the probability the grid sees a wrong point is at most $\eta/s$. The expected excess of the continuum terminal count over the grid count is $O(s+ls^2)$ for $l\ge s$ by the adjacent reflection formula. The two errors are $O(P_z(l))$ by (1) for $H$ sufficiently large. Bounded lengths need only the trivial bound.

**Intervals next to the priority paths.** Conditional on the priority paths, remove their initial intervals and points from the two long test intervals. Each remaining piece is in a component of the complement, with one or two absorbing paths at its sides. Start independent coalescing systems there until absorption. The interiors of the two long test intervals are separated by the central priority interval.

For each finite edge of a complementary component, include the grid points at integer distances into that component. Call a point absorbed on that side if its **first** contact with a priority path by time one is there, allowing a simultaneous first contact on both sides. Take $j$ to be the largest grid distance for such a contact across the components, or zero if absent. It is finite almost surely by the Gaussian displacement bound. By order every point at distance greater than $j+1$ from all the edges is untouched. Indeed any point reaching a side first forces all intervening grid points to have reached that side by then, with ties allowed. A grid path that reached the other side first would block such a contact, unless the two sides had already met, by which time all intervening paths have hit a side.

For fixed $j>0$ choose a witness, from boundedly many choices. Give it priority after the original paths. Its chance of the required contact is at most $C\exp(-c(j-M)_+^2)$ by Brownian reflection. Drop from each test piece a strip of width $j+1$ at each absorbing edge. On this event the remaining paths never touch either the priority paths or the witness before it is absorbed, since that would also absorb them. They therefore agree with standalone systems independent of the witness, with their own independent terminal colors. Dropping the no-contact conditions now gives an upper bound by the witness probability times the product of the standalone bounds on the remaining pieces. This priority argument follows first on finite sets and then on a dense set by the consistent Brownian construction. For $j=0$ use the same estimate with factor one.

The total loss in tested length on each side is $O(1+j)$ relative to $r$. By (1) the product is at most $C e^{Cj}Q(r)$. Summing over $j$ gives the conditional bound $C e^{C M}Q(r)$. Combine with (4) to obtain (3) including both extensions.

## 4. Local variation of the locations of color changes

Fix $k\ge1$ cut positions $x_1<\cdots<x_k$ in a fixed compact set with strictly positive separation, and prescribe $k+1$ successive colors, neighboring colors different. Let $a,p$ denote the first and last color probabilities. Define $\mathcal T_r$ by requiring exactly that pattern of **color changes** throughout $[-r,r]$. Other uncolored boundaries are allowed. For intervals $I_i=[x_i,x_i+l_i]$, write $J_r(I)$ for the probability of $\mathcal T_r$ with the changes in those intervals in order. The following estimates are uniform for these position sets as $r\to\infty$ and $\max_i l_i\to0$ with $l_i>0$.
$$
 \begin{aligned}
 J_r(I)&\asymp Q(r)\prod_i l_i,\\
 J_r(I+\Delta)-J_r(I)&=o\left(Q(r)\prod_i l_i\right)
                                      \qquad(\max_i|\Delta_i|\to0).   \tag{5}
 \end{aligned}
$$
Here each interval may be translated separately. The second estimate is relative, despite the probability tending to zero at both ends.

The upper is (3). For the lower give the $k$ endpoint pairs priority, requiring separation of each pair up to time one and confinement of each pair to its own fixed disjoint small neighborhood. Each costs probability at least a positive constant times $l_i$. Indeed the independent center and gap can be confined separately. For the variance-two gap in $(0,d)$ killed on exit, the expectation of $\sin(\pi G_1/d)$ on survival from $l_i$ is $e^{-\pi^2/d^2}\sin(\pi l_i/d)$ by the heat equation. Use independent systems on the intervening pieces and two outer intervals. Require the desired colors there and on the endpoint paths. Merging into either adjacent endpoint on contact preserves the assigned color. The long pieces cost a constant times $Q(r)$ by (1). Short pieces cost bounded positive factors. Extra boundaries inside any of the $I_i$ have cost $O(Q(r)(\prod_i l_i)\sum_i l_i^2)$ by (2)–(3). This proves the lower.

To prove the translation assertion, surround the original positions by disjoint holes of small fixed radius $b$. Use the **same holes** for both patterns. Temporarily prescribe only the colors outside the holes and at the endpoints of the tiny intervals. An extra boundary in one hole, in addition to those forced in the tiny intervals, costs at most $O(b^2 Q(r)\prod_i l_i)$ by (3). The enlarged event therefore suffices up to this error. Endpoints on the two sides of a tiny interval have different colors, so their paths do not meet by time one.

Up to a fixed small time $\tau>0$ discard events where any endpoint of a tiny interval or a hole moves by more than $b/8$. By the last assertion of §3 these cost $o_{\tau\downarrow0}(Q(r)\prod_i l_i)$ for fixed $b$. The tiny pairs now cannot interact with the exterior or with another pair before $\tau$, by order. For the corresponding enlarged event with translated intervals, move both paths of the $i$th pair by $\Delta_i(1-s/\tau)$ at times $0\le s\le\tau$, leaving the other paths unchanged and taking the same future from $\tau$. For sufficiently small shifts and lengths this preserves all required labels and all coincidences after $\tau$. The added motion is identical within each pair.

For clarity, realize the finitely many probes with independent Brownian drivers and use the same exterior system and color randomness. Relative to drivers started at the translated positions, only these probe drivers acquire drift $-\Delta_i/\tau$ up to $\tau$. This changes measure by the product of the normal endpoint likelihood ratios, since the conditional bridges are unchanged. On the image of the retained event the probes have no early meetings, so their driver displacements up to $\tau$ are their actual displacements. For $\Delta_*=\max_i|\Delta_i|\le1$ the absolute difference of this likelihood from one is at most $C_{\tau,k}\Delta_* e^{C_{\tau,k}M}$. The weighted estimate in (3) bounds its integral on the translated event with no early meetings by $O_{\tau,k}(\Delta_* Q(r)\prod_i l_i)$. This proves a one-sided comparison. Interchange the two positions for the other side. First send lengths and shifts to zero, then $\tau$ to zero and finally $b$ to zero. This proves (5).

In particular fix the original $x_i$ and let $y_i$ denote the actual successive color changes on $\mathcal T_r$. At scales $d\downarrow0$ put $Z_i=(\Phi(y_i)-\Phi(x_i))/d$, using the standard normal cdf. Signs on any coordinates can be reversed. For every bounded Jordan measurable region $J$ we have
$$
 \Pr(\mathcal T_r,\ Z\in J)
       =D_{r,d}\big(\operatorname{vol}(J)+o(1)\big),\qquad
 D_{r,d}=\Pr(\mathcal T_r,\ Z\in[0,1]^k)\asymp d^k Q(r).             \tag{6}
$$
Indeed first use intervals scaled by $d/\varphi(x_i)$ with $\varphi$ the normal density. Subdivide the unit cube into any fixed mesh of congruent subcubes and use (5) to compare all their translates in a bounded range. Use inner and outer mesh covers and then let the mesh shrink. The normal coordinates differ from these linear ones by $o(1)$ on bounded ranges. No independence between successive changes is asserted.

## 5. From small errors to actual changes of color

We spell out the localization needed for asymptotic **ratios**. Take $k=1$ or $2$ with $k+1$ different colors, in the prescribed order. At the $i$th cut let $f_i$ indicate any color strictly to the right in this order, and let $s_i(x)={\bf1}_{x>x_i}$. Write
$$
 L_i=\int |f_i-s_i|\varphi,\quad
 A_i=\int |x-x_i|\,|f_i-s_i|\varphi,\quad
 B_i=\int(f_i-s_i)\varphi .
$$
Let $\delta\downarrow0$, $r=\sqrt{2\ln(1/\delta)}$. Consider events requiring any **one row** of this table for all cuts, for a fixed $C$.

| Requirement | Scale $d$ of the changes |
|---|---|
| $L_i\le C\delta$ | $\delta$ |
| $A_i\le C\delta$ | $\sqrt\delta$ |
| $A_i\le C\delta,\ \lvert B_i\rvert\le C\delta$ | $\delta$ |

Such events have probability $O(d^k Q(r))$. At cost $o(d^k Q(r))$ we can restrict to $\mathcal T_r$ and bounded coordinates $Z$ of (6). In computing any fixed bounded-color mass or first moment we may then extend the two outside colors all the way to infinity, with error $o(\delta)$ in the following precise sense. For each fixed error tolerance $\epsilon\delta$, the probability of exceeding it is $o(d^k Q(r))$ on the required event. This last conclusion also holds on $\mathcal T_r$ with bounded $Z$, without any small-error assumption.

**Central constraints.** All three cases imply $U$ of §3 for $H$ sufficiently large. This follows since on $[-r+H,r-H]$ the density is at least $\varphi(r-H)$, and on the two outer pieces distances to the cuts are bounded below. A boundary must be within $C' d$ of each cut in the first two rows, for large fixed $C'$ because a constant bit on this whole interval costs at least a constant times its radius or squared radius respectively. Here and below count uncolored boundaries even for this necessary condition. An additional boundary within any small fixed distance $b$ of a cut has cost $O(b^2 d^k Q(r))$ by (2)–(3).

For the last row we initially know only that a boundary is within $w=C'\sqrt\delta$. If two are within $2w$, the cost for this cut in (3) is $O(w^3)$. Otherwise consider the distance of the next boundary up to a small fixed $b_0$ less than one quarter of the cut separation (or just small for one cut). If there is exactly one boundary in radius $l\ge2w$, the bit has the correct orientation on the two sides of it there. The wrong orientation or a constant bit contradicts the weighted error bound on the outer halves, by taking $C'$ large. The absolute signed error contributed inside radius $l$ is exactly the Gaussian mass displaced by this one boundary. Outside the radius the unsigned error is at most $C\delta/l$. Thus the absolute distance of this boundary to the target is $O(\delta/l)$ by the signed mass condition. If the next boundary is between $l$ and $2l$, (2)–(3) now charge $O((\delta/l)l^2)=O(\delta l)$. Use dyadic $l$ through $b_0$ and $O(\delta)$ for no second boundary within $b_0$. These costs sum to $O(\delta)$ per cut, with $O(\delta b+\delta^{3/2})$ for a second boundary within $b<b_0$. For two cuts multiply the costs inside (3) before summing, since the groups are disjoint. Thus all three rows give the stated upper and we can discard extra boundaries within fixed small holes, losing at most $O((b+o(1))d^k Q(r))$.

**Removing errors away from the holes.** Fix $b$ and $0<\epsilon<1$. On $[-r+\epsilon,r-\epsilon]$ outside the radius-$b$ holes, the total wrong length is at most
$$
                  C_b\delta/\varphi(r-\epsilon)\ll_b\exp(-\epsilon r).
$$
Here $\xi=\exp(-\epsilon r)$. Inside each hole only the prescribed adjacent colors can occur, in order, for a single boundary there. Indeed on each outer half of the hole a wrong constant color violates the small-error bounds. Any remaining positive-length error in the core therefore forces either two further boundaries within $O_b(\xi)$ of each other, or one within that distance of a core endpoint. Boundaries exactly at deterministic endpoints may be ignored. Cover the short pairs by $O_b(r/\xi)$ intervals of length $O_b(\xi)$. By (2)–(3) and the same summation of central costs, the additional factor is $O_b(r\xi^2+\xi)=o(1)$. For this multiplication the extra intervals can be kept apart from the primary ones by using the absence of a second boundary in radius $b$ and the primary location within $o(1)$.

Finally a boundary in either strip from radius $r-\epsilon$ to $r+\epsilon$ costs an additional $O(\epsilon)$ by (3). On the remaining event extend the outside colors from $r+\epsilon$ to infinity. The total error in mass and absolute first moment is $O(\varphi(r+\epsilon))=o(\delta)$. The one-change positions now differ from their targets by $O(d)$ in the normalized Gaussian coordinate, using respectively $L_i$, $A_i$, or $|B_i|$. These final constants can be chosen independently of $b,\epsilon$. Take the limit at fixed $b,\epsilon$, then send both to zero. The same strip argument for $\mathcal T_r$ with bounded $Z$ uses only one prescribed boundary per tiny interval. This proves the localization and the claimed tolerance statement.

The [finite check](check_boundary_law.py) verifies the block signs in the Pfaffian conversion, the probabilities of finite mesh patterns and the arithmetic bounds for (1). It does not certify a Brownian limit or a transfer to Collatz integers.
