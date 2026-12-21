# Small fractions with a common shift

**Written proof for review.** This is an input to [ParityComparison](ParityComparison.md). In [ParityExtension §2](ParityExtension.md) a collision left a small denominator. For a single frequency the denominator has an extra shift, potentially as large as the entire modulus. The bound below is uniform in that shift. It also allows a small odd multiplier that can vary with the exponent.

## 1. Statement

Let $B\to\infty$, $s\ge2$ an integer, and $C>0$ fixed. Let $L,h$ be nonnegative integers bounded by $C\log_2 B$. There is a constant $D_s$ depending **only** on $s$ such that, if
$$
                  H\ge D_s(1+L+h+\log_2 B),
$$
then for every $T\bmod 2^H$,
$$
\boxed{\displaystyle
 \#\left\{0\le k\le4B:
 \begin{array}{l}
  3^k q(T+z)\equiv v\pmod{2^H},\\
  1\le q\le2^L,\ q\ {\rm odd},\quad
  0<|v|\le2^L,\quad |z|\le2^h
 \end{array}\text{ for some integers }q,v,z\right\}
       \le B^{1/s+o(1)}.}                                           \tag{1}
$$
The exponent error is uniform for fixed $s,C$ and does not use an upper bound on $H$. We only use powers of three in the order argument. Throughout, $|z|$ is an ordinary integer size and $z=0$ is allowed. The case $T=0$ is simpler and already follows from the method in ParityExtension.

Choose a single $(q_k,v_k,z_k)$ for each exponent in the set, denoted by $S$. We will replace the common shift by an algebraic number of bounded degree and small height, while preserving the multiplicative identities we need.

## 2. Preserving all equal-sum relations with one specialization

Use the rational polynomials
$$
                    R_k(Y)=q_k(Y+z_k)/v_k.
$$
For each pair of ordered $s$-tuples $\mathbf k,\mathbf k'$ in $S$ with $\sum k_i=\sum k'_i$ form the integer polynomial
$$
 P(Y)=\left(\prod_i v_{k_i}v_{k'_i}\right)
          \left(\prod_i R_{k_i}(Y)-\prod_i R_{k'_i}(Y)\right).
$$
All such polynomials have degree at most $s$ and coefficients of absolute value at most $2^{O_s(L+h+1)}$. We have $2^H\mid P(T)$ for an integer representative of $T$. Indeed multiplying by the common odd power $3^{\sum k_i}$ makes the products congruent by (1), after clearing denominators. This argument never inverts $v_k$ modulo a power of two.

If these polynomials are all identically zero, use $\xi=\sqrt2$. Otherwise factor one nonzero polynomial $P_0$ over $\mathbb Z$ as a content times primitive irreducibles. Its content is at most $2^{O_s(L+h+1)}$. All irreducible factors have coefficient sizes at most $2^{O_s(L+h+1)}$ as well. Their leading coefficients divide the original leading coefficient and their roots satisfy the elementary bound $1+\max|\text{coefficient of }P_0|$. The nonzero constant case is impossible for large $D_s$.

Some nonconstant irreducible factor $F$ satisfies
$$
                \nu_2(F(T))\ge (H-O_s(L+h+1))/s                      \tag{2}
$$
with value infinity allowed. **The same $F$ divides every $P$ over the rationals.** Indeed if not, the resultant of $F$ with a polynomial it does not divide is a nonzero integer of absolute value at most $2^{O_s(L+h+1)}$. It is an integer polynomial combination of $F$ and that polynomial. Both facts follow by the determinant and adjugate of the Sylvester matrix of size at most $2s$, which maps coefficients of bounded-degree multiples to their sum. Evaluating the combination at $T$ contradicts (2) for sufficiently large $D_s$. Take any root $\xi$ of this $F$.

We claim that the numbers $R_k(\xi)$ are nonzero and distinct. For irrational $\xi$ a zero is impossible and equality implies equality of the two linear polynomials. In that case $z_k=z_{k'}$ and $v_k/q_k=v_{k'}/q_{k'}$. The congruences imply $3^k\equiv 3^{k'}\bmod 2^{H-L}$ by canceling the common nonzero residue with valuation at most $L$. The order $2^{H-L-2}>4B$ forces $k=k'$.

If $F$ is linear, write $F(Y)=aY+d$. The primitive coefficients and (2) force $a$ odd. Hence $\xi=-d/a$ agrees with $T$ modulo $2^{H'}$ for $H'=\lfloor H/(2s)\rfloor$ on increasing $D_s$. For example one can multiply by $a$ and work entirely with integers. Since $H'>L$, $q_k(\xi+z_k)$ cannot vanish. The rational number $R_k(\xi)$ is a unit modulo $2^{H'-L}$ after reducing its fraction, and
$$
                    R_k(\xi)\equiv 3^{-k}\pmod{2^{H'-L}} .
$$
Indeed in $3^k q_k(\xi+z_k)\equiv v_k\bmod 2^{H'}$ the valuation of the right side is at most $L$. This proves distinctness by the same order argument.

We have thus found nonzero, distinct algebraic numbers $\gamma_k=R_k(\xi)$ in one field of degree at most $s$ satisfying
$$
         \prod_i\gamma_{k_i}=\prod_i\gamma_{k'_i}
                   \quad\text{whenever }\sum_i k_i=\sum_i k'_i .     \tag{3}
$$
The lower bound required of $D_s$ in each step depends only on $s$, by the displayed coefficient bounds.

## 3. Counting products uniformly in the number field

Here are details of the uniformity, since the field can change with $B$ and $T$. We use the usual ideal arithmetic in the ring of integers of $K=\mathbb Q(\xi)$. We recall the facts needed in the argument. Nonzero fractional ideals factor uniquely into prime ideals, the absolute ideal norm is multiplicative and on a principal integral ideal it is the absolute field norm of a generator. At most $[K:\mathbb Q]\le s$ prime ideals lie above a rational prime $r$, each of norm at least $r$. See MIT 18.785 on [ideal factorization](https://math.mit.edu/classes/18.785/2021fa/LectureNotes3.pdf), [primes over a prime](https://math.mit.edu/classes/18.785/2021fa/LectureNotes5.pdf) and [absolute norms](https://math.mit.edu/classes/18.785/2021fa/LectureNotes6.pdf).

Let $a$ be the leading coefficient of the chosen irreducible polynomial, or one in the case $\sqrt2$. Then $a\xi$ is integral by scaling the polynomial to be monic. Both the algebraic integer $q_k(a\xi+az_k)$ and the integer $a v_k$ have all conjugates of magnitude at most $B^{O_{s,C}(1)}$. Their absolute norms are positive integers at most $B^{O_{s,C}(1)}$. Accordingly
$$
 (\gamma_k)=\mathfrak a_k/\mathfrak b_k
$$
with coprime integral ideals of norms at most $B^{O_{s,C}(1)}$. Also $|\log|\sigma(\gamma_k)||=O_{s,C}(\log B)$ for all embeddings $\sigma$, using the lower bound one on the absolute norm of the numerator.

Independently assign every prime ideal appearing to the numerator or denominator with equal probabilities. Retain $\gamma_k$ only when all its factors in the reduced ideals have their assigned roles. The number of distinct prime ideals in each pair of ideals is $o(\log B)$ uniformly. For instance at most $s\sqrt{\log B}$ lie above primes up to $\sqrt{\log B}$ and all others have norm at least $\sqrt{\log B}$. Thus there is an assignment retaining a subset of size at least $|S|B^{-o(1)}$.

In products of $s$ retained elements there is no cancellation of ideals. A fixed product determines the numerator and denominator ideals of the result. Each has $B^{o(1)}$ ordered factorizations into $s$ integral ideals. Indeed a prime ideal of exponent $e$ costs $\binom{e+s-1}{s-1}\le s^e$. Above primes larger than $\sqrt{\log B}$ the total of these exponents is $o(\log B)$. At the remaining $O_s(\sqrt{\log B})$ prime ideals use $e\ll_{s,C}\log B$ and the polynomial bound on the binomial coefficient.

Finally, at any fixed principal fractional ideal the number of possible elements of the list is $O_{s,C}((1+\log B)^s)$. Partition the vector of $\log|\sigma(\gamma_k)|$ into unit boxes, using binary logs. Within one box divide by a fixed representative from the box at that ideal. The ratios are units with all conjugates of magnitude at most two. There are boundedly many algebraic integers of degree at most $s$ with this property, since the coefficients of their monic minimal polynomials are bounded by elementary symmetric functions of the roots. This gives a field-independent bound without estimating any regulator.

Consequently each product has $B^{o(1)}$ ordered representations from our retained list. By (3) there are at most $4sB+1$ products, indexed by the exponent sum. This proves (1).

## 4. Specialization examples

For an example where a quadratic relation occurs, take $H=14$, $T=9961$, and respectively $(k,q,z,v)$ equal to $(3054,5,1,2)$, $(1619,5,5,2)$, $(184,5,4,1)$. All three congruences hold and the exponents form an arithmetic progression. The relation between the outer product and the middle square, after removing its scalar, is
$$
                 2(Y+1)(Y+4)-(Y+5)^2=Y^2-17.
$$
The two roots are irrational. This illustrates the need to allow nonrational specializations in that argument. The small parameters illustrate the identity, with no claim about the onset in (1).

[The replay](check_shifted_fractions.py) checks the zero polynomial case, 1,260 nonzero equal-sum relations at a common rational specialization and four quadratic examples. The algebraic number field estimate is a written proof.
