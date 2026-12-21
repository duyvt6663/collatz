# Reading more shortcut parities than the input has bits

**Unconditional written proof for review.** We count actual integers in a binary interval. The extra length can be **any fixed multiple** of the logarithm of the number of bits. We allow a sparse exceptional set of bit lengths. No distribution hypothesis about a Collatz orbit is used.

This extends the method of [N5779](AgedLoss.md) in a different direction. There the number of extra gaps was limited by the period of a power of three. Here we count how often a power of three can be a fraction of two small integers modulo a much larger power of two. We use this at several scales and swap adjacent letters of the binary parity word. We get an upper bound, without the leading terms or history-by-history comparisons of N5779.

## 1. Result

Use $T(2x)=x$, $T(2x+1)=3x+2$. Let $K_n$ count the odd inputs in the first $n$ steps. Write
$$
 \alpha=\log_2 3,\quad \rho=1/\alpha,\quad p=H_2(\rho)=0.94995552\ldots,\quad
 \delta=1-p,\quad \eta=\log_2(\rho/(1-\rho)),\quad \tau=\rho\eta,
 \qquad D_n=n-\alpha K_n .
$$
All logs below are binary. $B$ is a large dyadic integer, $B\le b<2B$, $I_b=[2^b,2^{b+1})\cap\mathbb Z$. Fix $A>0$, $F\ge0$ and $\epsilon>0$. Take an integer $L$, common within the block, with
$$
        A\log B\le L=o(\log B\,\log\log B),\qquad n=b+L.
$$
For **all but $O(B^\epsilon)$ choices of $b$**,
$$
 \boxed{\displaystyle
 \#\{x\in I_b:D_n(x)\le F\log B\}
       \ll 2^{p b}\,B^{\tau F}2^{-(\delta-\epsilon)L}.}                    \tag{1}
$$
The implicit constants can depend on the fixed parameters. The estimate holds also with $T^n x\ge x/B^F$ in place of the condition on $D_n$. There is no test on the intervening heights. Thus for **any** $M>0$ one can get an upper $O(2^{p b}B^{-M})$ at one such date, by choosing $\epsilon<\delta$ and then $A$ large enough. A single choice such as $L=\lceil(\log B)\sqrt{\log\log B}\rceil$ works for **every** fixed $M$, with the same exceptional set for fixed $F,\epsilon$. The exceptional set need not be empty. In particular this is not a uniform saving at a prescribed bit length.

For a use with no exceptions in the conclusion, [RecordGain](RecordGain.md) sums over bit lengths. It keeps both the first date of a minimum and its odd count. One application is
$$
    \sum_{\substack{x>1\\ T^i x\ge x\ \forall i}}
         \frac{(1+\log x)^a}{x^p}<\infty
                  \qquad (0\le a<3/2).                              \tag{2}
$$
A single permanent minimum, including one from a nontrivial cycle, would be consistent with (2).

## 2. Short fractions for powers of three

Fix an integer $s\ge2$. Let $L,h,H$ be nonnegative integers of size $o(\log B\,\log\log B)$ with $L\ge\log B/s'$ for some fixed $s'>0$. Suppose
$$
 H-L\ge 3+2\log B,\qquad H\ge s(L+h+2)+L+3.
$$
Among $0\le k\le 4B$, at most $B^{1/s+o(1)}$ admit
$$
        3^k z\equiv v\pmod {2^H},\qquad
        0<|v|\le 2^L,\quad 0<|z|\le2^h.                              \tag{3}
$$
The $o(1)$ is for fixed $s$ and fixed constants in the size bounds.

Choose one pair per such $k$. Remove their common power of two, at most $2^L$. The remaining terms are odd, since $H>L$. Reduce each fraction $v/z$ and make the denominator positive. Each still represents $3^k$ modulo $2^{H-L}$ using the odd denominator. These fractions are distinct because the order is $2^{H-L-2}>4B$ for large $B$. The order formula follows from $\nu_2(3^{2^j}-1)=j+2$ for $j\ge1$ by squaring.

Keep one sign and assign each prime independently to numerators or denominators with equal probabilities. Retain fractions all of whose prime factors have the assigned roles. An integer of size $2^{o(\log B\,\log\log B)}$ has $o(\log B)$ distinct prime factors, by bounding a product of $d$ distinct primes below by $d!$. Thus for some assignment we retain a fraction $B^{-o(1)}$ of the list. In every product of $s$ retained fractions there is **no cancellation** between numerator and denominator.

Two such products with the same sum of exponents agree modulo $2^{H-L}$. The absolute cross difference is at most $2^{1+s(L+h)}<2^{H-L}$, so they agree as rationals. There are only $O_s(B)$ such sums. Each rational product has $B^{o(1)}$ ordered representations. In fact each of its two integer parts has at most $B^{o(1)}$ ordered factorizations into $s$ positive factors. For a prime power $r^e$ the count is $\binom{e+s-1}{s-1}\le s^e$. For primes $r>\sqrt{\log B}$ the sum of the exponents $e$ is $o(\log B)$, by the size bound on the integer. For each smaller prime use the polynomial bound in $1+e=O((1+\log B)^2)$. The product over all of these smaller primes costs at most $2^{O(\sqrt{\log B}\log\log B)}=B^{o(1)}$. Raising the retained list size to the $s$th power proves the claim.

## 3. A phase sequence determined by pair counts

Give a binary word of length $n$ independent letters of mean $\rho$. Let $X$ in $[0,2^n)$ be the unique input residue giving this word. The parity bijection follows by lifting the two choices differing by $2^i$, whose states after $i$ steps differ by the odd number $3^{K_i}$. If the ones are at zero-based positions $i_1<\cdots<i_k$, then
$$
                    X\equiv-\sum_{a=1}^k2^{i_a}3^{-a}\pmod{2^n}.      \tag{4}
$$
This follows by expanding $2^n T^n X$ and reducing modulo $2^n$. Negative powers in congruences use odd modular inverses.

Leave the first bit alone if $n$ is odd and pair consecutive positions in the rest, ending at $n$. Reveal the count $e_i\in\{0,1,2\}$ in each pair $(i,i+1)$ and the possible single bit. Conditional on these data, mixed pairs are independently and fairly ordered. $K_i$ at each pair boundary, including $n$, is already fixed.

For $1\le v\le 2^L$ define $a_i=a_i(v)$ at each boundary to be the representative of
$$
        v3^{-(K_i+1)}\pmod{2^{n-i}}
$$
in $[-2^{n-i}/2,2^{n-i}/2)$. At $i=n$ it is zero. Put $y_i=a_i/2^{n-i}$. Swapping a mixed pair changes $vX/2^n$ modulo one by $\pm y_i$, independently of the other orders by (4). Hence the conditional absolute characteristic function at $v$ is
$$
                    Z_v=\prod_{i:e_i=1}|\cos(\pi y_i)|.              \tag{5}
$$
The phase at each pair start is known **before** that pair's count. Call the start marked for $v$ when $|y_i|\ge 1/16$, and let $N_v$ count these marks. With
$$
     \theta=1-2\rho(1-\rho)(1-\cos(\pi/16))<1
$$
we have
$$
                      \mathbb E[Z_v\theta^{-N_v}]\le1.              \tag{6}
$$
Indeed at each marked position the conditional expected factor is at most $\theta$, and at each other position it is at most one. Multiply the compensated factors in order. The expectation is over the original independent letters, with no condition on the total count in (6). In particular, for any fixed $C$ with $2\theta^C<1$,
$$
             \sum_{1\le v\le2^L}\mathbb E[Z_v\,{\bf1}_{N_v>CL}]
                       \le 2^L\theta^{CL}\le1.                      \tag{7}
$$

## 4. Encoding frequencies that have few marks

At a pair start define the integer
$$
       d_i=3^{e_i}y_{i+2}-4y_i
            =\frac{3^{e_i}a_{i+2}-a_i}{2^{n-i-2}} .                 \tag{8}
$$
Integrality follows by reduction of the earlier residue modulo $2^{n-i-2}$. We have $|d_i|\le7$, and $d_i=0$ whenever neither endpoint is marked, since $(9+4)/16<1$. The final boundary is unmarked. Thus the total number of nonzero $d_i$ is at most $2N_v$.

Choose an integer $s$ with $1/s<\epsilon$ and $s\ge2$. Take a fixed integer $R$ large enough in terms of $s,A$ that the following successive pairs $(h,H)$ satisfy §2 for large $B$:
$$
     h_0=0,\quad h_j=2L R^j\quad(1\le j\le J),\qquad
                (h,H)=(h_{j-1},h_j).
$$
The fixed $J$ will be chosen below. All lengths are even and $h_J=O(L)<n$ eventually. Block $j$ consists of the pairs from $n-H$ to $n-h$, with the right boundary excluded as a pair start. Use a fixed band
$$
                    |K_n-\rho n|\le U L                              \tag{9}
$$
for any prescribed $U>0$.

Discard a bit length $b$ if, for some block, (3) holds at **any** $k$ within $(U+2)L+h_J+2$ of $\rho n$. This includes every $k=K_{n-h}+1$ from a word in (9). Since $L$ is common throughout the dyadic range, each $k$ rules out $O(L)=B^{o(1)}$ lengths $b$. Section 2 and the fixed number of blocks show that the number discarded is $O(B^\epsilon)$.

Fix a remaining $b$ and **any** revealed pair counts in (9). In each block the vector of $d_i$ in (8) determines $v$ uniquely in $[1,2^L]$. In fact, two equal vectors give
$$
      a_{n-H}(v)-a_{n-H}(v')
       =3^{K_{n-h}-K_{n-H}}\big(a_{n-h}(v)-a_{n-h}(v')\big)
$$
by subtracting (8) and iterating. Multiply by $3^{K_{n-H}+1}$ and reduce modulo $2^H$. Different frequencies would give (3) with numerator $v-v'$ and denominator the difference at $n-h$. This difference cannot vanish since $|v-v'|<2^H$. Its size is at most $2^h$. This proves injectivity.

Here is why a fixed number of blocks suffices even if it is extremely large. Put $w_j=c/(j+1)$ with a sufficiently small fixed $0<c<1$. A vector with at most $w_j L$ nonzero entries in block $j$ has at most
$$
  \sum_{a\le w_jL}\binom{LR^j}{a}14^a
             \le 2^{Lw_j\log(14\,\mathrm e R^j/w_j)}                 \tag{10}
$$
possible values, by the binary entropy bound on the lower binomial tail (or the binomial theorem with a weight $w_j/(14R^j)$). The exponent divided by $L$ is at most $\epsilon/2$ for every $j$ by choosing $c$ small, since $\log(j+1)/(j+1)$ is bounded. Now take finite $J$ with $\sum_{j=1}^J w_j>2C$, using the divergent harmonic sum. If $N_v\le CL$ at least one block has such a vector. Injectivity within each block gives
$$
              \#\{v\in[1,2^L]:N_v\le CL\}
                           \le J 2^{\epsilon L/2}.                  \tag{11}
$$
This is a deterministic estimate for each revealed path satisfying (9). In particular the locations of exceptional frequencies can change with the path.

## 5. A short interval and the count of integers

Put $Q=2^L$ and let $I$ be any circular interval of length $1/Q$. Combining (7) and (11) gives
$$
  \Pr\{X/2^n\in I,\ |K_n-\rho n|\le UL\}\ll 2^{-(1-\epsilon)L}.       \tag{12}
$$
To see this, center the Fejér kernel $Q^{-1}|\sum_{j=0}^{Q-1}\exp(2\pi i jt)|^2$ at the midpoint of $I$. It is at least $4Q/\pi^2$ throughout $I$, by the sine quotient. Its Fourier coefficients have absolute value at most one, vanish outside $|v|<Q$ and equal one at zero. The band (9) depends only on the revealed counts. At nonzero frequencies first take the conditional expectation in (5). On the band apply (11) with $Z_v\le1$ and for the rest of the frequencies use (7), dropping the band **after** taking absolute values. Divide by $4Q/\pi^2$. This proves (12).

An individual word with $u=K_n-\rho n$ has probability $2^{-pn+\eta u}$. For $D_n\le F\log B$ we have $u\ge-\rho F\log B$. Choose $U>\max(\rho F/A+1,2/\eta)$. Words with $u>UL$ are at most $2^{pn-\eta UL}$ even without an input restriction. For the rest use $I=[2^{-L},2^{1-L})$ in (12), exactly the normalized interval of starts $I_b$. Each word there is counted once. Thus
$$
 \#\{x\in I_b:D_n(x)\le F\log B\}
 \ll 2^{pn-\eta UL}+2^{pn+\tau F\log B-(1-\epsilon)L}.
$$
This gives (1). For the height version, with $k=K_n(x)$ we have
$$
 T^n x\le 3^k x/2^n+(3/2)^k .
$$
Indeed in the additive term of the affine expansion place all $k$ odd departures as late as possible, or use [FirstLoss §3](FirstLoss.md). If $k>\rho n$ we already have the required count condition. Otherwise $(3/2)^k\le2^{(1-\rho)n}=o(2^b/B^F)$, so $T^n x\ge x/B^F$ requires $D_n\le F\log B+1$. Allowing an extra constant in this threshold costs only a constant factor in the sum above, after increasing $U$ if needed.

### What the saving does and does not measure

At the earlier date $b$ the parity bijection alone gives $\asymp 2^{pb}/\sqrt b$ starts with $D_b\le0$, by the binomial tail at $\lceil\rho b\rceil$. At $b+L$ an arbitrary word is no longer available in $I_b$. The short interval in (12) measures that arithmetic restriction. An error bounded only by a fixed power of $B^{-1}$ in (12) would cease to work when $A$ is large.

The argument uses only the magnitudes of the factors in (5). Replacing $3x+1$ by $3x-1$ reverses the sign in (4) and leaves those magnitudes unchanged. In particular an analogous endpoint upper is compatible with the genuine shortcut cycle $5,7,10,5$ for that rule. Even under $3x+1$, for fixed $M$ the bound $2^{p b}B^{-M}$ still tends to infinity, as does the right side of (1) throughout the stated range. This count alone cannot exclude a permanent start. Its use in the actual loss test needs a separate argument.

## 6. Scope of the checks

[Lean](Relaunch/PhaseCode.lean) verifies the integer defect equation, the zero-defect test, its telescoping on two paths with identical revealed counts and defects, and injectivity given the absence of (3). [The replay](check_phase_code.py) compares the predicted swap residues with the actual integers 130,304 times, and makes 381,312 block checks. The 67,443 code collisions all give short fractions. Each of the 10,294 tested blocks without such a fraction is injective. It also checks the order and product argument on small examples, rational enclosures for the entropy and the three-step example for the negative rule. The 28,656 characteristic-function checks use floating point in addition to the exact residue checks. They do not certify limits. The prime assignments, probability estimates and asymptotic conclusions are written proofs.
