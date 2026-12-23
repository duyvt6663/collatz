# One direction of reversal at two consecutive starts

**Exact identity under [N5249](SignedReversals.md).** Let $T(2z)=z$, $T(2z+1)=3z+2$, and $f_s$ be the bit for no visit to $\{1,2\}$ by date $s$ including time zero. Allow $s=\infty$. Write
$$
                 X_i(u)=3^i(u+1)-1,\qquad i=0,1,2,3,4.
$$
Test just the word $00110$ at one date,
$$
 L_t(u)={\bf1}_{(f_t(X_i(u)))_{i=0}^4=(0,0,1,1,0)} .
$$
For each integer $z\ge0$ put
$$
 a=3^{13}z+877523,\qquad X=2^{26}z+36937034 .
$$
Then
$$
 \boxed{\quad L_{s+26}(X)-L_{s+26}(X-1)= f_s(a)-f_s(3a+2).\quad}      \tag{1}
$$
The identical formula holds if one tests just $010$ at indices $0,2,4$. Both starts use the same date and the same orientation. Their two events are disjoint.

**Proof.** Set $A=a$, $B=3a+2$. With $K_{26}$ the number of odd departures up to step 26, direct iteration at $z=0$ gives the following rows. The tag on arm $i$ is $i+K_{26}(X_i(u))$.

| Start $u$ | The five states $T^{26}(X_i(u))$ at $z=0$ | Tags |
|---|---|---|
| $X$ | $2632571,\ 2632571,\ 877523,\ 877523,\ 2632571$ | $14,14,13,13,14$ |
| $X-1$ | $877523,\ 877523,\ 2632571,\ 2632571,\ 877523$ | $13,13,14,14,13$ |

Adding $2^{26}z$ to the base start fixes each 26-step parity word and adds $3^{i+K_{26}}z$ to its final state. Thus the two rows become $(B,B,A,A,B)$ and $(A,A,B,B,A)$. Neither $A$ nor $B$ is in the closed set $\{1,2\}$, so no earlier hit can have occurred. The two tests count exactly $(f_s(A),f_s(B))=(1,0)$ and $(0,1)$ respectively, proving (1). The [finite check](check_adjacent_run.py) verifies all ten intercepts and slopes and all four possible assignments of the two remaining bits.

**Use in a signed sum.** On octave $j$ take a class of depth $13\le k_j\le\kappa j$ contained in $877523\bmod 3^{13}$. Give $a=\lfloor2^j u\rfloor$ on this class the value $3^{k_j}$ times the left side of (1), and zero elsewhere. The recursion of [SignedReversals §2](SignedReversals.md#2-recover-middle-bit-contrasts-up-to-bounded-total-error) applies verbatim. Its progression comparison is uniform in the residue, and the sole use of $5651\bmod 3^8$ there was to furnish its earlier exact identity. At the new residue one needs only the single orientation above. Each adjacent pair can also be sampled with one fair coin, assigning twice the observed bit with sign $+$ on $X$ and $-$ on $X-1$. This last representation is an identity in expectation.
