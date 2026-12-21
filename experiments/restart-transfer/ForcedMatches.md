# What short matches must occur on one orbit?

Let $x_i=F^i(u)$ with $u\ge2$, counting from the input to the [partial map](README.md). Suppose the first $N$ steps are legal. Choose any sites $e\le i\le N-h$. Here $h,e$ are nonnegative integers. Use the following counts, with $C_j=D_j=1$ for $j\le0$.
$$
 C_h=C_{h-1}+C_{h-3}\ (h>0),\qquad D_e=D_{e-1}+D_{e-2}\ (e>0).
$$

**Theorem.** For any positive integer $M$, more than $M C_h D_e$ selected sites force two sites $a<b$ with all three properties.

* Reading forward from each site, the rows agree until their common width reaches at least $2^h$.
* Reading backward, starting just before each site, the rows agree until their common scale multiplier reaches at least $3^e$.
* The positive difference $x_b-x_a$ is divisible by $M2^h3^e$.

The same conclusion holds for any finite sample of a single hypothetical survivor with sites at least $e$. The sites can be consecutive, all restart dates, or any other increasing selection. When $M$ is coprime to six the bound is sharp among finite legal orbits with arbitrary selections. For general $M$ one may absorb its factors of two and three into $h,e$ if the sites still have the required past and future after this change.

## Proof of the forced match

Stop the forward word when its cost first reaches $h$, charging one for A and three for B. Splitting on the first row gives exactly $C_h$ possible words, including the empty word when $h=0$. A backward word charges one for A and two for B, giving $D_e$ choices. At most $h$ forward and $e$ backward rows are needed.

On a common row of width $w$ and scale multiplier $f$, differences satisfy $w\Delta'=f\Delta$. The width is a power of two and the multiplier is a power of three. Matching forward therefore forces $2^h\mid x_b-x_a$, and matching backward gives $3^e\mid x_b-x_a$. The difference is positive since the legal map strictly increases above one.

Put $Q=2^h3^e$. Label a site by both stopped words and $\lfloor x_i/Q\rfloor\bmod M$. Two equal labels exist by the pigeonhole principle. The words force equal remainders modulo $Q$. The quotient label then gives equal remainders modulo $MQ$, including when $M$ shares factors with $Q$.

Lean checks the upper count and matching rule in [WeightedWords](Relaunch/WeightedWords.lean), the divisibility arguments in [TwoDirections](Relaunch/TwoDirections.lean), and both versions of the theorem in [ForcedMatches](Relaunch/ForcedMatches.lean) via `Weighted.finite_forced` and `Weighted.forced`.

## Why the count is sharp

The following is a written proof. Suppose $\gcd(M,6)=1$. A cost threshold of zero gives an empty word automatically. At eligible sites, equality modulo $2^h$ forces identical forward words. The first row is determined by parity, and each step consumes at most the cost of that row in binary precision. Equality modulo $3^e$ forces identical backward words. An A output is $1\bmod3$ and a B output is $0\bmod3$. Inverting the common row consumes exactly its backward cost in ternary precision, up to the available precision. Thus distinct triples consisting of the two words and $x_i\bmod M$ give distinct residues modulo $MQ$.

To realize all triples in **one** finite orbit, first compose a symbolic word while tracking the state modulo $M$. Both row formulas are permutations modulo $M$. In a finite group their inverses are positive powers. Since
$$
 A(B(x))=27x/16-1/2,\qquad B(A(x))=27x/16-9/16,
$$
the composition of the first permutation with the inverse of the second translates by $1/16$. This generates every translation modulo $M$, so a finite word connects any two residues. This computation only steers the odd modulus. The row domains are enforced below.

Start with $e$ padding steps from an initial residue zero modulo $M$. For each triple, append a connector, the backward word in chronological order, and the forward word. Choose the connector to arrive at the desired residue after the backward word, and mark that boundary. Add $h$ final padding steps. This gives $M C_h D_e$ marked sites.

Prescribe a stop at $2\bmod8$ just after this word. Work backward from a target $r\bmod L$, initially $L=8$. Solve $3x\equiv2r+1\bmod2L$ for A and $9x\equiv8r\bmod8L$ for B. Each solution enforces the row domain and the required output. The resulting initial condition has power-of-two modulus. By the Chinese remainder theorem it can hold simultaneously with $X\equiv13\bmod27$ and $X\equiv0\bmod M$. Choose $X\ge13$, so $X=F(u)$ for $u\equiv9\bmod18$. This realizes the word from $X$, with the marked sites shifted by one in the orbit from $u$. All marked residues modulo $MQ$ are distinct.

[check_forced.py](check_forced.py) constructs 77 such terminating integer orbits. It verifies 5,244 prescribed distinct residues across the cases and checks the labels at all 35,237 eligible sites of the constructed words. The largest word has 7,218 rows from a 12,766-bit start.

## Distance from the long-match test

With $M=1$ and $e=0$, $C_h$ grows like $\lambda^h$ where $\lambda^3=\lambda^2+1$ and $\lambda>1$. Indeed $C_h/\lambda^h$ is a convex combination of the corresponding ratios at $h-1$ and $h-3$, so it stays between fixed positive constants. Thus $n$ eligible sites force a matching width of order $n^{\log_\lambda 2}$, about $n^{1.813}$. A [long match](Beyond.md) may need width exponential in the second position. The sharpness construction permits arbitrarily spaced selections and changes the initial integer. It leaves open whether consecutive sites on one permanent survivor must supply much longer matches.
