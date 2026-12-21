# A pointwise attack on universal descent

**Status.** The universal descent statement remains open. The results below give a sufficient condition for a real drop, an equivalent question about two residue classes, and families showing why no fixed search deadline can establish that condition.

## 1. One start and one count

The ordinary Collatz map $T$ halves even inputs and sends odd inputs to $3x+1$. Write $S$ for the shortcut map, called `T₁` in [the project](../../Collatz/Statements.lean). It halves even inputs and sends odd inputs to $(3x+1)/2$. Each shortcut step is one or two ordinary steps. The skipped value on an odd step is even and cannot be 1. [DBase.lean](DBase.lean) proves the two versions of reaching 1 equivalent.

Let $K_n(x)$ be the number of odd **inputs** among $x,Sx,\ldots,S^{n-1}x$. Define the integer score

$$
A_n(x)=5K_n(x)-3n.
$$

Start at zero and add 2 on an odd input or subtract 3 on an even input. The count ignores the output at time $n$.

**Direct descent theorem.** For every $x\ge36000$ and $n>0$,

$$
401K_n(x)\le253n
\quad\Longrightarrow\quad
S^j(x)<x\ \text{for some }1\le j\le n.
\tag{1}
$$

This applies to one given start. It requires no assumption on whether the orbit repeats. In particular a nonpositive score at any positive date suffices, since $3/5<253/401$.

To prove (1), suppose the path has stayed at or above $x$. At every odd input $v\ge x\ge M=36000$, we have $(3v+1)/v\le3+1/M$. At each even input the corresponding factor is 1 before halving. With $K=K_n(x)$, multiplication gives

$$
2^n M^K S^n(x)\le(3M+1)^K x.
$$

The exact integer comparison $108001^{253}<2^{401}36000^{253}$ and $401K\le253n$ imply $(3+1/M)^K<2^n$. This contradicts $S^n(x)\ge x$. If the lower bound had failed earlier, a descent had already occurred. See [`drop_of_ratio` and `drop_by_count`](DCount.lean).

The [small-range proof](ManySmall.lean) checks a strict decrease for every input from 2 through 36,001 by time 135, then uses strong induction to prove that every positive start below 36,000 reaches 1. No larger verified range is assumed.

## 2. The precise open question

Let $v_3(u)$ count the factors of 3 in a positive integer $u$. [`top_iff`](DRise.lean) proves that the Collatz conjecture is equivalent to the following statement.

> For every $z\ge54000$ with $z\equiv17$ or $29\pmod{36}$, there exists an integer $n\ge12v_3(z+1)$ for which $5K_n(z)\le3n$.

The code tests $3^{\lfloor n/12\rfloor+1}\nmid z+1$, exactly the displayed time bound. The inequality on $n$ is a **lower** bound. A successful check can occur much later.

| Class | Factors of 3 in $z+1$ | First date allowed by the bound |
|---|---|---|
| $z\equiv29\pmod{36}$ | Exactly one | 12 |
| $z\equiv17\pmod{36}$ | At least two | $12v_3(z+1)$, at least 24 |

In either class, $z\equiv1\pmod4$. It rises at step one, then $S^2(z)=(3z+1)/4<z$, giving $A_2(z)=-1$. That early drop is guaranteed. The question is whether the score returns to zero or below **late enough to force a drop below the earlier starting value**.

### From the original starting value to $z$

Fix an eligible number $m\ge36000$ with $m\equiv3\pmod4$ and $3\nmid m$. Follow the initial run of odd inputs. It must end because $k$ consecutive odd steps require $2^k\mid m+1$. Let $z=S^r(m)$ be the last odd input before the first even input. Then $r\ge1$, the first $r$ inputs are odd, and

$$
2^r(z+1)=3^r(m+1),\qquad r\le v_3(z+1).
\tag{2}
$$

The preceding input $u$ is odd, at least $m$, and indivisible by 3. Indeed, after an odd input the shortcut output is nonzero modulo 3, and halving an even number preserves nondivisibility by 3. As $2z=3u+1$ and the next state is even, $z\equiv1\pmod4$. Reducing these conditions modulo 36 gives precisely the two classes above.

Suppose now that $n\ge12r$ and $5K_n(z)\le3n$. Concatenation gives $K_{r+n}(m)=r+K_n(z)$. Hence

$$
401K_{r+n}(m)-253(r+n)
\le 148r-\frac{62}5n < 0.
$$

By (1), $m$ drops below itself by step $r+n$. This is the direct implication [`late_descent`](DRise.lean). The stronger [`deficit_descent`](DRise.lean) just needs $401K_n(z)+148r\le253n$. For $r=1$, any positive date with $A_n(z)\le0$ is sufficient except possibly $2,5,10$.

### Why a single missed trajectory suffices

Suppose some positive $x$ never reaches 1. After any proposed date, move past an odd input and choose the least value attained on the remaining tail. An all-even positive tail is impossible. The chosen $m$ cannot later drop below itself. It is at least 36,000 by the small-range proof and is indivisible by 3. It cannot be even, and it cannot be 1 modulo 4, since those cases force a drop within two steps.

This produces an eligible $m$ on the **same trajectory**, as late as desired. Equations (1) and (2) now show that the resulting $z$ can never have a nonpositive score at a date $n\ge12r$. In particular it fails the proposed condition. This is [`early_only`](DRise.lean), using [`upgrade_obstruction`](DUpgrade.lean). The reasoning covers both a periodic exception and an escaping one.

In the converse direction, if every start reaches 1 then its shortcut path eventually alternates between 1 and 2. The score loses one point per two steps on that loop. It must eventually be nonpositive beyond the required time. Both directions of the equivalence are proved. The universally quantified score condition is still unresolved.

## 3. How long the second drop can take

[`top_delay`](DRise.lean) proves that **no fixed upper date works, even in the class $29\bmod36$ where the lower date is always 12**. For every proposed deadline $B$ there is an actual start $z$ for which the score is positive throughout $12\le n\le B$, but eventually becomes nonpositive.

Here is a constructive family. Choose any $a\ge16$. The Chinese remainder theorem gives $0<u<27\cdot2^a$ satisfying

$$
2^a u\equiv23\pmod{27},\qquad 3^a u\equiv1\pmod{2^a}.
$$

Set $y=2^a u-1$, $z=(4y-1)/3$, and $p=(8y-5)/9$. The congruences give eligible $p,y$, $p<y<z$, $z\equiv29\pmod{36}$ and

$$
p\longrightarrow z\longrightarrow 2y\longrightarrow y.
$$

From $y$, the next $a$ steps rise to $3^a u-1$ and at least $a$ halvings follow. The score from $z$ is $-1$ at step 2, then $-1+2a$ at step $a+2$, then $-1+2a-3j$ after $j$ halvings. Its first value at most $-2$ occurs exactly at

$$
n=a+3+\lfloor 2a/3\rfloor.
$$

[`exact_delay`](DResult.lean) certifies this exact date and that the actual trajectory has dropped below $p$ by then. [DDelay.lean](DDelay.lean) gives the construction. Choosing $a\ge B$ proves the delay assertion. This is a family of successful eventual descents.

For example, $a=16$ gives $p=71,474,726,683$, $z=107,212,090,025$, $y=80,409,067,519$. The shortcut path from $z$ falls at date 2, first passes below $p$ at date 28 and first scores at most $-2$ at date 29. The difference between the last two dates illustrates that the score test is sufficient for descent and can detect it after it happens. [Independent calculations](examples.log) include further examples.

## 4. Other restrictions on the same possible exception

### A two-point improvement

[`two_iff`](DTwo.lean) gives a different equivalent test. For $z\ge54000$ in the classes $11$ or $17$ modulo 18, suppose a positive date already has $A_n(z)\le0$. Prove that some positive date has $A_j(z)\le-2$.

The reason for two points is that an odd predecessor $p$ adds exactly 2 to the score before $z=S(p)$. Thus a score of at most $-2$ from $z$ forces a real drop below $p$ by (1). For the reverse implication, start from an eligible value that never descends. It must have strictly positive score at all positive dates. Move along its trajectory to the first state with a nonpositive score at some positive date. Such a state exists because an even input has negative score at step one. The preceding state has strictly positive scores at all positive dates, so its first two inputs are odd. Its successor $z$ belongs to the stated classes and can never reach $-2$.

There is also an equivalent version phrased only in values. For $z$ in those classes that is known to descend, find a later value $w$ with $3w+1<2z$. Equality would permit a return to the predecessor. See [`upgrade_iff`](DUpgrade.lean).

### A test on a later interval

[DLate.lean](DLate.lean) proves that if $x<36000\cdot2^{\lfloor n/14\rfloor}$ and at most $3n$ of the $6n$ inputs at dates $2n,\ldots,8n-1$ are odd, the path visits a value below 36,000 by date $8n$. The preceding $2n$ inputs may all be odd. The same multiplicative comparison as in (1), now with at most $5n$ odd inputs in $8n$ steps, proves this. Conversely, after a visit to 1 all sufficiently late such intervals have equal numbers of odd and even inputs. Every permanent exception must have a strict odd majority on every interval of this form satisfying the size condition.

### Testing for a smaller trajectory

Given one missed path, take the smallest positive $m$ indivisible by 3 whose trajectory meets that path. It need not be a value of the original path. Forward iteration preserves the restriction modulo 3, so every forward value of $m$ is at least $m$. [DLeast.lean](DLeast.lean) keeps track of the meeting with that particular exception.

At a target $z=S^i(m)$, suppose $2^b z+1=3^a u$. Then $2^a u-1$ reaches $z$ after $a$ odd steps and $b$ halvings. If the new start is indivisible by 3, minimality requires $2^a u-1\ge m$. [DInverse.lean](DInverse.lean) proves that all these comparisons reduce to testing $0\le b<a\le\lfloor\log_2 m\rfloor$. At $z=m$, two immediate consequences are

$$
m\equiv2\pmod3\ \Longrightarrow\ m\equiv5\pmod9,\qquad
m\equiv4\pmod9\ \Longrightarrow\ m\equiv4\pmod{27}.
$$

The [finite filter](DResult.lean) combines these checks with (1) and actual descent tests. It is valid for an arbitrarily chosen search length depending on $m$. [DHardSafe.lean](DHardSafe.lean) proves a limit. For every $a\ge16$ there is an eligible $m<108^a$ that rises for $a$ steps and passes every one-block inverse comparison during that climb, yet falls below $m$ by step $2a$. If any smaller $y$ meets the climb at $S^j(y)=S^i(m)$, $i\le a$, it must satisfy $K_j(y)>i+3a$, regardless of the number of even steps available. The proof uses [DSmaller.lean](DSmaller.lean) and [DHard.lean](DHard.lean).

### Separating escape from cycles

For an unbounded trajectory, [DEscape.lean](DEscape.lean) proves that after any date there is a state $m$ on that same path with $3^{K_n(m)}>2^n$ for every $n>0$. The earlier [reciprocal estimate](../../Collatz/Escape/Tail.lean) implies that the multiplicative factor $3^{K_n(x)}/2^n$ tends to infinity along an unbounded trajectory. Minimizing that factor on a tail gives the result by multiplicativity. A bounded path instead has factor tending to zero. Hence finding one prefix with $3^{K_n(m)}<2^n$ for every positive $m$ would exclude escape. That condition alone leaves possible cycles. The tests in Sections 1–3 account for the additive term in the shortcut map.

## 5. Reproducible scope and references

The [independent checks](check_examples.py) verified the predicted descent deadline on all 160,666 eligible starts below one million. They also directly searched the two classes of $z$ below one million. The latest first qualifying dates in that finite sample were 200 for $z=518921$ and 205 for $z=615017$. The symbolic delay theorem shows why those sample maxima cannot be treated as general bounds.

The distinction between the coefficient of a parity word and its actual stopping time is classical. See the [MathWorld overview](https://mathworld.wolfram.com/CollatzStoppingTime.html). This package makes no priority claim. [Verification details](README.md) give the exact formal scope and dependencies.
