# Finite exclusions for the recovered starting integers

The [one-fifth test](Irregular.md) recovers a multiple of three after its first B. The first line below targets exactly that set. The other two ranges support the separate tests allowing a general integer or denominator five.

For $F$ use $(3x-1)/2$ on odd inputs and $9x/8$ on multiples of eight. For $G$ replace the odd row by $(3x-5)/2$. Both stop at $2,4,6\bmod8$. Count legal rows up to the first forbidden state. A costs one bit and B costs three.

| Mode and interval | Maximum rows | Attaining start | Maximum bits | Attaining start |
|---|---:|---:|---:|---:|
| 0. $F$, $y=3(t+1)$, $0\le t<2^{76}$ | 111 | 203364080531851927314033 | 164 | 117902582456921265293499 |
| 1. $F$, $y=t+2$, $0\le t<2^{70}$ | 102 | 354172073333963693019 | 154 | 733554162220819262889 |
| 2. $G$, $y=9(t+1)$, $0\le t<2^{70}$ | 101 | 9733129112159251611597 | 160 | 223297712462017311336 |

**Proof status.** [Records.lean](Relaunch/Records.lean) checks these six individual witnesses by kernel evaluation. The exhaustive upper bounds depend on [fifth_sieve.cpp](fifth_sieve.cpp). Neither is an assertion about all positive integers.

For example, in the original recovery proof write $y=3s$ at site one. Its exact first B equation gives $z_0=8s\le3(B_{\rm cap}+1)$. Thus even this bound alone rules out a pass when
$$
 B_{\rm cap}\le201487636602438195784364,\qquad n\ge113
$$
with $n$ including the initial B. Indeed $s\le2^{76}$, and the remaining $n-1$ rows would require at least 112 legal steps. The finite test can also be used with sharper recovery estimates.

## First split by low bits

Write an initial input as $b_0+3^{p_0}t$ with $(b_0,p_0)$ equal to $(3,1)$, $(2,0)$ or $(9,2)$ according to the mode. Put $b=\log_2(\#\{t\})$, $D=b-22$, $K=40$, $L=16$. Stop a forward prefix at the first time the total cost reaches $D$. A complete prefix has cost $d=D,D+1$ or $D+2$. An overshoot requires a final B.

At any prefix of cost $d$, write $t=a+2^d k$, $0\le a<2^d$. The current state is $x+3^p k$. For A, one parity of $k$ gives an odd state. For B, the required residue is $k\equiv-3^p x\bmod8$ since every odd square is one modulo eight. Substituting the permitted low digit gives the next progression, with exponent raised by one for A and two for B. This proves by induction that different prefixes partition all starts still legal at the split.

For a fixed $d,p$, the number of Bs is $d+p_0-p$ and the number of As is $d$ minus three times that. The sieve enumerates all arrangements, reserving the last B on overshoots. Grouping by $p$ allows each thread to reuse one suffix index.

## Backward table at the join

For $G$ only, first divide the current state and its progression slope by five modulo $2^{K+L}$. This conjugates each legal $G$ row to the corresponding $F$ row with the same parity and divisibility conditions. For example $2G(x)/5=3x/5-1$ on A. Division by a power of two only consumes that many low bits. Thus all modes can use the following table for $F$.

At binary precision $k$, retain a residue $r\bmod2^k$ if its rows can reach cost $k$ for some extension of the low bits. The terminal cost is $k+j$, $0\le j\le2$. Store an exponent $e$ and a numerator $v\bmod2^L$ such that at input $r+2^k q$ the terminal state is
$$
 (v+3^e q)/2^j\pmod{2^{L-j}}
$$
when the numerator is divisible by $2^j$. Otherwise the last B is invalid. The table is built as follows.

* At $k=0$ the single entry is $(r,v,e,j)=(0,0,0,0)$.
* To prepend a row $F(z)=(fz-\delta)/2^c$ with $c\le k$, take an entry at precision $k-c$ and solve $fr'\equiv2^c r+\delta\bmod2^k$. This solution satisfies the row domain. Write $F(r')=r+2^{k-c}q_0$. The new numerator is $v+3^e q_0$, the new multiplier is $3^e f$, and $j$ is unchanged.
* If $c>k>0$, only B can occur and its truncated residue is zero. Use $(0,0,2,3-k)$.

The initial residue determines the rows uniquely until the last possibly truncated B. This recurrence therefore gives every compatible class once. It gives 5,736,961 entries at $K=40$.

## Filtering and exact replay

For a prefix with converted current states $x'+a'k$, $a'$ odd, the matching indices are exactly
$$
 k\equiv r(a')^{-1}-x'(a')^{-1}\pmod{2^K},\qquad 0\le k<2^{b-d}.
$$
Index the first term by its top $D+K-b$ bits. The translated circular interval meets at most two bins. Check the exact interval after lookup. For each match take the next $L$ bits of $x'+a'k$ above the lowest $K$ as $q$ in the numerator formula.

A final lookup checks the $L-j$ known low bits of the terminal state. It rejects only if the last B was invalid or failure is forced while enough bits remain. The current parity can be tested with one bit. A possible B with fewer than three available bits is sent to full replay. Every undecided start is replayed from its actual initial input until failure.

Any unjoined start stops below cost $D+K+2$. After a join the table word has $2e-(K+j)$ rows. Its row count, the prefix length and the last lookup's step count give an upper bound for each rejected start. The sieve forces a full replay whenever this could reach $D+K+2$ rows. If the last B was invalid, counting that attempted row only increases the upper bound. Consequently the list of all starts reaching this many rows is complete.

The prefix base satisfies $x\le2\cdot3^p$ by substitution. The runs use $p\le56$, so even intermediate prefix products fit in 128 bits. Unsigned wraparound in the suffix index preserves the required low $K+L=56$ bits. Full replays use three 64-bit limbs with carry and borrow, aborting before unsafe multiplication or an iteration limit. Neither guard was hit.

| Mode | Prefixes | Starts at split | Joined | Full replays | Listed starts | Outside replay, at most (rows, bits) |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 1209982081 | 3315861755527168 | 17301173862 | 145521595 | 1916 | (95, 109) |
| 1 | 122106097 | 334622258888704 | 1745975946 | 14698049 | 489 | (89, 103) |
| 2 | 122106097 | 334622258888704 | 1745959497 | 14678913 | 481 | (89, 103) |

## Reproduction

From this directory use a C++17 compiler with unsigned 128-bit arithmetic, Python 3.10 or later and the two scripts below.

```sh
python3 -I -B check_records.py
python3 -I -B sieve_full.py
```

The [quick test](check_records.py) independently iterates all $2^{20}$ starts of each small build in Python, comparing all four counts, both maxima and the full lists above the small cutoff. It also checks the six large witnesses. The [optional full run](sieve_full.py) rebuilds and checks the three large cases, independently replaying every listed start with Python integers. It uses three worker threads and takes a few minutes on the test machine.
