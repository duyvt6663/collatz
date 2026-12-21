# A finite orbit can pass every restart window

Use the notation of the [two-date bound](Window.md). Fix **any** finite word of length $d$ ending in BA, or the empty word. Fix $R\ge0$. There are arbitrarily large $L$ and ordinary integers $u\equiv9\bmod18$ whose reading from $X=F(u)$ has precisely this word followed by
$$
 A^L B^{R+3}.
$$
The next input is forbidden. The last restart is at $d$. For every restart, including the root, **at least $R$ legal edges occur strictly after both candidate dates**. Already the third B lies beyond the bound $27W_t>21m_iX$ for each restart multiplier $m_i$.

In particular, one can prescribe any number of consecutive BA returns in the word. No fixed bound on the number of legal edges after the latest window can hold for finite orbits, even if that bound depends on the prescribed word. This leaves open the possibility of a bound depending on the actual starting integer. The construction changes that integer as the prefix grows.

## Choosing the length

At date $d$ the possible inputs are $b+27\cdot3^e z$ for all integers $z\ge0$. Here $b$ is the lifted base, $e$ counts A once and B twice, and $m_d=3^e$. Each row reads one low digit of the initial quotient, so the remaining quotient $z$ can be prescribed. We have $b\equiv13\bmod27$ because the last B outputs a multiple of nine and the following A on that odd multiple gives $13\bmod27$. The empty word has $b=13$.

Set $s=R+3$ and $L=6n$. Choose $n$ so that
$$
 1+39\cdot64^n\equiv b\pmod{27\cdot3^e},
 \qquad 1+39\cdot729^n\equiv 2\cdot8^s\pmod{4\cdot8^s}.
$$
Both congruences start correctly modulo $27$ and $8$ respectively. Since $64=1+9\cdot7$ and $729=1+8\cdot91$, repeated cubing and squaring give
$$
 v_3(64^{3^j}-1)=j+2,\qquad v_2(729^{2^j}-1)=j+3.
$$
Thus adding $3^j$ to $n$ cycles the next ternary digit of the first expression, accounting for $v_3(39)=1$. Adding $2^j$ flips the next binary digit of the second. The two conditions specify $n$ modulo $3^e$ and $2^{3s-1}$ respectively. The Chinese remainder theorem permits arbitrarily large simultaneous solutions.

Take $L\ge m_d$ large enough that $x_d=1+39\cdot2^L\ge b$. Realize this endpoint using the free quotient. After $j\le L$ steps the state is $1+39\cdot3^j2^{L-j}$. At $j=L$ it equals $8^s(2+4k)$ for some $k\ge0$. The next $s$ rows are B and the following input $9^s(2+4k)$ is $2\bmod4$.

## Checking all the windows

Put $Z=W_d2^L$. The finite scale estimates give
$$
 m_d(X-1)\le W_d(x_d-1)=39Z,\qquad
 m_d X\ge W_dx_d=W_d+39Z.
$$
Since $m_d\le L<2^L\le Z$, this implies
$$
 38Z\le m_d(X-1)\le m_dX\le40Z.
$$
The costs $27W_t$ on the second and third B are $216Z$ and $1728Z$. Hence
$$
 216Z\le12m_d(X-1),\qquad 21m_iX<1728Z\quad (i\le d).
$$
The crossing for $d$ falls on the second B. The other crossings are no later, since their multipliers are smaller. Costs strictly increase and start below the crossing threshold at each restart. Thus every candidate pair finishes by the third B, leaving $R$ further legal edges. All crossing and quiet-edge arguments in the [two-date proof](Window.md) use only the prefix through the edge in question.

## Verification

Lean checks the simultaneous choice in [TailChoice](Relaunch/TailChoice.lean), the realized finite orbit and scale estimates in [BeyondPrefix](Relaunch/BeyondPrefix.lean), and the two displayed cost inequalities in [BeyondWindow](Relaunch/BeyondWindow.lean) via `Restart.beyond`. The interpretation in terms of candidate dates is the written argument above.

[check_beyond.py](check_beyond.py) checks both congruences at two consecutive periods for all 512 eligible words of length at most ten and $3\le s\le8$. It builds 18 full integer examples using the exact run formulas. Across 36 restart readings, 33 jump only at the first candidate and three at both. The example BABABBA with $s=3$ has $L=4{,}026{,}042$ and a $4{,}026{,}045$-bit start. It passes the windows for the root and three BA restarts before stopping.

## Even the next finite word can be prescribed

After passing the windows of the chosen prefix, one can prescribe any finite pattern of later BA returns. This concerns the windows of the **earlier** readings. The later restarts themselves have new windows.

Fix $s\ge3$ and any $N$ future input residues modulo eight taken from the map starting at $y$. Choose $h$ with $9^sh\equiv y\bmod8^N$. Replace the second congruence in the length construction by
$$
 1+39\cdot729^n\equiv8^s h\pmod{8^{s+N}}.
$$
The binary lifting argument is unchanged. After the $s$ Bs, the new input agrees with $y$ modulo $8^N$. Each row consumes at most three bits of precision, so the next $N$ residues modulo eight agree. Lean verifies this in [BeyondSuffix](Relaunch/BeyondSuffix.lean) via `Restart.copy`.

For a desired word followed by a stop, begin at $r=2\bmod M$ with $M=8$ and work backward. For A, solve $3x\equiv 2r+1\bmod2M$. For B, solve $9x\equiv8r\bmod8M$. The odd coefficients are invertible. Each solution has the required domain and maps to $r\bmod M$. Replace $r,M$ by the new residue and modulus at each step. Taking $y$ in the resulting class and $N$ one more than the word length gives the claim.

[check_suffix.py](check_suffix.py) tests all words of length up to six on four initial prefixes with $s=3,4,9$. It also verifies a $77{,}373$-bit start reading BAABA, then $77{,}370$ As, then BBBABAAA and a stop at $2\bmod8$. Its initial three windows are already past when the two later BA returns occur.
