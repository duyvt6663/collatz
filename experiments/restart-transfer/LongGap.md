# Long gaps force many jumps before the next restart

Let A denote the odd row and B the multiple-of-eight row. Reading immediately after the initial odd step, a gap of $d$ steps between consecutive restarts has row word $A^a B^b A$, with $a\ge0$, $b\ge1$, and $d=a+b+1$. A jump here means a normalized change of at least $7/100$.

**Claim.** For every positive integer $k$, any gap with $4d>k^2+8k+4$ forces at least $k$ jumps on the first reading within its first $\lfloor(k^2+8k+4)/4\rfloor$ edges. The claim concerns actual successive restarts, so no artificial interior launch is required.

**A run.** At age $i$ in the initial run of As the node has scale $27q$ and base $1+qu$, where $q=3^i$ and $1\le u\le26$ and $3\mid u$. Indeed $u$ starts at 12 and the update for digit $e$ is $2u'=u+27e$. This gives a normalized change of magnitude
$$
\frac{|u-27e+4/(3q)|}{54}.
$$
Since $u-27e$ is a nonzero even multiple of three, the change is at least $(6-4/3)/54>7/100$. Every initial A edge gives a jump.

**B run.** At age $a+i$ in the B run the node has scale $9^i P$ and base $9^i v$, where $P=27\cdot3^a$, $0<v<P$. Indeed the B update is $8v'=v+Pe$ with $e$ the digit. A small jump means $|7v/P-e|<14/25$. Immediately afterward $|7v'/P-e|<7/100$, so a consecutive small B jump must use the same digit. Thus a string of $m$ small B jumps uses one digit $e$ throughout and requires $8^m\mid 7v-eP$ at its start. This integer cannot be zero since $7\nmid P$ and $0<v<P$. Consequently $8^m<7P<8^{a+3}$. Every $a+3$ consecutive B edges contain a jump.

**Combining.** In any prefix $A^{a'}B^{b'}$ with fewer than $k$ jumps, the first argument gives $a'\le k-1$. When $b'>0$ we have $a'=a$, and the second argument gives $b'\le (k-a')(a'+3)-1$. Hence
$$
4(a'+b'+1)\le 4a'+4(k-a')(a'+3)=k^2+8k+4-(2a'-k+2)^2.
$$
Applying this to the first $\lfloor(k^2+8k+4)/4\rfloor$ edges proves the claim.

The [simultaneous theorem](Simultaneous.md) covers long blocks of returns of bounded average spacing. This argument instead yields growth on a single reading when the gap to its next restart is large. Both permit the reading to depend on the jump target $k$.

## The ordinary return parameter

In a surviving orbit write a return as $y=9+18t$. For any integer $h\ge1$, if its next return is more than $4h^2+8h+1$ steps away, at least $h$ of the lowest $12h^2+24h+3$ binary digits of $t$ must be ones.

Indeed take $k=4h$ above. Each row consumes at most three binary digits. [`Path.pop_low`](Relaunch/Bits.lean) bounds the jump count on the first $M$ edges strictly below $4(1+H)$, where $H$ is the number of ones among the lowest $3M$ digits. The proof assigns a credit from zero to four to the current ratio. Four times the number of remaining ones plus that credit never increases and decreases at every jump of size at least $7/100$. The initial credit is three. The bound follows by subtracting the ones still unconsumed at the end of the prefix.

[LongGap.lean](Relaunch/LongGap.lean) proves the quadratic bound. [GapBits.lean](Relaunch/GapBits.lean) identifies the actual return gaps and proves the low-bit consequence. [check_gaps.py](check_gaps.py) tests 57,840 two-run prefixes and 241 ordinary realizations.
