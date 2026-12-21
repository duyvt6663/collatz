# Simultaneous meetings of a whole family of affine starts

**Written bound for independent review under [N4953](TileChoice.md).** This uses the affine pair estimate [N3330, (1)](https://research-crafter.com/p/collatz/map?step=N3330). No density assumption or failure hypothesis is needed. We count distinct surviving forms, so a large family is charged for its number of different continuations.

Use the shortcut $T$. At date zero fix $N\ge1$ arms
$$
                     V_i=3^{a_i}x+b_i ,
$$
with nonnegative integral $a_i$, integral $|b_i|\le2^D$, $D\ge1$. Take uniform low $n$ bits of $x$, with representatives making all starts positive. Set $R=1+\log_2 N$ and $A=\max a_i-\min a_i$. Write
$$
 G_i(t)=a_i+K_t(V_i),\qquad
 T^t V_i=3^{G_i(t)}2^{-t}x+E_i(t),
$$
where $K_t$ counts odd inputs. Let $M_t$ count distinct pairs $(G_i(t),T^t V_i)$, equivalently distinct affine forms $(G_i(t),E_i(t))$. For an absolute $C$ and $n\ge C(D+R)$,
$$
          \boxed{\displaystyle \mathbb E(M_n-1)
                \ll \frac{1+A+\sqrt{(D+R)R}}{\sqrt n}.}           \tag{1}
$$
In particular for **all** $0\le a\le r$, $|b|\le2^r$, $r\ge1$, the expected number of extra forms is $O(r/\sqrt n)$ when $n\ge C' r$. Outside a set of at most this probability all the arms have the same value at $n$ with the same adjusted count. Their permanent labels then agree.

The [finite checks](check_affine_families.py) test the affine updates, ordering and rounded shifts on small cases.

The estimate also applies to uniform samples on an odd-stride progression of at least $2^n$ terms, up to a factor two. Indeed each residue occurs with at most twice its uniform probability. All tests involving the number of forms are determined by the low bits, since equality at equal adjusted counts cancels the unknown high part.

## 1. A contraction paying for the offsets

Use the filtration $\mathcal F_t$ of the low $t$ bits of $x$. At each date keep just one representative per distinct form. Representatives of a common form remain together. Each chosen value is affine with odd slope in the remaining high quotient, so its next parity is conditionally fair and its next $d$ parities separately run through all words for $t+d\le n$.

Put
$$
 W_t=\sum_{\text{representatives }i}\sqrt{|E_i(t)|},\qquad
 A_t=\max_i G_i(t)-\min_i G_i(t).
$$
A parity $p$ updates $E$ to $(3^p E+p)/2$. The triangle inequality and subadditivity of the square root give
$$
 \mathbb E(W_{t+d}\mid\mathcal F_t)
       \le \rho^d W_t+C_0 M_t,\qquad
 \rho=\frac{1+\sqrt3}{2\sqrt2}<1.                              \tag{2}
$$
Indeed iterate on every present representative and sum the geometric series. Dropping duplicates can only decrease this upper bound.

Order the representatives by increasing $G_i(t)$ and break ties by increasing $E_i(t)$. For consecutive values $U,V$ with adjusted gap $g\ge0$ the relation is
$$
             V=3^g U+c,\qquad c=E_V-3^g E_U .
$$
The offset $c$ is a fixed integer given the prefix. The chance of remaining different as forms after $d$ steps is at most
$$
  \frac{C_1}{\sqrt d}\left(g+\sqrt{\log(2+|c|)}\right)
   \ll \frac{1+g+\sqrt{|E_U|}+\sqrt{|E_V|}}{\sqrt d}
$$
by N3330 with the current gap included in alignment. The needed uniformity of $U\bmod 2^d$ follows from its odd slope. The number of distinct outcomes minus one is at most the number of consecutive changes in this order, even if the ordering later changes. Each offset occurs at most twice and the gaps telescope. Thus
$$
  \mathbb E(M_{t+d}-1\mid\mathcal F_t)
         \le C_2 (A_t+M_t+W_t)/\sqrt d .                       \tag{3}
$$

Take $\epsilon>0$ small enough that $\epsilon C_0\le1/4$, then a fixed integer $d$ with $C_2/\sqrt d\le\min(1,\epsilon)/4$ and $\rho^d\le1/4$. For $Z_t=M_t+\epsilon W_t$, (2)–(3) imply
$$
            \mathbb E(Z_{t+d}\mid\mathcal F_t)
                  \le Z_t/2+1+C_2 A_t/\sqrt d .               \tag{4}
$$

## 2. The initial cost lasts only linearly many steps

For each $t$, the expected maximum of $|K_t(V_i)-t/2|$ over the $N$ arms is $O(\sqrt{tR})$. Integrate the union bound $\min(1,2N\exp(-2v^2/t))$ for the tail at $v$. This uses just the one-arm binomial laws. Thus $\mathbb E A_t\le A+O(\sqrt{tR})$.

Initially $Z_0\le N(1+\epsilon 2^{D/2})$. Iterate (4) for $k=\lceil 2(D+R)\rceil$ blocks. At $t_*=kd$ the starting contribution is $O(1)$ and the geometric sum gives
$$
               \mathbb E Z_{t_*}\ll 1+A+\sqrt{(D+R)R}.
$$
Choose $C$ so $t_*\le n/2$. Apply (3) once more, now over the entire remaining time. This proves (1).

## 3. Consequences for the actual endpoints

For $X$ on any odd-stride progression with at least $2^n$ terms, let $Y=3^G X-1$ with $G\ge1$. Both $X$ and $Y$ separately run through odd-stride progressions. Assume all the starts below are positive and $n$ is sufficiently large compared with $r$. For **both** $V=X,Y$ and all
$$
                    3^a V+b,\quad 0\le a\le r,\quad |b|\le2^r ,
$$
the permanent labels equal that of their own center simultaneously outside probability $O(r/\sqrt n)$. Within each family all are at a common value at date $n$. For successful inputs with no hit through $n$, even their times to one agree. The two centers need not agree with each other.

A different requirement is to perturb the **same** $X$ in both expressions. Keep every integer $|e|\le 2^r$. For the second family $3^G(X+e)-1$ the offsets have size at most $2^{2G+r+1}$ but there are only $2^{O(r)}$ starts and the initial adjusted span is zero. By (1), for $n\ge C''(G+r)$,
$$
   (c(X+e),c(3^G(X+e)-1))=(c(X),c(3^GX-1))
                 \quad\text{simultaneously for all }|e|\le2^r       \tag{5}
$$
outside probability $O(\sqrt{(G+r)r/n})$, where $c$ is the permanent failure indicator. Both statements apply on a tile in [N4953](TileChoice.md), since $X$ traverses one odd-stride progression with exponentially many terms. Use $n$ a sufficiently small fixed fraction of $j$. For $G\asymp\sqrt j$, $r=\lfloor\sqrt j/(\log j)^4\rfloor$ in (5) costs only $O((\log j)^{-2})$. The separate centers allow $r=\lfloor\sqrt j/(\log j)^2\rfloor$ for that cost. The resulting intervals are ordinary integer intervals, even though the centers came from a sparse progression.

## 4. Rounding, several scales and perturbations along a path

One can enlarge the first family around $V$ to all integers
$$
            \left\lfloor 2^p3^q(V+u)\right\rfloor+b,
         \quad |p|,|q|\le r,\quad |b|\le2^r,\quad 0\le u<1,          \tag{6}
$$
with integral $p,q,b$. Require an odd-stride progression of at least $2^{n+r}3^r$ terms, $n\ge C' r$ for a sufficiently large constant and $V$ large enough that even the least start is positive. Then outside probability $O(r/\sqrt n)$ their labels **all** equal $c(V)$.

Indeed condition on $V\bmod 6^r$ and write $V=6^r z+w$, $0\le w<6^r$. Then $z$ runs through an odd-stride progression of at least $2^n$ terms. The starts in (6) belong to the list $2^{r+p}3^{r+q}z+b'$ with $|b'|\le 2^{O(r)}$. After $r+p$ steps each becomes $3^a z+b''$, with $0\le a\le4r$ and $|b''|\le2^{O(r)}$, by the exact shortcut formulas applied to the offset. The union is inside a fixed family in (1), giving the claim by invariance. If auxiliary starts in the enlarged box could be nonpositive for the given $z$, take a large positive representative for checking the low-bit equality of forms, then use that equality only for the actual positive starts.

The same proof tolerates an arbitrary integer perturbation of size at most $2^r$ after each of those first $r+p$ steps, with positive intermediate values. Each new offset has size at most twice the previous absolute size plus $1+2^r$, so the final box still has the required size. In this version the conclusion is equality of the **resulting** state's label with $c(V)$. In particular setting $p=q=0$ covers arbitrary perturbed histories through date $r$ from $V$. The conclusion concerns labels and common continuations, not equality of the earlier perturbed and unperturbed paths.
