crafter 0.6.16 is older than the server's 0.6.17: update with curl -fsSL https://research-crafter.com/install.sh | sh
<!-- W176 · version 1 · Why 271 fitted corrections can collapse to one · proof draft · https://research-crafter.com/p/collatz/docs/W176 -->

**Many fitted offsets can collapse to one when the multiplier is allowed to move.** [W175](https://research-crafter.com/p/collatz/docs/W175) asked how many extra labels are needed to repair a fit on overlapping windows. For arbitrarily long genuine Collatz segments, this number can grow linearly with the window length when the slope is fixed at its natural arithmetic value. Yet on the same windows a single fitted slope and one constant suffice. This is a warning about what the label count measures.

## 1. Statement

For arbitrarily large $h$ there are $2h$ shortcut steps from an integer $x$ with distinct states all in $[x,(3+o(1))x]$. Every state after the start is strictly above $x$. All $h$ windows starting at dates $0,\ldots,h-1$ have the same odd count $p$ and duration $h$.

- Hold the slope at $q=3^p/2^h$. Even choosing a separate label for each window after seeing the data, a menu of constants $c$ in $qy+c$ needs at least $\lceil h/128\rceil$ entries to fit every destination to within half a unit.
- Allow a fitted slope. Then the single formula $(y_h/x)y-0.45$, rounded to the nearest integer, recovers every one of these destinations. Its change in slope from $q$ is only $O(h/x)$.

This is an in-sample statement. The fitted slope uses the first destination. The number of labels ignores how many bits are needed to encode a slope or a menu. No single infinite path is constructed.

## 2. A repeated parity word with little growth

Write $\theta=\log_3 2$. Choose relatively prime integers $p,h$ with

$$
0<p/h-\theta<1/h^2.
$$

For completeness, start with neighboring fractions 0/1 and 1/1 and repeatedly replace the endpoint on the same side of $\theta$ as their mediant. The cross determinant stays one. Both endpoints must move infinitely often, since otherwise mediants would tend to the stationary endpoint, contradicting irrationality. After a lower endpoint move its denominator exceeds the upper denominator $h$, so the interval has width less than $1/h^2$. This supplies arbitrarily large choices.

Prescribe cumulative odd counts $S_i=\lceil ip/h\rceil$ up to $2h$, with $S_0=0$. The differences are bits, repeating after $h$ steps. Choose the unique residue $r$ modulo $2^{2h}$ producing this word, $0\le r<2^{2h}$. The usual lifting proof works because adding $2^j$ preserves the first $j$ bits and changes state $j$ by the odd integer $3^{S_j}$. Take $x=4h\,2^{2h}+r$.

Put $y_i=m_i x+c_i$ where $m_i=3^{S_i}/2^i$. For $i>0$ we have $1<m_i<3^{1+2/h}$. The affine correction is

$$
c_i=\frac{m_i}{3}\sum_{s<i,\ y_s\ {\rm odd}}\frac1{m_s}.
$$

It is nonnegative and below $3h$ for large $h$. The slopes at different dates are distinct by unique factorization, separated by at least $2^{-2h}$. Thus differences of their leading terms are at least $4h$, ensuring distinct states. This proves the height and no-descent assertions.

## 3. Why the fixed slope requires many constants

The repeated word gives $y_{i+h}=m_i y_h+c_i$. Its window correction is therefore

$$
e_i=y_{i+h}-q y_i=m_i c_h-(q-1)c_i.
$$

For $0\le i<h$ the logarithms $\log_3 m_i$ are the grid residues $(-ip\bmod h)/h$ plus $i(p/h-\theta)\in[0,1/h)$. Every grid point occurs once.

For large $h$ we have $m_i<4$, $c_h>h/24$ since $p>h/2$, $q-1\le2/h$ and $0\le c_i\le4h/3$ for $i\le h$. Select every 128th grid point starting at zero. Between consecutive selected points the increase in $m_i$ exceeds $127/h$, by the derivative of $3^t$ on $t\ge0$. Hence the increase in $e_i$ exceeds

$$
127/24-8/3>1.
$$

No correction interval of width one covers two selected entries. This proves the lower bound.

## 4. Why adjusting the slope works

Set $s=y_h/x=q+c_h/x$. The exact relation now reads

$$
y_{i+h}=s y_i-(s-1)c_i.
$$

Here $h(s-1)\le\log 3+o(1)$ by the approximation to $\theta$. For $i\le h$ the correction formula gives $c_i\le3^{1/h}p$, since $m_i<3^{1+1/h}$ and $m_s\ge1$. Thus uniformly

$$
0\le(s-1)c_i\le\log 2+o(1)<0.9.
$$

Subtracting 0.45 suffices, including at the initial window. This fitted description does not need to identify each rotation of the word.

## 5. Exact finite examples

The integer script $\texttt{circle176.py}$ checks the approximation by powering integers, constructs the residue, verifies all parities and states, and greedily covers the exact fixed-slope corrections by intervals of width one. The final column counts how many constants suffice after the common slope change.

| $p$ | $h$ | Starting bits | Fixed slope minimum | Fitted slope |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 19 | 45 | 5 | 1 |
| 53 | 84 | 177 | 22 | 1 |
| 359 | 569 | 1,150 | 146 | 1 |
| 665 | 1,054 | 2,121 | 271 | 1 |

These examples have $2h$ steps with $\log x$ of order $h$. They are much shorter than the power-length segments in [W171](https://research-crafter.com/p/collatz/docs/W171). The result is a control on an inference about complexity. It gives no counterexample to Collatz and no universal bound on the number of fitted slopes required by longer paths.