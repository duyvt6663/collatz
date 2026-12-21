# Eight is the sharp uniform coefficient bound

**Written proof.** Consider an allowed trajectory $x_0,\ldots,x_n$ with $x_0\ge2$. The rows are
$$
\mathrm A:\ 2x_{i+1}=3x_i-1,\qquad \mathrm B:\ 8x_{i+1}=9x_i.
$$
Write $w_i$ for the left multiplier and $f_i$ for the right multiplier. Put $W_0=M_0=1$, $W_{i+1}=w_i W_i$, $M_{i+1}=f_i M_i$. Suppose $0<x_n<M_n$. A collision with unit slope difference means integer coefficients satisfying
$$
 \sum_{i=0}^n b_i x_i=0,\qquad
 \sum_{i=0}^n b_i M_i W_n/W_i=1. \tag{1}
$$
There is always a solution with $|b_i|\le8$. A single family of finite allowed trajectories rules out a uniform bound of seven, even with $x_0\equiv13\pmod{27}$.

## Why eight suffices

Set $t_0=b_0$ and $t_{i+1}=w_i t_i+M_{i+1} b_{i+1}$. The second sum in (1) is $t_n$. For $i<n$ put $s_i=t_i/M_{i+1}$. Telescoping gives
$$
 \sum_{i=0}^n b_i x_i=\frac{t_n x_n}{M_n}+\sum_{i:\,\mathrm A}s_i. \tag{2}
$$

With $t_n=1$, solve $w_i t_i\equiv t_{i+1}\pmod{M_{i+1}}$ backwards. Each residue is prime to three. Choices of representatives are independent since changing $t_{i+1}$ by a multiple of $M_{i+2}$ preserves its residue modulo $M_{i+1}$. At B choose $|s_i|<1/2$. At A take either representative in $(-1,0)$ or $(0,1)$. The right side of (2) is an integer. It is positive with all A choices positive and less than one with all A choices negative. Changing them one by one subtracts one each time, yielding zero.

Now $|b_0|=|f_0s_0|\le4$. For $i+1<n$,
$$
 b_{i+1}=f_{i+1}s_{i+1}-w_i s_i.
$$
The first term has magnitude below $9/2$ and the second below 4. Thus $|b_{i+1}|\le8$. Finally $b_n=1/M_n-w_{n-1}s_{n-1}$ has magnitude below five.

## A finite obstruction to seven

Use the word $\mathrm B^{28}\mathrm A\mathrm B^s$, with an arbitrarily large **odd** positive suffix length $s$ specified below. Its total length is $n=29+s$. The first 29 fractions will be forced modulo one. Define $a_0=4/9$ and
$$
 f_{i+1}a_{i+1}=8a_i+d_i\quad(0\le i<28),\qquad
 (d_0,\ldots,d_{27})=(\underbrace{1,\ldots,1}_{14},-7,
 \underbrace{1,\ldots,1}_{12},-5).
$$
Here $f_{i+1}=9$ except for $f_{28}=3$. All $a_i$ lie in $(0,1)$. Indeed
$$
 a_{14}=1-\tfrac59(8/9)^{14}>7/8,\quad
 0<a_{15}<1/9,\quad
 a_{27}=1-(1-a_{15})(8/9)^{12}>5/8,
$$
giving $0<a_{28}=(8a_{27}-5)/3<1$. Put $q_i=M_{i+1}a_i$. Then $q_0=4$, $q_{i+1}=8q_i+d_i M_{i+1}$, so these are integers with $q_{28}\equiv4\pmod9$.

Put $M=M_{29}=3^{57}$. Choose $s$ such that
$$
 2\cdot8^s q_{28}\equiv1\pmod M. \tag{3}
$$
Such $s$ exist. Since $8^2-1=63$, successive cubing gives $\nu_3(8^{2\cdot3^j}-1)=j+2$. Indeed if $v\equiv1\pmod9$ then $v^2+v+1\equiv3\pmod9$. Thus 8 has order $L=2\cdot3^{55}$ modulo $M$ and its powers give all $L$ residues congruent to $\pm1\pmod9$. Here $2q_{28}\equiv-1\pmod9$, so the exponents solving (3) are odd and may be increased by multiples of $L$.

Define
$$
 z=M-q_{28},\qquad y=(1+2\cdot8^s z)/M,\qquad x_0=8^{28} y.
$$
By (3), $y$ is a positive odd integer. The first 28 B rows reach $9^{28}y$, the A row reaches $8^s z$, and the remaining B rows reach $x_n=9^s z$. Thus $0<x_n<M_n=9^s M$. To prescribe $x_0\equiv13\pmod{27}$, write $8^L=1+Mu$ with $3\nmid u$. Replacing $s$ by $s+jL$ shifts $y$ modulo 27 by $2\cdot8^s z u j$ by the binomial formula. This coefficient of $j$ is a unit, so the desired residue is attainable. One may take $s>L$, making the suffix enormous.

For any solution of (1), the terminal condition gives $1\equiv2\cdot8^s t_{28}\pmod M$. Thus $t_{28}\equiv q_{28}\pmod M$ by (3), and backwards recursion gives $s_i=a_i-\epsilon_i$ with integer $\epsilon_i$ through $i=28$. There is just one A. Equation (2) forces $s_{28}=-z/M=a_{28}-1$, so $\epsilon_{28}=1$.

Suppose $|b_i|\le7$. Initially $|4-9\epsilon_0|\le7$ gives $\epsilon_0\in\{0,1\}$. For the first 27 transitions,
$$
 b_{i+1}=d_i+8\epsilon_i-9\epsilon_{i+1}.
$$
Each initial $d_i=1$ forces $\epsilon_{i+1}=\epsilon_i$ while $\epsilon_i\in\{0,1\}$. The $-7$ forces $\epsilon_{15}\le0$, since a value at least one would give $b_{15}\le-8$. Each following $1$ preserves nonpositivity by the same inequality. Finally
$$
 b_{28}=-5+8\epsilon_{27}-3\epsilon_{28}\le-8,
$$
a contradiction. This excludes all integer representatives, including those outside the two adjacent choices used in the upper bound.

[check_unit_sharp.py](check_unit_sharp.py) checks the short fractions and the possible integer representatives at both bounds, together with the modular order and the residue adjustment. It does not expand $8^s$, the full trajectory or the coefficient vector along the suffix. The example is finite and gives no permanent survivor.
