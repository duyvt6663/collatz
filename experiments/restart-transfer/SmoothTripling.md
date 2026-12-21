# A common distribution of exact entries in smooth windows

**Written proof for independent review under [N4847](OneResidue.md).** Use the notation and [single-progression estimate (3)](TriplingBalance.md) of the harmonic comparison. In addition to [N3169](https://research-crafter.com/p/collatz/map?step=N3169), this proof uses the fixed-number case of the [Baker–Wüstholz theorem, Theorem 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2) on linear forms in logarithms. Specifically, with $\alpha=\log_2 3$, there is a constant $B_0$ such that
$$
           |p-\alpha q|\gg (1+|p|+|q|)^{-B_0}
                       \qquad ((p,q)\in\mathbb Z^2\setminus\{(0,0)\}).
$$
This applies to $p\log 2-q\log 3$ because two and three are multiplicatively independent. No explicit value of $B_0$ is needed.

## Result

Fix $0<c<1$, $A>0$, and a nonnegative smooth function $\phi$ of compact support on $\mathbb R$ with integral one. There exist an absolute $\omega>0$ and a sufficiently small $\gamma>0$ depending on $c,A$. Put $H=2^j$, $M=2^r3^d$ and $P=\{u:u\equiv z\pmod{2^r},\ u\equiv a\pmod{3^d}\}$ for arbitrary $0\le r,d\le\gamma j$. For
$$
       |s-j|\le\gamma j,\qquad j^{-\omega}\le h\le1,\qquad
       \phi_h(v)=h^{-1}\phi(v/h),
$$
give positive $u\in P$ probability proportional to $\phi_h(\log_2 u-s)/u$. The normalizing sum is $(\ln2+O(j^{-A}))/M$.

Map either $u$ or $3u$ to its **first entry value** in $[1,2^{cj}]$ under the shortcut, with a separate symbol for no entry. The resulting probability law is within $O_{A,c,\phi}(j^{-A})$ in total variation of a **single common law**, independent of the arm, class, $r,d,s,h$. The common law can be taken to be that of unrestricted inputs with $s=j,h=1$ and the same kernel. In particular, uniformly for every $|f|\le1$ satisfying $f(w)=f(Tw)$ whenever $w>2^{cj}$,
$$
   \left|M\sum_{u\in P}\frac{\phi_h(\log_2 u-s)}u
               \big(f(3u)-f(u)\big)\right|\ll_{A,c,\phi} j^{-A}.       \tag{1}
$$
The choice of $f,s,h$ may depend on the class. For a different fixed smooth kernel of integral one the common law changes by $O(j^{-A})$ as well. This is a statement about marginal laws. It makes no independence assertion about the two outputs from the same $u$.

## Smoothing the harmonic identity

Extend $F(t)=f(\lfloor2^t\rfloor)$ by zero on $t<0$. Choose $c<\theta<\theta'<1$. By [the harmonic identity (4)](TriplingBalance.md), for any fixed power $R$,
$$
  L F(t)=2F(t+1)-F(t)-F(t+\alpha),\qquad
  \left|\int_0^b LF(t+v)\,dv\right|\ll_R j^{-R}
               \quad(\theta j\le t\le2j,\ 0\le b\le1).                \tag{2}
$$
We show that the derivative in $t$ of
$$
            U_h(t)=\int_{\mathbb R} \phi_h(v) F(t+v)\,dv
$$
is $O(j^{-A-2})$ uniformly for $\theta'j\le t\le3j/2$. Take the Fourier transform with exponent $-i\xi v$. To integrate $LF(t+v)$ against a test function the multiplier on that test function is
$$
                    m(\xi)=2e^{-i\xi}-1-e^{-i\alpha\xi}.
$$
It has a simple zero at the origin and no other real zero. Furthermore, for $|\xi|\ge1$,
$$
 |m(\xi)|\ge 2-\cos\xi-\cos((\alpha-1)\xi)
                            \gg (1+|\xi|)^{-2B_0}.
$$
Indeed take nearest integers to $\xi/(2\pi)$ and $(\alpha-1)\xi/(2\pi)$. If both distances are small, the displayed lower bound for linear forms applied to these integers bounds their maximum from below by a constant times $(1+|\xi|)^{-B_0}$. The remaining compact region away from zero is harmless.

Define a Schwartz test function $\psi_h$ by
$$
       \widehat{\psi_h}(\xi)=\frac{-i\xi}{m(\xi)}\widehat\phi(h\xi)
$$
with the removable value at zero. Then
$$
      U_h'(t)=-\int \phi_h'(v)F(t+v)\,dv
              =\int \psi_h(v) LF(t+v)\,dv.                           \tag{3}
$$
There is an absolute constant $B\ge1$ such that, for any integer $q\ge1$,
$$
 |\psi_h(v)|+|\psi_h'(v)|\ll_{q,\phi}
                   h^{-B(q+1)}(1+|v|)^{-q}.                          \tag{4}
$$
Indeed the derivatives of $m$ are bounded, so derivatives through order $q$ of $-i\xi/m(\xi)$ grow at most as $(1+|\xi|)^{1+2B_0(q+1)}$ away from zero. Multiply by $\widehat\phi(h\xi)$, include an extra $\xi$ for the first derivative, and integrate by parts $q$ times, using rapid decay. For instance $B=2B_0+5$ suffices after enlarging $B_0$ to at least one.

Set $\omega=1/(4B)$. Outside $|v|\le c_0 j$ for small fixed $c_0>0$ the integral in (3) costs $O(j^{1-q+(q+1)/4})$ by (4) and boundedness. Inside, apply (2) by partial integration on unit intervals and one remaining partial interval, choosing $c_0$ small enough that all arguments are in range. The total is $O(j^{1-R+(q+1)/4})$. Choosing $q,R$ sufficiently large gives the asserted derivative estimate.

Consequently $U_h(t)$ varies by $O(j^{-A-1})$ across this whole range. For $t$ away from its endpoints, averaging against a second fixed smooth kernel of integral one and interchanging the kernels shows
$$
                     U_h(t)=U_1(j)+O(j^{-A-1}).
$$
Here one can also use a different fixed kernel for $U_1$. In detail, a double average changes the first average by $O(j^{-A-2})$ under bounded translations, and the same holds in the opposite order. Comparing at $t=j$ suffices.

## Returning to the two arms

For $i=0,1$ and $k_i=K_r(3^i u)$ fixed on $P$, put $t_i=s-r+\alpha(k_i+i)$. As in [the sharp octave proof](TriplingBalance.md), the image $V$ at date $r$ is $3^{k_i+i}2^{-r}u+E$ in a single class modulo $3^{d+k_i+i}$ with $0\le E\le2^r$. All initial steps are above the floor. Choose $\gamma$ so small that $t_i$ stays in the interior of the required range and the progression estimate (3) there holds with power $R$ large compared with $A$. Dropping $E$ in both the harmonic weight and the kernel argument costs exponentially little, since the first derivative of $\phi_h$ grows at most polynomially. Partial integration against $\phi_h$ in the progression estimate costs at most $O(1/h)$ in the error by its total variation. A bounded number of intervals of length one in log coordinates covers the support. Thus
$$
 M\sum_{u\in P}\frac{\phi_h(\log_2 u-s)}u f(3^i u)
        =(\ln2) U_h(t_i)+O(j^{-A-1})
        =(\ln2) U_1(j)+O(j^{-A-1}).
$$
Use $f=1$ for normalization and then take $f$ to be an arbitrary test of the exact entry value, including the extra symbol. The uniformity in $f$ proves the claimed total variation bound.

## Summable errors even on sharp octaves

This also strengthens [the sharp estimate (1)](TriplingBalance.md), under the additional linear-forms input. Choose a smooth kernel supported in $[0,1]$, take $h=j^{-\omega}$ and use the notation $I_*=D_\alpha A_1F$ of that proof. The smoothed $I_*$ is $D_\alpha A_1U_h=O(j^{-5})$ on the interior scales considered here, by the derivative estimate with sufficiently large power. Meanwhile for $0\le v\le h$ the earlier estimate (5) gives
$$
          |D_v I_*|=|A_vD_1D_\alpha F|\ll v/j+j^{-5}.
$$
Thus $I_*=O(j^{-1-\omega})$. Telescoping as in the sharp proof improves the right side there to $O(|g_z|j^{-1-\omega}+j^{-5})$. In particular the absolute harmonic imbalances summed over all classes are summable over $j$ itself, even without an additional weight in $j$.

## Opposite witnesses at short range

For the permanent failure indicator, take $r=d=\lfloor\gamma j\rfloor$ with $A=5$. Put $h=j^{-\omega}$. Outside $O(H/(\sqrt j(\log j)^2))$ exceptions in $[H,2H)$ each odd tripling switch $u$ has
$$
         \gg Hh/(M(\log j)^2)
$$
opposite switches $v$ **in the same class** with $|\log_2(v/u)|\le h$. To see this, fix a smooth nonnegative kernel supported on $[-1/2,1/2]$ and bounded below by a positive constant on $[-1/4,1/4]$. Cover $[j,j+1]$ by $O(1/h)$ translates of its central half after scaling by $h$. If that central part contains a deficient switch of one orientation, the entire support contains fewer than $Hh/(M(\log j)^2)$ opposite switches, with deficiency defined at this threshold. By (1) the central part then contains at most $O(Hh/(M(\log j)^2))$ switches of the given orientation. By N3330 only $O(M/\sqrt j)$ classes can support a switch at all, as in [the preceding proof](TriplingBalance.md). Summing proves the claim. This exception is summable in the criterion of N4847.
