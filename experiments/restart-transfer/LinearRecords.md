# Fewer full minimum records at a deadline linear in the starting length

**Written proof for independent review.** The interval upper from [N2710](https://research-crafter.com/p/collatz/map?step=N2710) and one last minimum of a rational score suffice. The bound on the number of records applies to **all** starts in an octave. The reciprocal-weight result permits arbitrary weights of small total mass, even if chosen after seeing the entire trajectories. The exponent decreases below the critical binary entropy. The onset is ineffective.

## 1. Statements

Write $T(2x)=x$, $T(2x+1)=3x+2$, $K_j$ for odd departures up to but excluding time $j$, and $D_j=j-\alpha K_j$, $\alpha=\log_2 3$. All logs below are binary. Put $\rho=1/\alpha$, $p=H_2(\rho)$, $\delta=1-p$ and $I_b=[2^b,2^{b+1})\cap\mathbb Z$. For $v\in I_b$ choose the minimum $x$ through a common deadline $N$ in this octave, its **first** occurrence $d$ and $k=K_d(v)$. Use $N=\infty$ for true minima, which are attained by well-ordering. Denote the map to this triple by $R_N$. For any weights between $0$ and $1/v$ put $W_{b,N}(x,d,k)$ equal to the total on that record and $M_b$ equal to the total input weight.

There exist absolute $C,\gamma>0$ such that for all $N\ge C(1+b)$, including infinity, with $\theta=p-\gamma$,
$$
                 \boxed{\# R_N(I_b)\ll 2^{\theta b}.}               \tag{1}
$$
This counts the triples even with unbounded minimum dates. No bound on a particular date is implied.

For every $\theta<s\le1$ and integer $0\le A\le b$ we also have
$$
 \sum_{x\ge 2^A,d,k} W_{b,N}(x,d,k)^s
            \ll_s (1+b-A)^2 2^{-(s-\theta)A}.                        \tag{2}
$$
In particular take $\theta<s<r\le1$. Hölder applied to (2) at $A=0$ and the actual total weight gives
$$
 \boxed{\displaystyle
 \sum_{x,d,k}W_{b,N}(x,d,k)^r
   \ll_s (1+b)^{2(1-r)/(1-s)} M_b^{(r-s)/(1-s)}.}                   \tag{2a}
$$
Thus **any** exponentially small total weight in $b$ gives an exponentially small sum at **every** power $r>\theta$ through one. For example this applies to the $\mathcal E_b$ of [N5580](MinimumRecords.md) and [N5824](RecordGain.md), which requires $K_i>.6309i$ through $b$. Even a single condition $K_{\lfloor\xi b\rfloor}\ge t\lfloor\xi b\rfloor$ for fixed $1/2<t<1$, $0<\xi\le1$ suffices by the parity bijection and binomial tail.

For the original lists this removes the logarithmic factor in the deadline, gives an exponential tail in $b$ and lowers the power below $p$. The earlier arguments were elementary. This argument uses the several-place Subspace Theorem through N2710. The different [long-path transfer](LongMinima.md) gives a larger numerical saving under its computer-assisted hypotheses. The estimates here do not rely on those computations.

Choosing one such deadline per octave and summing (2a) over $b\ge B$ gives exponential decay in $B$ if $M_b$ decays exponentially. Merging records can only decrease that sum by subadditivity. The same tail applies on $x\ge2^B$ because $x\le v$.

## 2. A single endpoint from the project frequency upper

For each $0<\epsilon<\delta$ there is $c_\epsilon>0$, which may be decreased, such that for $0\le L\le c_\epsilon b$, $n=b+L$ and $0\le F\le b/8$,
$$
 \#\{v\in I_b:D_n(v)\le F\}
    \ll_\epsilon \frac{2^{p b+\tau F-(\delta-\epsilon)L}}{\sqrt b},
         \qquad \tau=\rho\log(\rho/(1-\rho)).                       \tag{3}
$$
This holds for large $b$ with $L$ integral. It also holds with the single condition $T^n v\ge 2^{-F}v$, taking $c_\epsilon\le1/4$. There is no prefix, selection, or prior height test.

To see this, for each count $k\ge\rho(n-F)$ with $k\le .9n$ apply [N2710 (1)](https://research-crafter.com/p/collatz/map?step=N2710) and its interval consequence to the **whole** uniform word with $k$ ones, at length $n$, with weight range $[.1,.9]$. Take $L\le c_\epsilon b$ within its allowed range. The proportion with input residue in $I_b$ is $O_\epsilon(2^{-(1-\epsilon)L})$ for $L\ge1$. For $L=0$ the parity bijection suffices. The number of unrestricted words in this tail is $O(2^{pn+\tau F}/\sqrt n)$ by Stirling and the tangent to entropy at $\rho$, since $\rho(n-F)/n$ stays away from $1/2$. The omitted $k>.9n$ cost at most $O(2^{H_2(.9)n})$, absorbed for small $c_\epsilon$. This proves (3). For the actual height use
$$
                    T^n v\le 3^{K_n} v/2^n+(3/2)^{K_n},
$$
as in [ParityExtension §5](ParityExtension.md). At $K_n\le\rho n$ the additive term is at most $2^{(1-\rho)n}=o(2^{b-F})$, so replace $F$ by $F+1$ in the proof. The binomial bound has the same margin there.

**Check on the input.** The fixed-total condition in N2710 is important. Its entropy argument separates integer frequencies on consecutive groups of unordered pairs. The pair marks are predictable under the fixed-total sampling because both letters still have a positive fraction remaining in the tested part. To count exceptional frequencies, the argument encodes several independent frequency choices conditional on their sum. If their sum lies near zero in one coordinate but some sample is outside its central cell, at least two samples exceed the smaller threshold there. The resulting quadratic probability bounds the entropy of this hidden event by a constant times the one-sample probability. This supplies the estimate uniformly even when $L$ grows slowly. We use this upper as written, with the Subspace Theorem separation in its §3. The two-sided theorem of [UniformIntervals](UniformIntervals.md) is not required for (3).

## 3. One last cut

In (3) choose $\epsilon=\delta/2$ and fix $0<\chi<\min(c_\epsilon,1/4)$. Take a rational slope $q\in(1/2,\rho)$ so close to $\rho$ that, writing $\Delta=1-\alpha q$,
$$
             \Delta(1+\chi)<1/8,\qquad
             \tau\Delta(1+\chi)<\delta\chi/4 .
$$
The possible integers $w\in I_a$ with $K_i(w)>q i$ through $a+\lfloor\chi a\rfloor$ number at most $O(2^{\theta a})$ for $\theta=p-\delta\chi/4$. Indeed take $b=a$, $L=\lfloor\chi a\rfloor$ and $F=\Delta(1+\chi)a$ in (3). Include the bounded $a$ by enlarging the constant.

Choose $C>6+4/\Delta$ and put $L_0=\lceil C(1+b)\rceil$. Cut from any input $v$ at the last minimum $l$ of $K_i-qi$ through $L_0$. Put $k'=K_l(v)$, $w=T^l v$ and $m=l-\alpha k'$. Every suffix ending at $l$ has odd fraction at most $q$, so $m\ge\Delta l$. Every nonempty prefix after $l$ through $L_0$ has odd fraction strictly above $q$. Put $B=1/q-\alpha>0$ and $C_q=1/(3(2^B-1))$. By the affine expansion from [CriticalFloor (3)](CriticalFloor.md),
$$
      v=2^m(w-E),\qquad 0\le E\le C_q(1-2^{-Bk'}).
$$
The $j$th odd contribution counted backwards is at most $2^{-Bj}/3$. The same holds on every suffix ending at $l$ with its own parameters.

If $w\le2C_q$, only $O_q((1+b)^2)$ minimum records are possible. Indeed $x\le w$ and either $d\le l$ or the delay after $l$ is bounded by the true first minimum date of one of finitely many small $w$. This remains true for finite deadlines. Their total weight is at most one, their minimum bounded, so they fit (1) and (2) by concavity after adjusting constants.

Otherwise every value strictly before $l$ is larger than $w$. In fact the multiplier of an inverse suffix with $j$ odd steps is at least $2^{Bj}$. Its earlier value is at least $w+(2^{Bj}-1)(w-C_q)>w$ for $j>0$, and a nonempty all-even suffix gives a strict increase as well. In this case
$$
            2^{m-1}w\le v\le 2^m w,\qquad l\le(b+2)/\Delta .
$$
Thus for $w\in I_a$ we have $a\le b$, $m=b-a+O(1)$ and $L_0-l\ge a+\lfloor\chi a\rfloor$. The $O(2^{\theta a})$ upper at the start of this section applies to **all** these $w$ at once.

At fixed $a$, there are $O(1+b-a)$ choices of $(l,k')$ since $\Delta l\le m=b-a+O(1)$ and for each $l$ only boundedly many $k'$ fit this range. At fixed $w,l,k'$ the input record is obtained from the unique record of $w$ through $N-l$ by adding $l,k'$ to the two clocks. This also holds at infinity. The strict comparison to all earlier values prevents loss of the first occurrence. Moreover all corresponding $v$ lie in an interval of length $O_q(2^m)$. Their **combined** weight is $O_q(2^{-a})$.

Sum the number of groups over $a\le b$ to get $O(\sum_{a\le b}(1+b-a)2^{\theta a})=O(2^{\theta b})$. This proves (1). For (2) use $w\ge x\ge2^A$, raise each weight upper to power $s$ and sum by subadditivity. The contribution is
$$
             \ll_s\sum_{A\le a\le b}(1+b-a)2^{-(s-\theta)a}
                     \ll_s(1+b-A)2^{-(s-\theta)A}.
$$
Together with the bounded $w$ this gives (2). The condition of a **common** deadline within an octave is used in the grouping by $w,l,k'$. No equality of the deadlines across octaves is required.

## 4. Other forms of the path input

This proof also works if a different argument bounds the $q$ prefixes by $O(2^{\theta a})$ through a fixed multiple of $a$, for some $q<\rho$, $\theta<p$. Increase $C$ to leave enough steps after the cut.

* For example on the two-date result [N286](https://research-crafter.com/p/collatz/map?step=N286) one may take $\theta=p-2\cdot10^{-10}$. In its notation take $c=1/16000000$, $\mu=1/1000$ and choose $q$ with $(\rho-q)(1+c)<\mu c/2$. This covers both required dates for large $a$.
* Conversely (3) supplies [LongMinima (H)](LongMinima.md) for some $c>1-p$, without the large numerical table. For example use its $L=3$, $\lambda=\Delta(1+\chi)$ and $c=1-p+\delta\chi/4$, decreasing $\chi$ before choosing $\Delta$ if needed to keep $c<2(1-H_2(.6309))$. A start meeting that barrier passes the one endpoint used here. Thus the additional floor and launch-gap bound of LongMinima (1) also holds with some $c>1-p$. This does not certify its larger conditional numerical value.

The [previous Lean reduction](Relaunch/MinimumRecord.lean) checks the last-cut inequalities and retention of the minimum record, with a sufficient integer lower bound on $w$. Increasing the finite small cutoff to meet it has no effect. [The new replay](check_uniform_rows.py) exercises the one-cut partition on actual inputs, including repeated paths. The claims on rates and sufficiently large $b$ are written.

## 5. Remaining obstruction

A missed component could have a minimum $x>1$ with record $(x,0,0)$ on its own input and many later incoming paths. The count and the powered tail both allow that possibility. A gain over $p$ concerns the number and weights of possible records. It cannot by itself make the weight of one such record vanish.
