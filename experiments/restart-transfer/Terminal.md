# Ordering the final jumps on one orbit

Use the [two-date window](Window.md). With its notation, let $C_t=27W_t$, $X=F(u)\ge13$, and $m=P_d/27$ for the reading launched at offset $d$. Its crossing edge $v_d$ and final jump edge $t_d$ are in the physical clock of the original branch.

**Ordering.** For any two launch offsets $d<e$, one must have
$$
 v_d\le t_d<v_e\le t_e.
$$
More strongly, at every edge $s\ge v_e$ the earlier reading lies beyond its upper cutoff, $C_s>21mX$. A jump there on that earlier reading would contradict survival.

Indeed the later multiplier $n=P_e/27$ is at least $27m$. No two BA endings can be one step apart, each completed BA contributes a factor 27, and each extra intervening row contributes at least 3. Thus
$$
 8C_s\ge C_{v_e+1}>12n(X-1)\ge11nX\ge297mX>8\cdot21mX.
$$
The upper cutoff from the window theorem proves the assertion. This is formalized as `Link.launch_gap`, `Path.past_cutoff`, `Link.quiet_after_crossing` and `Terminal.ordered` in [Terminal.lean](Relaunch/Terminal.lean).

**No four consecutive final jumps.** Among every four consecutive physical edges at most three can be the final jumps of distinct readings. If the first is at $t$ with multiplier $m$ and the fourth at $v$ with multiplier $k$, then $k\ge27^3m$. For $v\le t+3$ we would have
$$
 11\cdot27^3mX\le 11kX<C_{v+1}\le8^4 C_t\le 8^4\cdot21mX,
$$
impossible. The strict lower bound after a final jump holds because its reading has already crossed. See `Terminal.four`.

**Three consecutive final jumps require BABA at launch and BBBA at arrival.** Suppose the three launches have offsets $d<e<g$ and the final edges are $t,t+1,t+2$. Write $k=P_g/27$. Then
$$
 11\cdot27^2mX\le11kX<C_{t+3}\le 8^3\cdot21mX.
$$
If either launch gap contains a row in addition to BA, the lower bound gains a factor of at least three, which is impossible. If one of the three physical edges is A, the upper bound loses a factor of four, also impossible. Thus $e=d+2$, $g=d+4$ with BABA beginning at $d$, and BBB beginning at $t$.

If edge $t+3$ is B as well, the last reading is already past its final jump and has digit zero there. Let $Q=P_{t+3}/k$ and $x=x_{t+3}$. Quiet on B implies $Q>21x$. From $P_{t+3}(X-1)\le C_{t+3}(x-1)$ one gets
$$
 C_{t+3}>21k(X-1)\ge19kX\ge 19\cdot27^2mX>8^3\cdot21mX.
$$
So the fourth row is A. See `Terminal.after_B` and `Terminal.triple`.

**Finite sharpness and remaining question.** For $u=32\,663\,079\,099$, the readings at offsets $0,2,4$ cross at edges $18,20,21$ and make their last observed jumps at $19,20,21$. The physical rows from edge 19 are BBBA. The orbit then stops at $23\,223\,155\,877\,922$. In particular the triple arrangement can occur on ordinary finite data. [check_terminal.py](check_terminal.py) reproduces this example and checks 65,536 finite representative words, including 2,100 pairs for which both final windows and following edges are available.

This supplies a sufficient beyond-window test involving just two launches. It does not establish that any fixed candidate must fail the ordering, or that a fourth adjacent final jump is unavoidable.
