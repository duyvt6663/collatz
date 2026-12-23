# Cycle comparison through 67 local minima

This is a computational certificate for review. It uses the shortcut map and the grouped cycle theorem in [the 51-minima development, revision 85d2113](https://github.com/linhkid/collatz/tree/85d2113c45dc429a85971fe6d62b7d2add3b0080). The new inputs are checked by C++ and Python outside Lean. The calculation covers cycles with at most 67 local minima. Escape and longer cycles remain open.

The parameters are the first 18 caps of `Collatz/MCycles/Certificate51.lean` at that revision and two new caps. A cap $(r,N,B)$ bounds the total odd departures in $r$ consecutive rises from any positive odd integer below $2^N$ by $B$. Each rise consists of consecutive odd departures followed by all the halvings up to the next odd input. Continue even after reaching the trivial cycle.

| New cap | Check | Research record |
|---|---|---|
| $(24,30,101)$ | All 536,870,912 odd starts. Two attain 101, the first is 512609383. | [N7692](https://research-crafter.com/p/collatz/map?step=N7692) |
| $(11,36,72)$ | All 34,359,738,368 odd starts, using a parity cover. Only 37204553343 attains 72. | [N7706](https://research-crafter.com/p/collatz/map?step=N7706) and [N7707](https://research-crafter.com/p/collatz/map?step=N7707) |

## Reproduce the checks

Run in this folder. The fast check uses the supplied logs. It replays the maximizing inputs and all seven comparisons. The logs alone cannot certify exhaustive coverage.

```sh
python3 -I -B through67.py
```

For an exhaustive replay use a C++17 compiler with unsigned 128-bit integers and the leading and trailing zero builtins. Keep assertions enabled. The two searches may take several minutes.

```sh
set -e
run_dir=$(mktemp -d)
c++ -std=c++17 -O3 scan30.cpp -o "$run_dir/scan30"
c++ -std=c++17 -O3 eleven.cpp -o "$run_dir/eleven"
"$run_dir/scan30" > "$run_dir/scan30.txt"
cmp "$run_dir/scan30.txt" scan30.txt
"$run_dir/eleven" > "$run_dir/eleven.txt"
cmp "$run_dir/eleven.txt" eleven.txt
python3 -I -B through67.py "$run_dir"
```

In `scan30.txt` the columns give the number of rises, bit ceiling, maximum odd departures, least maximizer and number of maximizers. In `eleven.txt` they give the prefix visits, number of leaves followed individually, maximum, least maximizer and number of maximizers.

## Coverage

For an odd input $v=2^a u-1$ with $u$ odd, the next $a$ odd steps end at $3^a u-1$. The first search strips its powers of two and repeats this calculation. Width checks precede each product.

For the second search fix $i$ shortcut parities, let $j$ be their number of odd departures and write $x$ for the associated residue below $2^i$. Put $v=T^i x$. The lifts $x+2^i a$ have current values $v+3^j a$. The next parity determines the next bit uniquely. Starting with $x=1$, $v=2$ and $i=j=1$, the update preserves $v<3^j$. Thus the current value lies below $2^h$ with $h=36-i+\lceil j\log_2 3\rceil$.

Let $k$ count odd-to-even transitions inside the known word. Allow at most $11-k$ remaining odd runs, including any unfinished run. The array `cap30` comes from the first search. For at most four remaining runs we also have the existing cap $(4,38,51)$, deducting one for each unused run. A single remaining run costs at most $h$. The predicate `safe` discards a class only if the total is at most 71. A table counts every still unresolved continuation by $(i,j,k,\text{last parity})$. The walk follows both branches with positive count and checks 1,858,217,681 completed residues. At depth 36 an even current value closes a pending last odd run before the explicit replay.

## Rank comparison and its limits

The seven Farey rows in `through67.py` cover $1\le K<10^{17}$. Here $K$ counts odd departures around the cycle. The upper cutoff from `ManyRise.oddCap 67` is 98,397,781,518,085,434. We use the original verified 26-bit range, the slack $14331887572/10^{18}$, grid $(30,36,38,65)$, logarithm bounds and the proof of the grouped implication from the specified revision. The code implements `capacityRawAuxEps`, takes prefix maxima, applies `rankHeightAux`, then checks the rational lower bound from each Farey row. Every decision uses integers. The largest displayed ratio is below 0.934824.

On these fixed rows the check still passes at 78 in place of 72 and fails at 79. Removing any one cap also breaks the check. [W4608](https://research-crafter.com/p/collatz/docs/W4608) gives an eight-row variant that tolerates 83. [W4598](https://research-crafter.com/p/collatz/docs/W4598) describes the replay of the earlier inputs, including the 532-bit four-rise search. This folder does not rebuild those proofs.
