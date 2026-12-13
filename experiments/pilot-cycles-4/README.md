# Pilot cycles 4: cycles of the 3x+k shortcut maps

This directory searches for cycles of the shortcut maps

`T_k(n) = n/2` for even `n`, and `T_k(n) = (3n+k)/2` for odd `n`,

for odd `k` from 1 to 99 that are not divisible by 3, over starting values
`1 <= n < 10^6`.

Run the exhaustive search from this directory:

```bash
python3 find_cycles.py
```

The default output directory is `out/`. `out/summary_by_k.csv` gives the
number of cycles and the smallest element of each cycle for each `k`.
`out/cycles_full.csv` contains the complete cycle listing for auditing.
