#!/usr/bin/env python3
"""Bernstein--Lagarias 3x+1 conjugacy Phi, truncated modulo 2^k.

For x in Z_2 with binary expansion x = sum_j 2^{d_j}
(d_0 < d_1 < ...; only finitely many bits for nonnegative integers),
the Bernstein (1994) / Bernstein--Lagarias (1996) map is

    Phi(x) = - sum_{j >= 0} 3^{-(j+1)} 2^{d_j}       (all in Z_2).

Modulo 2^k only the set bits d_j < k matter, so this can be evaluated
exactly with Python integers.  A second, independent implementation uses
the recurrences

    Phi(2u)   = 2 Phi(u)
    Phi(2u+1) = (2 Phi(u) - 1) / 3,

processing bits from most significant to least significant.  The two
implementations are cross-checked in main().

Only Python 3's standard library is used.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import os
import sys
from typing import Iterable


def _mask(k: int) -> int:
    if not (1 <= k <= 65):
        raise ValueError(f"k must be in 1..65 (64 for reported values; 65 auxiliary for division), got {k}")
    return (1 << k) - 1


def phi_mod_rank(x: int, k: int) -> int:
    """Phi(x) mod 2^k via the defining weighted set-bit sum.

    x is interpreted modulo 2^k.  Terms with set-bit position d >= k are
    zero modulo 2^k, so taking x mod 2^k loses no information.
    """
    mask = _mask(k)
    x &= mask
    inv3 = pow(3, -1, 1 << k)
    coeff = 1  # 3^{-(j+1)} for the next set bit, initially j=0
    ans = 0
    while x:
        low = x & -x
        d = low.bit_length() - 1
        coeff = (coeff * inv3) & mask
        ans = (ans - ((low & mask) * coeff)) & mask
        x ^= low
    return ans


def phi_mod_recurrence(x: int, k: int) -> int:
    """Independent computation of Phi(x) mod 2^k from its binary digits.

    Reads the k relevant bits of x from most significant to least
    significant and applies Phi(2u+b) = 2 Phi(u) if b=0, else
    (2 Phi(u)-1)/3.  Division by 3 is multiplication by 3^{-1} mod 2^k.
    """
    mask = _mask(k)
    inv3 = pow(3, -1, 1 << k)
    y = 0
    for bit_index in range(k - 1, -1, -1):
        y = (2 * y) & mask
        if (x >> bit_index) & 1:
            y = ((y - 1) * inv3) & mask
    return y


def phi_table(n_max: int, k: int) -> list[int]:
    """Return [Phi(0) mod 2^k, ..., Phi(n_max-1) mod 2^k] in O(n_max).

    This is a table form of phi_mod_recurrence: for u=x//2,
        Phi(2u)   = 2 Phi(u),
        Phi(2u+1) = (2 Phi(u)-1)/3.
    """
    if n_max < 0:
        raise ValueError("n_max must be nonnegative")
    mask = _mask(k)
    inv3 = pow(3, -1, 1 << k)
    values = [0] * n_max
    for x in range(1, n_max):
        y = (2 * values[x >> 1]) & mask
        if x & 1:
            y = ((y - 1) * inv3) & mask
        values[x] = y
    return values


def shortcut_T(y: int, k: int) -> int:
    """Collatz shortcut T(y)=y/2 (even), (3y+1)/2 (odd), mod 2^k.

    y may be supplied at precision > k; only the output is truncated.
    """
    mask = _mask(k)
    if y & 1:
        return ((3 * y + 1) // 2) & mask
    return (y // 2) & mask


def parity_table(n_max: int) -> dict:
    """Count parity agreement between n and Phi(n) mod 2^64."""
    counts = {
        "n_even_phi_even": 0,
        "n_even_phi_odd": 0,
        "n_odd_phi_even": 0,
        "n_odd_phi_odd": 0,
    }
    first_mismatch = None
    for n in range(n_max):
        p = phi_mod_rank(n, 64) & 1
        key = ("n_even_" if n % 2 == 0 else "n_odd_") + ("phi_even" if p == 0 else "phi_odd")
        counts[key] += 1
        if p != (n & 1) and first_mismatch is None:
            first_mismatch = n
    return {"counts": counts, "mismatches": 0 if first_mismatch is None else ">=1",
            "first_mismatch_n": first_mismatch}


def check_shift_all_n(n_max: int, k: int, values: list[int] | None = None) -> dict:
    """Check Phi(S(n)) = T(Phi(n)) on n < n_max, where S(n)=floor(n/2).

    Equivalently:
      n even: Phi(n)       == 2 Phi(n/2)          (mod 2^k)
      n odd : 3 Phi(n) + 1 == 2 Phi((n-1)/2)      (mod 2^k)
    Both sides are evaluated from k-bit truncations only.
    """
    mask = _mask(k)
    if values is None:
        values = phi_table(n_max, k)
    bad_even = bad_odd = 0
    first_bad = None
    for n in range(n_max):
        u = n >> 1
        y = values[n]
        yu = values[u]
        if n & 1:
            ok = ((3 * y + 1) - 2 * yu) & mask == 0
        else:
            ok = (y - 2 * yu) & mask == 0
        if not ok:
            if n & 1:
                bad_odd += 1
            else:
                bad_even += 1
            if first_bad is None:
                first_bad = n
    return {
        "k": k,
        "n_tested": n_max,
        "bad_even": bad_even,
        "bad_odd": bad_odd,
        "first_bad_n": first_bad,
    }


def fixed_point_checks(k: int) -> dict:
    """Check the known values Phi(-1)=-1, Phi(1/3)=1/3,
    Phi(1)=-1/3, Phi(-1/3)=1 modulo 2^k."""
    mask = _mask(k)
    inv3 = pow(3, -1, 1 << k)
    inputs = {
        "-1": mask,
        "1/3": inv3,
        "1": 1,
        "-1/3": (-inv3) & mask,
    }
    expected = {
        "-1": mask,
        "1/3": inv3,
        "1": (-inv3) & mask,
        "-1/3": 1,
    }
    out = {}
    for name in inputs:
        got = phi_mod_rank(inputs[name], k)
        out[name] = {"input_residue_hex": hex(inputs[name]),
                     "phi_residue_hex": hex(got),
                     "expected_hex": hex(expected[name]),
                     "ok": got == expected[name]}
    return out


def permutation_stats(k: int, max_order_k: int = 20) -> dict:
    """Exhaustively test that Phi mod 2^k is a permutation and compute order."""
    size = 1 << k
    perm = phi_table(size, k)
    seen = bytearray(size)
    for x, y in enumerate(perm):
        if seen[y]:
            return {"k": k, "size": size, "permutation": False,
                    "collision_at_x": x, "collision_value": y}
        seen[y] = 1
    order = 1
    visited = bytearray(size)
    cycle_lengths = []
    for x in range(size):
        if not visited[x]:
            length = 0
            y = x
            while not visited[y]:
                visited[y] = 1
                y = perm[y]
                length += 1
            cycle_lengths.append(length)
            order = math.lcm(order, length)
    return {
        "k": k,
        "size": size,
        "permutation": True,
        "cycle_count": len(cycle_lengths),
        "order": order,
        "order_equals_2_pow_k_minus_4": (order == (1 << (k - 4))) if k >= 4 else None,
        "cycle_length_histogram": {str(l): cycle_lengths.count(l)
                                   for l in sorted(set(cycle_lengths))},
    }


def run_checks(n_max: int, report_k: int, perm_max_k: int) -> dict:
    if n_max > (1 << 16):
        raise ValueError("this pilot is defined for n < 2^16")
    result = {
        "definition": {
            "map": "Phi(x) = -sum_j 3^{-(j+1)} 2^{d_j}, x=sum_j 2^{d_j}",
            "shortcut": "T(y)=y/2 if even, (3y+1)/2 if odd",
            "shift": "S(x)=floor(x/2), the one-sided binary shift dropping the least significant bit",
        },
        "n_max": n_max,
        "report_k": report_k,
        "permutation_max_k": perm_max_k,
    }

    # Values used repeatedly.  Build at 64 bits, then cross-check every
    # entry against the independent weighted set-bit implementation.
    phi64 = phi_table(n_max, report_k)
    mism = []
    for n, b in enumerate(phi64):
        a = phi_mod_rank(n, report_k)
        if a != b:
            mism.append({"n": n, "rank": a, "table_recurrence": b})
            if len(mism) >= 10:
                break
    result["implementation_crosscheck"] = {
        "k": report_k,
        "n_tested": n_max,
        "mismatches": len(mism),
        "examples": mism,
    }

    # Parity of Phi(n) mod 2^64.
    counts = {
        "n_even_phi_even": 0,
        "n_even_phi_odd": 0,
        "n_odd_phi_even": 0,
        "n_odd_phi_odd": 0,
    }
    first_parity_mismatch = None
    for n, y in enumerate(phi64):
        p = y & 1
        key = ("n_even_" if n % 2 == 0 else "n_odd_") + ("phi_even" if p == 0 else "phi_odd")
        counts[key] += 1
        if p != (n & 1) and first_parity_mismatch is None:
            first_parity_mismatch = n
    result["parity"] = {
        "counts": counts,
        "mismatches": 0 if first_parity_mismatch is None else ">=1",
        "first_mismatch_n": first_parity_mismatch,
    }

    # Truncation compatibility / inverse-limit (solenoidal) property:
    # Phi(x) mod 2^k must reduce to Phi(x) mod 2^m for m<k.  Adjacent
    # level checks suffice, and are run for every k=1..64 and every n.
    trunc_bad = 0
    first_trunc_bad = None
    prev = []
    shift_checks = []
    for k in range(1, report_k + 1):
        vals = phi_table(n_max, k)
        if prev:
            mask_prev = (1 << (k - 1)) - 1
            for n in range(n_max):
                if (vals[n] & mask_prev) != prev[n]:
                    trunc_bad += 1
                    if first_trunc_bad is None:
                        first_trunc_bad = {"k": k, "n": n}
                    break
        shift_checks.append(check_shift_all_n(n_max, k, vals))
        prev = vals
    result["truncation_compatibility"] = {
        "n_tested": n_max,
        "k_levels": [1, report_k],
        "violations": trunc_bad,
        "first_violation": first_trunc_bad,
    }
    result["shift_checks"] = {
        "n_tested_per_k": n_max,
        "k_range": [1, report_k],
        "levels_with_violations": [r for r in shift_checks
                                   if r["bad_even"] or r["bad_odd"]],
        "all_ok": all(not (r["bad_even"] or r["bad_odd"]) for r in shift_checks),
    }

    # Directly evaluate T on a (k+1)-bit Phi, then divide by 2.  This
    # checks T(Phi(n)) = Phi(floor(n/2)) modulo 2^k exactly.
    phi_ext = phi_table(n_max, report_k + 1)
    direct_bad = 0
    first_direct_bad = None
    for n in range(n_max):
        u = n >> 1
        t = shortcut_T(phi_ext[n], report_k)
        target = phi64[u]
        if t != target:
            direct_bad += 1
            if first_direct_bad is None:
                first_direct_bad = {"n": n, "phi_ext": phi_ext[n],
                                    "T_phi": t, "phi_shift": target}
    result["direct_shift_conjugacy"] = {
        "n_tested": n_max,
        "k": report_k,
        "auxiliary_phi_precision_k_plus_1": report_k + 1,
        "violations": direct_bad,
        "first_violation": first_direct_bad,
    }

    # Fixed points and 2-cycle at every k <= 64.
    fp = {}
    for k in range(1, report_k + 1):
        c = fixed_point_checks(k)
        fp[str(k)] = {name: c[name]["ok"] for name in c}
    result["fixed_point_checks"] = {
        "k_range": [1, report_k],
        "all_ok": all(all(v.values()) for v in fp.values()),
        "per_k_ok": fp,
    }

    # Exhaustive permutation and order checks for small k.
    perms = [permutation_stats(k) for k in range(1, perm_max_k + 1)]
    result["permutation_checks"] = {
        "k_range": [1, perm_max_k],
        "all_permutations": all(r["permutation"] for r in perms),
        "results": perms,
    }
    return result


def write_phi_table(path: str, n_max: int, k: int) -> None:
    values = phi_table(n_max, k)
    with open(path, "w", newline="") as fh:
        w = csv.writer(fh, delimiter="\t", lineterminator="\n")
        w.writerow(["n", "n_hex", "phi_mod_2k_hex", "phi_parity", "n_parity"])
        for n, v in enumerate(values):
            w.writerow([n, hex(n), hex(v), v & 1, n & 1])


def main(argv: Iterable[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n-max", type=int, default=1 << 16,
                    help="exclusive upper bound on n (max 65536)")
    ap.add_argument("--k", type=int, default=64, help="reported truncation precision (1..64)")
    ap.add_argument("--perm-max-k", type=int, default=20,
                    help="largest k for exhaustive permutation/order checks")
    ap.add_argument("--outdir", default=os.path.join(os.path.dirname(__file__), "out"))
    args = ap.parse_args(argv)
    if not (1 <= args.k <= 64):
        ap.error("--k must be in 1..64")
    if not (1 <= args.perm_max_k <= 24):
        ap.error("--perm-max-k must be in 1..24")
    os.makedirs(args.outdir, exist_ok=True)

    result = run_checks(args.n_max, args.k, args.perm_max_k)
    json_path = os.path.join(args.outdir, "phi_results.json")
    with open(json_path, "w") as fh:
        json.dump(result, fh, indent=2, sort_keys=True)
        fh.write("\n")

    table_path = os.path.join(args.outdir, "phi_n_mod2_64.tsv")
    write_phi_table(table_path, args.n_max, args.k)

    # Concise human-readable log.
    pc = result["parity"]
    print("Bernstein-Lagarias Phi pilot")
    print(f"n < {args.n_max}; reported precision 2^{args.k}")
    print(f"implementation cross-check at k={args.k}: {result['implementation_crosscheck']}")
    print(f"parity counts: {pc['counts']}; mismatches={pc['mismatches']}; first={pc['first_mismatch_n']}")
    print(f"truncation compatibility: {result['truncation_compatibility']}")
    print(f"shift checks k=1..{args.k}: {result['shift_checks']}")
    print(f"direct T(Phi(n)) check at k={args.k}: {result['direct_shift_conjugacy']}")
    print(f"fixed points at k=1..{args.k}: all_ok={result['fixed_point_checks']['all_ok']}")
    perms = result["permutation_checks"]
    print(f"permutation checks k=1..{args.perm_max_k}: all_permutations={perms['all_permutations']}")
    for r in perms["results"]:
        if r["k"] >= 6:
            print(f"  k={r['k']}: permutation={r['permutation']} order={r['order']} "
                  f"2^(k-4)={1 << (r['k']-4)} cycle_count={r['cycle_count']}")
    print(f"wrote {json_path}")
    print(f"wrote {table_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
