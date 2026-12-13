#!/usr/bin/env python3
"""Generate finite stopping-time certificates for Collatz residue classes.

For each k = 1..K and each residue r mod 2^k, follow the parity branch fixed by
the class while carrying an exact affine expression

    T^t(n) = (a_t n + b_t) / d_t,    d_t = 2^(number of even steps so far).

At every prefix t <= k we test whether the affine expression is below n for
every positive n >= 2 in the class.  If it is, the class gets a certificate
(k, r, j=t, a_t, b_t, d_t).  Classes without such a certificate in their first
k parity bits are reported as needing further splitting (a larger modulus).

This is a finite computer check of the stated residue-class certificates.  It
is not evidence or a proof of the Collatz conjecture.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import platform
import sys
import time
from collections import Counter
from datetime import datetime, timezone

EXPERIMENT = "pilot-sat-4"
DEFAULT_MAX_K = 16


def collatz(n: int) -> int:
    """Standard Collatz map T(n)=n/2 if even, 3n+1 if odd."""
    if n <= 0:
        raise ValueError("Collatz map is only used on positive integers")
    return n // 2 if n % 2 == 0 else 3 * n + 1


def positive_class_min(r: int, modulus: int) -> int:
    """Smallest integer n >= 2 in the residue class r (mod modulus).

    The conjecture statement is about positive n, and n=1 is the exceptional
    point that never drops below itself: 1 -> 4 -> 2 -> 1.  We therefore
    exclude n=1 from every certificate and make the domain explicit.
    """
    if not (0 <= r < modulus):
        raise ValueError("residue out of range")
    if r == 0:
        return modulus
    if r == 1:
        return modulus + 1  # 1 is excluded; the next member is 1+modulus
    return r


def parity_is_fixed_by_class(a: int, modulus: int, d: int) -> bool:
    """Whether y=(a*n+b)/d has the same parity for all n in the class.

    Two members differ by modulus*q, so for the current affine expression the
    parity difference is a*modulus*q/d.  At a decision made after t <= k-1
    steps, d has at most k-1 factors of two, so this difference is even.
    """
    delta_num = a * modulus
    if delta_num % d != 0:
        return False
    return (delta_num // d) % 2 == 0


def certificate_for_class(r: int, k: int) -> tuple[dict | None, int]:
    """Return (certificate, number_of_prefix_steps_examined).

    A certificate is found at the first prefix length j for which the exact
    affine image is below n for every n >= 2 in the class.  The class parity
    bits are decided symbolically: at each step the parity is proved constant
    across the class before the affine map is updated.
    """
    modulus = 1 << k
    n_rep = modulus if r == 0 else r  # any member; 0 itself is not in the domain
    n_min = positive_class_min(r, modulus)

    a, b, d = 1, 0, 1  # T^0(n) = (1*n + 0)/1
    parity_bits: list[int] = []

    for t in range(1, k + 1):
        if a * n_rep + b != ((a * n_rep + b) // d) * d:
            raise AssertionError("symbolic expression is not integral on class")
        if not parity_is_fixed_by_class(a, modulus, d):
            raise AssertionError("parity decision is not fixed by the class")

        numerator = a * n_rep + b
        p = (numerator // d) & 1
        parity_bits.append(p)

        if p == 0:
            # T(y) = y/2
            d *= 2
        else:
            # T(y) = 3y+1 = (3a*n + 3b + d)/d
            a *= 3
            b = 3 * b + d

        # The affine image after t steps is (a*n+b)/d.  If a<d, the
        # difference image-n is increasing in n, so checking the smallest
        # n>=2 in the class proves the inequality for the whole class.
        if a < d and (a - d) * n_min + b < 0:
            return make_certificate(r, k, t, a, b, d, n_min, parity_bits), t
        if a == d and b < 0:
            return make_certificate(r, k, t, a, b, d, n_min, parity_bits), t

    return None, k


def make_certificate(
    r: int,
    k: int,
    j: int,
    a: int,
    b: int,
    d: int,
    n_min: int,
    parity_bits: list[int],
) -> dict:
    return {
        "r": r,
        "j": j,
        "a": a,
        "b": b,
        "d": d,
        "n_min": n_min,
        "parity": "".join(str(p) for p in parity_bits),
    }


def generate(max_k: int) -> tuple[dict, list[dict]]:
    started = time.time()
    by_k: dict[str, dict] = {}
    summary_rows: list[dict] = []

    for k in range(1, max_k + 1):
        modulus = 1 << k
        certs: list[dict] = []
        unresolved: list[int] = []
        j_hist: Counter[int] = Counter()

        for r in range(modulus):
            cert, _examined = certificate_for_class(r, k)
            if cert is None:
                unresolved.append(r)
            else:
                certs.append(cert)
                j_hist[cert["j"]] += 1

        row = {
            "k": k,
            "modulus": modulus,
            "total_classes": modulus,
            "certified_classes": len(certs),
            "needs_further_splitting": len(unresolved),
            "fraction_certified": len(certs) / modulus,
            "max_j": max(j_hist) if j_hist else 0,
            "j_histogram": {str(j): j_hist[j] for j in sorted(j_hist)},
        }
        summary_rows.append(row)
        by_k[str(k)] = {
            **row,
            "unresolved_residues": unresolved,
            "certificates": certs,
        }

    document = {
        "experiment": EXPERIMENT,
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "map": "standard Collatz T(n)=n/2 if n even, 3n+1 if n odd",
        "step_count_convention": "standard T steps, not accelerated/shortcut steps",
        "domain": "positive integers n >= 2; n=1 is excluded because its orbit never drops below 1",
        "class_definition": "residue r modulo 2^k, including the smallest positive class member n>=2",
        "certificate_meaning": (
            "for every n>=2 with n == r (mod 2^k), some T^t(n) with 1<=t<=j is < n; "
            "the stored (a,b,d) satisfy T^j(n)=(a*n+b)/d and (a*n+b)/d < n for all such n"
        ),
        "splitting_meaning": (
            "a class is counted as needing no further splitting when the first k parity bits "
            "and the symbolic affine track already yield a certificate; the rest need a larger "
            "modulus / more parity bits"
        ),
        "k_range": [1, max_k],
        "summary_by_k": summary_rows,
        "certificate_lists_by_k": by_k,
        "runtime_seconds": time.time() - started,
    }
    return document, summary_rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=DEFAULT_MAX_K)
    parser.add_argument("--outdir", default="out/pilot-sat-4")
    parser.add_argument("--compact", action="store_true", help="write compact JSON")
    args = parser.parse_args()

    if args.max_k < 1:
        parser.error("--max-k must be >= 1")

    os.makedirs(args.outdir, exist_ok=True)
    started = time.time()
    document, rows = generate(args.max_k)
    document["runtime_seconds"] = time.time() - started

    cert_path = os.path.join(args.outdir, "certificates.json")
    with open(cert_path, "w", encoding="utf-8") as fh:
        if args.compact:
            json.dump(document, fh, separators=(",", ":"), sort_keys=True)
        else:
            json.dump(document, fh, indent=1, sort_keys=True)
        fh.write("\n")

    summary_path = os.path.join(args.outdir, "summary_by_k.json")
    with open(summary_path, "w", encoding="utf-8") as fh:
        json.dump(
            {
                "experiment": EXPERIMENT,
                "map": document["map"],
                "domain": document["domain"],
                "k_range": document["k_range"],
                "summary_by_k": rows,
                "runtime_seconds": document["runtime_seconds"],
                "command": " ".join([sys.executable] + sys.argv),
            },
            fh,
            indent=2,
            sort_keys=True,
        )
        fh.write("\n")

    csv_path = os.path.join(args.outdir, "summary_by_k.csv")
    with open(csv_path, "w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(
            fh,
            fieldnames=[
                "k",
                "modulus",
                "total_classes",
                "certified_classes",
                "needs_further_splitting",
                "fraction_certified",
                "max_j",
            ],
        )
        writer.writeheader()
        for row in rows:
            writer.writerow(
                {
                    "k": row["k"],
                    "modulus": row["modulus"],
                    "total_classes": row["total_classes"],
                    "certified_classes": row["certified_classes"],
                    "needs_further_splitting": row["needs_further_splitting"],
                    "fraction_certified": f"{row['fraction_certified']:.12f}",
                    "max_j": row["max_j"],
                }
            )

    with open(cert_path, "rb") as fh:
        digest = hashlib.sha256(fh.read()).hexdigest()

    log_path = os.path.join(args.outdir, "generation.log")
    with open(log_path, "w", encoding="utf-8") as fh:
        fh.write(f"experiment={EXPERIMENT}\n")
        fh.write(f"command={sys.executable} {' '.join(sys.argv)}\n")
        fh.write(f"python={platform.python_version()} platform={platform.platform()}\n")
        fh.write(f"max_k={args.max_k}\n")
        fh.write("k,total,certified,needs_further_splitting,fraction,max_j\n")
        for row in rows:
            fh.write(
                f"{row['k']},{row['total_classes']},{row['certified_classes']},"
                f"{row['needs_further_splitting']},{row['fraction_certified']:.12f},"
                f"{row['max_j']}\n"
            )
        fh.write(f"total_certificates={sum(r['certified_classes'] for r in rows)}\n")
        fh.write(f"total_classes_all_k={sum(r['total_classes'] for r in rows)}\n")
        fh.write(f"certificates_sha256={digest}\n")
        fh.write(f"runtime_seconds={document['runtime_seconds']:.6f}\n")
        fh.write("ALL_GENERATION_OK=True\n")

    print(f"wrote {cert_path}")
    print(f"wrote {summary_path}")
    print(f"wrote {csv_path}")
    print(f"wrote {log_path}")
    print(f"certificates_sha256={digest}")
    print("ALL_GENERATION_OK=True")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
