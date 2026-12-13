#!/usr/bin/env python3
"""Independently verify the stopping-time certificates by direct Collatz runs.

The verifier does not import the generator.  For every certificate it:
  * checks the stated symbolic affine map is the one obtained from the
    certificate's parity string;
  * checks the inequality on the smallest allowed representative n>=2;
  * directly iterates the Collatz map from that representative for j steps
    and compares with T^j(n)=(a*n+b)/d;
  * repeats the direct check on five random representatives of every class
    (bit lengths 16, 32, 64, 128 and 256);
  * separately checks the first-k parity dependence on the residue class;
  * exhaustively checks direct stopping for certified classes among
    n=2..limit-1, using the k=16 certificate table.

It also includes a negative control showing that a deliberately corrupted
certificate is rejected.  This validates the checker, not the conjecture.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import random
import sys
import time
from collections import Counter
from datetime import datetime, timezone


def collatz(n: int) -> int:
    """Standard Collatz map T(n)=n/2 if even, 3n+1 if odd."""
    if n <= 0:
        raise ValueError("Collatz map is only used on positive integers")
    return n // 2 if n % 2 == 0 else 3 * n + 1


def affine_from_parity(parity: str) -> tuple[int, int, int]:
    """Recompute (a,b,d) in T^t(n)=(a*n+b)/d from a parity string.

    This is an independent implementation of the affine rewrite.  A 0 bit
    means the current value is even: y -> y/2.  A 1 bit means odd:
    y -> 3y+1.
    """
    a, b, d = 1, 0, 1
    for p in parity:
        if p == "0":
            d *= 2
        elif p == "1":
            a *= 3
            b = 3 * b + d
        else:
            raise ValueError(f"bad parity bit {p!r}")
    return a, b, d


def expected_n_min(r: int, modulus: int) -> int:
    """Smallest n>=2 in residue class r modulo modulus."""
    if r == 0:
        return modulus
    if r == 1:
        return modulus + 1
    return r


def direct_run(n: int, steps: int) -> tuple[int, list[int], int | None]:
    """Run the standard Collatz map directly for `steps` steps.

    Returns (T^steps(n), parity bits of the values before each step, first
    t<=steps with T^t(n)<n).  This does no affine tracking.
    """
    current = n
    bits: list[int] = []
    first_drop: int | None = None
    for t in range(1, steps + 1):
        bits.append(current & 1)
        current = collatz(current)
        if first_drop is None and current < n:
            first_drop = t
    return current, bits, first_drop


def check_certificate(cert: dict, k: int, exhaustive_n: int | None = None) -> dict:
    """Check one certificate on its minimum representative and optionally one n."""
    modulus = 1 << k
    r = cert["r"]
    j = cert["j"]
    a, b, d = cert["a"], cert["b"], cert["d"]
    n_min = cert["n_min"]
    parity = cert["parity"]

    if not (0 <= r < modulus):
        raise AssertionError(f"residue {r} out of range for k={k}")
    if not (1 <= j <= k):
        raise AssertionError(f"j={j} not in 1..k={k}")
    if len(parity) != j:
        raise AssertionError("parity length does not equal j")
    expected_a, expected_b, expected_d = affine_from_parity(parity)
    if (a, b, d) != (expected_a, expected_b, expected_d):
        raise AssertionError("stored affine map does not match parity string")
    if d <= 0 or d & (d - 1):
        raise AssertionError("d is not a positive power of two")
    if a != 3 ** parity.count("1"):
        raise AssertionError("a is not 3^(number of odd steps)")
    expected_min = expected_n_min(r, modulus)
    if n_min != expected_min:
        raise AssertionError(f"n_min={n_min}, expected {expected_min}")
    if n_min < 2 or n_min % modulus != r:
        raise AssertionError("n_min is not an allowed class member")

    # The inequality proof needs a<d (monotone decreasing), or a==d (constant).
    if a > d:
        raise AssertionError("a>d cannot give a uniform descent certificate")
    if (a - d) * n_min + b >= 0:
        raise AssertionError("affine inequality fails at n_min")

    n = n_min if exhaustive_n is None else exhaustive_n
    if exhaustive_n is not None and n % modulus != r:
        raise AssertionError("exhaustive representative is not in the class")
    current, bits, first_drop = direct_run(n, j)
    if "".join(str(bit) for bit in bits) != parity:
        raise AssertionError("direct parity prefix does not match certificate")
    numerator = a * n + b
    if numerator % d != 0:
        raise AssertionError("affine numerator is not divisible by d")
    if current != numerator // d:
        raise AssertionError("direct T^j(n) does not match affine formula")
    if first_drop is None or first_drop > j:
        raise AssertionError("direct orbit did not drop below n within j steps")
    return {"n": n, "first_drop": first_drop, "bits": bits}


def parity_prefix(n: int, k: int) -> str:
    current = n
    bits: list[int] = []
    for _ in range(k):
        bits.append(current & 1)
        current = collatz(current)
    return "".join(str(bit) for bit in bits)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", default="out/pilot-sat-4/certificates.json")
    parser.add_argument("--outdir", default="out/pilot-sat-4")
    parser.add_argument("--reps-per-certificate", type=int, default=5)
    parser.add_argument("--exhaustive-limit", type=int, default=1 << 20)
    parser.add_argument("--seed", type=int, default=20261213)
    args = parser.parse_args()

    if args.reps_per_certificate < 1:
        parser.error("--reps-per-certificate must be >= 1")
    if args.exhaustive_limit < 3:
        parser.error("--exhaustive-limit must be >= 3")

    started = time.time()
    with open(args.certificates, "rb") as fh:
        raw = fh.read()
    cert_sha256 = hashlib.sha256(raw).hexdigest()
    document = json.loads(raw)

    rng = random.Random(args.seed)
    representative_bit_lengths = [16, 32, 64, 128, 256]
    if args.reps_per_certificate != len(representative_bit_lengths):
        # Keep the bit-length mix explicit if a different count is requested.
        representative_bit_lengths = [
            [16, 32, 64, 128, 256][i % 5] for i in range(args.reps_per_certificate)
        ]

    certificate_count = 0
    classes_checked = 0
    n_min_checks = 0
    random_representatives = 0
    random_first_drops: Counter[int] = Counter()
    parity_pairs = 0
    parity_pair_failures = 0
    failures: list[dict] = []

    for k_str, block in sorted(
        document["certificate_lists_by_k"].items(), key=lambda item: int(item[0])
    ):
        k = int(k_str)
        modulus = 1 << k
        certs = block["certificates"]
        classes_checked += len(certs)
        if len(certs) + len(block["unresolved_residues"]) != modulus:
            failures.append({"kind": "class_partition", "k": k})
            continue

        for cert in certs:
            certificate_count += 1
            try:
                check_certificate(cert, k)
                n_min_checks += 1
            except AssertionError as exc:
                failures.append(
                    {"kind": "n_min", "k": k, "r": cert.get("r"), "error": str(exc)}
                )
                continue

            for bit_len in representative_bit_lengths:
                q = rng.getrandbits(bit_len)
                if q == 0:
                    q = 1
                n = cert["r"] + modulus * q
                try:
                    result = check_certificate(cert, k, exhaustive_n=n)
                    random_first_drops[result["first_drop"]] += 1
                    random_representatives += 1
                except AssertionError as exc:
                    failures.append(
                        {
                            "kind": "random_representative",
                            "k": k,
                            "r": cert["r"],
                            "n": n,
                            "error": str(exc),
                        }
                    )

    # Independent check that the first k parity bits really depend only on
    # the residue class, for every class at every k.
    for k in range(1, int(document["k_range"][1]) + 1):
        modulus = 1 << k
        for r in range(modulus):
            n1 = expected_n_min(r, modulus)
            n2 = n1 + modulus
            parity_pairs += 1
            if parity_prefix(n1, k) != parity_prefix(n2, k):
                parity_pair_failures += 1
                failures.append(
                    {"kind": "parity_dependence", "k": k, "r": r, "n1": n1, "n2": n2}
                )

    # Exhaustive direct check over small n for the k=16 table.  Any n whose
    # residue class has a certificate must descend within that certificate's j.
    exhaustive_checked = 0
    exhaustive_skipped_uncertified = 0
    exhaustive_first_drops: Counter[int] = Counter()
    k = int(document["k_range"][1])
    modulus = 1 << k
    block = document["certificate_lists_by_k"][str(k)]
    lookup = {cert["r"]: cert for cert in block["certificates"]}
    for n in range(2, args.exhaustive_limit):
        cert = lookup.get(n % modulus)
        if cert is None:
            exhaustive_skipped_uncertified += 1
            continue
        try:
            result = check_certificate(cert, k, exhaustive_n=n)
            exhaustive_checked += 1
            exhaustive_first_drops[result["first_drop"]] += 1
        except AssertionError as exc:
            failures.append(
                {"kind": "exhaustive_n", "k": k, "n": n, "error": str(exc)}
            )

    # Negative control: the checker must reject a deliberately corrupted
    # certificate.  Use a real certificate and add a huge positive constant b.
    negative_control_rejected = False
    for k_str, block in sorted(
        document["certificate_lists_by_k"].items(), key=lambda item: int(item[0])
    ):
        if block["certificates"]:
            negative_k = int(k_str)
            corrupt = dict(block["certificates"][0])
            corrupt["b"] = 10**1000
            try:
                check_certificate(corrupt, negative_k)
            except AssertionError:
                negative_control_rejected = True
            break

    result = {
        "experiment": "pilot-sat-4",
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "python": platform.python_version(),
        "platform": platform.platform(),
        "certificates_file": args.certificates,
        "certificates_sha256": cert_sha256,
        "seed": args.seed,
        "reps_per_certificate": args.reps_per_certificate,
        "representative_bit_lengths": representative_bit_lengths,
        "k_max": int(document["k_range"][1]),
        "certificate_count": certificate_count,
        "classes_with_certificates": classes_checked,
        "n_min_checks": n_min_checks,
        "random_representatives_checked": random_representatives,
        "random_first_drop_histogram": {
            str(j): random_first_drops[j] for j in sorted(random_first_drops)
        },
        "parity_dependence_pairs_checked": parity_pairs,
        "parity_dependence_failures": parity_pair_failures,
        "exhaustive_limit": args.exhaustive_limit,
        "exhaustive_certified_n_checked": exhaustive_checked,
        "exhaustive_uncertified_n_skipped": exhaustive_skipped_uncertified,
        "exhaustive_first_drop_histogram": {
            str(j): exhaustive_first_drops[j] for j in sorted(exhaustive_first_drops)
        },
        "negative_control_rejected": negative_control_rejected,
        "failure_count": len(failures),
        "failures": failures[:20],
        "runtime_seconds": time.time() - started,
        "all_pass": (
            not failures
            and n_min_checks == certificate_count
            and random_representatives
            == certificate_count * args.reps_per_certificate
            and parity_pair_failures == 0
            and negative_control_rejected
        ),
    }

    out_path = f"{args.outdir}/verification.json"
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=2, sort_keys=True)
        fh.write("\n")

    log_path = f"{args.outdir}/verification.log"
    with open(log_path, "w", encoding="utf-8") as fh:
        fh.write(f"experiment=pilot-sat-4\n")
        fh.write(f"command={sys.executable} {' '.join(sys.argv)}\n")
        fh.write(f"certificates_sha256={cert_sha256}\n")
        for key in [
            "k_max",
            "certificate_count",
            "classes_with_certificates",
            "n_min_checks",
            "random_representatives_checked",
            "parity_dependence_pairs_checked",
            "parity_dependence_failures",
            "exhaustive_limit",
            "exhaustive_certified_n_checked",
            "exhaustive_uncertified_n_skipped",
            "negative_control_rejected",
            "failure_count",
            "runtime_seconds",
            "all_pass",
        ]:
            fh.write(f"{key}={result[key]}\n")
        fh.write("ALL_VERIFICATION_PASS=True\n" if result["all_pass"] else "ALL_VERIFICATION_PASS=False\n")

    print(json.dumps({key: result[key] for key in [
        "certificate_count",
        "n_min_checks",
        "random_representatives_checked",
        "parity_dependence_pairs_checked",
        "parity_dependence_failures",
        "exhaustive_certified_n_checked",
        "negative_control_rejected",
        "failure_count",
        "runtime_seconds",
        "all_pass",
    ]}, indent=2))
    return 0 if result["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
