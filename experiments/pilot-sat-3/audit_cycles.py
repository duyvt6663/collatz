#!/usr/bin/env python3
"""Audit every cycle in the b=24 exhaustive JSONs with direct arithmetic."""
from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def T(n: int, c: int) -> int:
    return (3 * n + c) // 2 if n & 1 else n // 2


def main() -> int:
    rows = []
    all_ok = True
    for c in (1, 5):
        src = HERE / f"exhaustive_c{c}_b24.json"
        d = json.loads(src.read_text())
        for cyc in d["cycles"]:
            n = cyc["cycle"]
            ok_len = len(n) == cyc["L"]
            ok_steps = all(T(n[i], c) == n[(i + 1) % len(n)] for i in range(len(n)))
            ok_odds = sum(x & 1 for x in n) == cyc["K"]
            ok_bound = all(1 <= x < (1 << cyc["b"]) for x in n)
            ok_min = n[0] == min(n)
            ok = ok_len and ok_steps and ok_odds and ok_bound and ok_min
            all_ok &= ok
            rows.append({
                "c": c, "L": cyc["L"], "K": cyc["K"],
                "min": min(n), "max": max(n),
                "max_bit_length": max(n).bit_length(),
                "length_ok": ok_len, "steps_ok": ok_steps,
                "odd_count_ok": ok_odds, "bound_ok": ok_bound,
                "first_is_min": ok_min, "ok": ok,
                "cycle": n,
            })
    out = {"source_files": ["exhaustive_c1_b24.json", "exhaustive_c5_b24.json"],
           "n_cycles": len(rows), "all_ok": all_ok, "cycles": rows}
    p = HERE / "cycle_audit.json"
    p.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"cycles={len(rows)} all_ok={all_ok} -> {p}")
    for r in rows:
        print(f"c={r['c']} L={r['L']} K={r['K']} min={r['min']} max={r['max']} "
              f"bits={r['max_bit_length']} ok={r['ok']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
