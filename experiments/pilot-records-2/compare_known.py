#!/usr/bin/env python3
"""Compare our peak-record table against known peak lines in tools/records-1e7.tsv."""
import argparse, csv, json, hashlib

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ours", required=True)
    ap.add_argument("--known", default="tools/records-1e7.tsv")
    ap.add_argument("--out-json", required=True)
    ap.add_argument("--out-tsv", required=True)
    args = ap.parse_args()
    ours_all = [(int(r["n"]), int(r["peak"])) for r in csv.DictReader(open(args.ours), delimiter="\t")]
    known_all = []
    with open(args.known, newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if row["kind"] == "peak":
                known_all.append((int(row["n"]), int(row["value"])))
    ours = [(n, p) for n, p in ours_all if n < 10_000_000]
    known = [(n, p) for n, p in known_all if n < 10_000_000]
    diffs = []
    for a, b in zip(ours, known):
        if a != b:
            diffs.append({"ours": a, "known": b})
    if len(ours) != len(known):
        diffs.append({"count_ours": len(ours), "count_known": len(known)})
    with open(args.out_tsv, "w") as f:
        f.write("n\tpeak\tknown_peak\tmatch\n")
        kd = dict(known)
        for n, p in ours:
            kp = kd.get(n)
            f.write(f"{n}\t{p}\t{kp if kp is not None else ''}\t{str(kp == p).lower()}\n")
    result = {
        "ours_file": args.ours,
        "ours_sha256": hashlib.sha256(open(args.ours, "rb").read()).hexdigest(),
        "known_file": args.known,
        "known_sha256": hashlib.sha256(open(args.known, "rb").read()).hexdigest(),
        "ours_records_below_1e7": len(ours),
        "known_peak_records_below_1e7": len(known),
        "differences": diffs,
        "exact_match": not diffs,
        "oeis_a006884_a006885": "not reachable from sandbox: oeis.org returned proxy HTTP 403; no external list used",
    }
    with open(args.out_json, "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))
    if diffs:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
