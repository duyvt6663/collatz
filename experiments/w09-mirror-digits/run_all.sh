#!/usr/bin/env bash
# Reproduce the W09 direction-2 enumeration, analysis and independent checks.
# All orbit arithmetic is exact: Node BigInt in enumerate.js and Python int in
# verify.py.  Runtime is about 25 seconds for the full range on the sandbox.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p out

# Full range, both shortcut maps.  Outputs all tables in out/.
node enumerate.js 10000000 out \
  > out/enumerate_stdout.json 2> out/enumerate_stderr.txt

# Exact residue, step, parity-word, structural-support and chi-square tables.
python3 analyze.py \
  > out/analyze_stdout.json 2> out/analyze_stderr.txt

# Exact consistency checks over all generated aggregate tables.
python3 check_outputs.py > out/final_consistency_check.txt

# Independent Python-integer recomputation for n < 200000, compared with a
# fresh enumerator run for the same range.
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
node enumerate.js 200000 "$tmpdir" \
  > "$tmpdir/enumerate_stdout.json" 2> "$tmpdir/enumerate_stderr.txt"
python3 verify.py --limit 200000 --out "$tmpdir" \
  > out/verify_200k_stdout.txt 2> out/verify_200k_stderr.txt

# Independent check of every sampled trajectory from the full range.
python3 verify.py --samples-only out/small_orbit_samples.csv \
  > out/verify_samples_stdout.txt 2> out/verify_samples_stderr.txt

echo "done: see out/analysis_report.md and RESULT.md"
