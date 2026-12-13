#!/usr/bin/env bash
# Reproduce the pilot-sat-4 certificate generation, verification, and dead-end
# comparisons from the repository root.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
mkdir -p out/pilot-sat-4
python3 experiments/pilot-sat-4/stopping_certificates.py \
  --max-k 16 --compact --outdir out/pilot-sat-4 \
  > out/pilot-sat-4/generation_stdout.txt \
  2> out/pilot-sat-4/generation_stderr.txt
python3 experiments/pilot-sat-4/verify_certificates.py \
  --certificates out/pilot-sat-4/certificates.json \
  --outdir out/pilot-sat-4 \
  --reps-per-certificate 5 \
  --exhaustive-limit 1048576 \
  --seed 20261213 \
  > out/pilot-sat-4/verification_stdout.txt \
  2> out/pilot-sat-4/verification_stderr.txt
python3 experiments/pilot-sat-4/dead_ends.py \
  > out/pilot-sat-4/dead_ends_stdout.txt \
  2> out/pilot-sat-4/dead_ends_stderr.txt
cat out/pilot-sat-4/generation_stdout.txt
cat out/pilot-sat-4/verification_stdout.txt
cat out/pilot-sat-4/dead_ends_stdout.txt
