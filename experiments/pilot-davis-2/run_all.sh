#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p out/pilot-davis-2
python3 experiments/pilot-davis-2/check_descend.py
python3 experiments/pilot-davis-2/compare_interpretations.py \
  | tee out/pilot-davis-2/definition_variants.log
python3 experiments/pilot-davis-2/representative_edges.py \
  | tee out/pilot-davis-2/representative_edges.log
{
  echo '$ grep -n "^| 12 |" experiments/pilot-2adic-3/RESULT.md'
  grep -n '^| 12 |' experiments/pilot-2adic-3/RESULT.md
  echo '$ python3 -c "print(0.94482421875 * 4096)"'
  python3 -c "print(0.94482421875 * 4096)"
} > out/pilot-davis-2/cross_check_pilot_2adic_3.log 2>&1
