#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 transducers.py --max-n 1048576 --out-dir out | tee out/stdout.txt
