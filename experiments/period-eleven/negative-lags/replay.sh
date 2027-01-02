#!/bin/sh
set -eu
cd "$(dirname "$0")"
for test in step/windows step/extra_ranks quant/verify quant/six integral
do
    python3 -I -B "$test.py"
done
