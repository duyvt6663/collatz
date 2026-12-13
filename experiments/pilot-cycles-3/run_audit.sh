#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p out
python3 audit_n13.py > out/audit_stdout.txt
python3 repro_transition_counts.py > out/transition_counts.txt
python3 -m unittest -v test_transition_count.py > out/transition_validation.txt 2>&1
printf '%s\n' 'audit_n13.py: OK' 'repro_transition_counts.py: OK' 'test_transition_count.py: OK'
