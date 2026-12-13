#!/bin/sh
# Reproduce every number in REPORT.md (Python 3.10+, no packages). Total about 12 minutes.
set -e
cd "$(dirname "$0")"
python3 scan_wT.py 44,70 44,65 46,70 44,75 42,65 50,80 30,50
python3 lowrun_cap.py
python3 witnesses.py 200000
python3 survival_density.py
python3 rational_controls.py
python3 kcycles.py 301 20000
