#!/bin/sh
set -eu
cd "$(dirname "$0")"
for f in check_grid.py check_mass.py suffix_records.py rotation_checks.py check_ties.py \
    check_rows.py check_affine.py second_suffix.py terminal_alignment.py; do
  echo "Running $f"
  python3 -IB "$f"
done
