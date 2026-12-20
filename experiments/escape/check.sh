#!/bin/sh
set -eu
cd "$(dirname "$0")"
for f in check_grid.py check_mass.py suffix_records.py rotation_checks.py check_ties.py \
    check_rows.py check_affine.py second_suffix.py terminal_alignment.py \
    check_offsets.py check_critical.py charge.py horizon.py check_filtered.py \
    check_trace.py check_origins.py check_range.py check_diagonal_input.py \
    check_full.py check_directional.py check_farey.py; do
  echo "Running $f"
  python3 -IB "$f"
done
