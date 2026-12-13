#!/bin/sh
# Reproduce all W09 direction-2 outputs.  Runtime is dominated by the
# 1,000,000-per-sign basin census (about 110 s on the sandbox CPU).
set -eu
cd "$(dirname "$0")/../.."
OUT=out/w09-mirror-descent
mkdir -p "$OUT"

python3 experiments/w09-mirror-descent/validate_filters.py
python3 experiments/w09-mirror-descent/forward_maps.py
python3 experiments/w09-mirror-descent/report_tables.py
python3 experiments/w09-mirror-descent/run_basin_census.py 1000000 20261213 \
    > "$OUT/basin_census_1m_stdout.txt" 2>&1
python3 experiments/w09-mirror-descent/analyze_census.py \
    > "$OUT/census_analysis_stdout.txt" 2>&1
python3 experiments/w09-mirror-descent/probe_class_basins.py 10000 12 20261213 \
    > "$OUT/class_basin_probe_stdout.txt" 2>&1
python3 experiments/w09-mirror-descent/exhaustive_binary_probe.py 12 20261213 \
    > "$OUT/exhaustive_binary_probe_stdout.txt" 2>&1
python3 experiments/w09-mirror-descent/analyze_probe.py \
    > "$OUT/probe_basin_composition_stdout.txt" 2>&1
python3 experiments/w09-mirror-descent/summarize_depth_z.py \
    > "$OUT/depth_z_summary_stdout.txt" 2>&1
python3 experiments/w09-mirror-descent/make_svg.py
