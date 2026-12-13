#!/usr/bin/env bash
# Run tools/lean-check.sh in a Lush sandbox on the project's shared Daytona account (no Lean needed on this machine).
#   bash tools/lush-lean.sh [targets…]       e.g. bash tools/lush-lean.sh experiments/i11-toy-f2x/F2xToy.lean
# Sends this checkout's tracked files (commit or stage new .lean files first); results: crafter lush pull <id>.
# About 6 minutes and a few cents on cpu.small. LEAN_SHARE picks another share (crafter credits lists them);
# LEAN_YES=1 skips the confirmation (scripts and agents). When every slot of the share is busy it waits for one
# (LEAN_WAIT, 2h by default).
set -euo pipefail
hosts=(raw.githubusercontent.com release-assets.githubusercontent.com github.com api.github.com
       release.lean-lang.org releases.lean-lang.org cache.mathlib.org lakecache.blob.core.windows.net)
allow=(); for h in "${hosts[@]}"; do allow+=(--allow "$h"); done
exec crafter lush run --account "${LEAN_SHARE:-sandbox daytona}" --size cpu.small --deadline "${LEAN_DEADLINE:-30m}" --wait "${LEAN_WAIT:-2h}" \
  "${allow[@]}" --out out ${LEAN_YES:+--yes} -- env LEAN_CHECK_TRIM=1 bash tools/lean-check.sh "$@"
