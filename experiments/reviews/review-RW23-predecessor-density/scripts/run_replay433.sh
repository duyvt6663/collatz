#!/bin/bash
R=${WORK:?set WORK to the working folder}
export WORK="$R"
cd "$R/export" || exit 1
echo "START $(date -u +%FT%TZ)"
s=$(date +%s)
/usr/bin/time -l "$R/tools/replay433/.lake/build/bin/replay433" roots.ndjson CollatzPredecessorDensity.predecessors_positive_lower_density CollatzPredecessorDensity.nonconvergence_positive_lower_density_of_counterexample CollatzPredecessorDensity.universal_reaches_one_of_arbitrarily_dense_convergence
echo "REPLAY433_EXIT=$? wall=$(( $(date +%s)-s ))s $(date -u +%FT%TZ)"
