#!/bin/bash
# Kernel replay with the toolchain's own checker (same kernel version as the build; detects tampered object files).
R=${WORK:?set WORK to the working folder}
export WORK="$R"
cd "$R/assembled" || exit 1
export HOME="$R/fakehome" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin:/usr/sbin:/sbin"
echo "START $(date -u +%FT%TZ)"
s=$(date +%s)
sandbox-exec -f "$R/scripts/build.sb" lake env leanchecker Erdos1135 FormalConjectures CollatzPredecessorDensity
echo "LEANCHECKER_MODULES_EXIT=$? wall=$(( $(date +%s)-s ))s"
s=$(date +%s)
sandbox-exec -f "$R/scripts/build.sb" lake env leanchecker --fresh CollatzPredecessorDensity
echo "LEANCHECKER_FRESH_EXIT=$? wall=$(( $(date +%s)-s ))s $(date -u +%FT%TZ)"
echo LEANCHECKER_DONE
