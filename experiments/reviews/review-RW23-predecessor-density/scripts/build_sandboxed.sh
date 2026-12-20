#!/bin/bash
# Cold build of the package's 389 Lean files from source, inside a sandbox with no network and no access to the home folder.
R=${WORK:?set WORK to the working folder}
export WORK="$R"
cd "$R/assembled" || exit 1
export HOME="$R/fakehome" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin:/usr/sbin:/sbin"
echo "START $(date -u +%FT%TZ)"; lean --version; lake --version
find .lake/build -name "*.olean" 2>/dev/null | wc -l | xargs echo "project oleans before build:"
s=$(date +%s)
sandbox-exec -f "$R/scripts/build.sb" lake build CollatzPredecessorDensity
rc=$?
echo "LAKE_BUILD_EXIT=$rc wall=$(( $(date +%s)-s ))s $(date -u +%FT%TZ)"
find .lake/build -name "*.olean" 2>/dev/null | wc -l | xargs echo "project oleans after build:"
echo BUILD_SCRIPT_DONE
