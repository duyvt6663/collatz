#!/bin/bash
R=${WORK:?set WORK to the working folder}
export WORK="$R"
cd "$R/assembled" || exit 1
export HOME="$R/fakehome" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin:/usr/sbin:/sbin"
sandbox-exec -f "$R/scripts/build.sb" lake env lean Verification/ReleaseAudit.lean
echo "AUDIT_EXIT=$?"
