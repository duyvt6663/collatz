#!/bin/bash
# Compile one file with Lean 4.30.0-rc2 against the package's Mathlib, the built package and the bridge output folder.
# Sandboxed (no network, no home). Usage: lean430.sh <source.lean> [<output.olean>]
R=${WORK:?set WORK to the working folder}
export WORK="$R"
P=$R/assembled/.lake/packages
LP=""
for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP$P/$p/.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$R/assembled/.lake/build/lib/lean:$R/bridge/lib"
export HOME="$R/fakehome" PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin"
cd "$R/bridge/src" || exit 1
if [ -n "$2" ]; then mkdir -p "$(dirname "$2")"; exec sandbox-exec -f "$R/scripts/build.sb" lean -o "$2" "$1"; else exec sandbox-exec -f "$R/scripts/build.sb" lean "$1"; fi
