#!/bin/bash
# Compile one file against the pinned packages and the freshly built tree. Sandboxed. Usage: lean433_desc.sh <file> [<out.olean>]
SCR=${SCR:?set SCR}; W=${LEAN433:?set LEAN433}
X=$SCR/desc
LP=""; for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP$W/upstream/.lake/packages/$p/.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$X/lib" HOME="$X/fakehome" PATH="$W/lean-tool/bin:/usr/bin:/bin" LEAN_ABORT_ON_PANIC=1
cd "$X/audit" || exit 1
if [ -n "$2" ]; then exec sandbox-exec -f "$X/scripts/build433.sb" lean -DwarningAsError=true -o "$2" "$1"; else exec sandbox-exec -f "$X/scripts/build433.sb" lean -DwarningAsError=true "$1"; fi
