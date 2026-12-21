#!/bin/bash
# Compile one file against the pinned packages and the freshly built tree. Sandboxed.
SCR=${SCR:?set SCR}
W=$SCR/cyc; P=$SCR/mazur/assembled/.lake/packages
LP=""
for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP$P/$p/.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$W/lib"
export HOME="$W/fakehome" PATH="$SCR/mazur/lean-4.30.0-rc2/bin:/usr/bin:/bin"
cd "$W/audit" || exit 1
if [ -n "$2" ]; then mkdir -p "$(dirname "$2")"; exec sandbox-exec -f "$SCR/mazur/scripts/build.sb" lean -o "$2" "$1"; else exec sandbox-exec -f "$SCR/mazur/scripts/build.sb" lean "$1"; fi
