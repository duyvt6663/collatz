#!/bin/sh
# Packaging note (referee): the six repository modules are compiled from the repository root instead of
# from copies in this folder, and the referee's audit file runs after the author's.
set -eu
cd "$(dirname "$0")"
root="$(cd ../.. && pwd)"
out=$(mktemp -d "$PWD/.proof-build.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
echo 'Rebuilding all local modules from source'
for name in Collatz/Statements Collatz/Cycles Collatz/EscapeBlocks Collatz/Escape/Bands Collatz/Escape/Score Collatz/Escape/Tail
do
  echo "Checking $name"
  mkdir -p "$out/$(dirname "$name")"
  (cd "$root" && lean -o "$out/$name.olean" "$name.lean")
done
for name in ManySmall DBase DCount DEscape DLate DUpgrade DLeast DInverse DSmaller DHard DHardSafe DDelay DTwo DResult DRise
do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
lean -DwarningAsError=true AuditDescent.lean
echo "Checking referee/RefereeAuditDescent"
lean -DwarningAsError=true referee/RefereeAuditDescent.lean
echo 'Source checks passed'
if [ "${REPLAY:-0}" = 1 ]; then
  python3 -u Replay.py
fi
