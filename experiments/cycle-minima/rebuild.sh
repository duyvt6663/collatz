#!/bin/sh
# Packaging note (referee): the module list below is the union of the Two-, Three- and Many-Minima
# packages, in an order valid for all three. The three audit files and the referee's audit file run last.
set -eu
cd "$(dirname "$0")"
src="$PWD"
out=$(mktemp -d "$src/.proof-build.XXXXXXXX")
echo "Building all modules from source"
lean --version
export LEAN_PATH="$out:$LEAN_PATH"
compile() {
  echo "Checking $1"
  mkdir -p "$out/$(dirname "$1")"
  lean -o "$out/$1.olean" "$1.lean"
}
compile Collatz/Statements
for mod in RangeLCM LcmGrowth Statement LiteralPolynomial LiteralSupport RemainderCore LiteralRemainder LiteralCoefficientBound RemainderCells ContinuousRemainder LargeHeight LiteralLargeHeight
do
  compile "Erdos1135/NumberTheory/Rhin/$mod"
done
for mod in Small Weight Size Division Hanson RangeBridge RhinExplicit RhinClosed Leg SmallTwo ShortTwo LongTwo TwoBounds MinExists Between TwoMinima SinglePath Counterexample SmallThree ShortThree LongThree ThreeBounds ThreeDates ThreeMinima FutureValley FourValleys ManyChain ManyDates ManyGap ManyHeight ManyLong ManySmall ManyBounds ManyRotate ManyFinite ManyFar ManyNear ManyThirteen ManyPath ManyWindow ManyObstruction ManyPrefix ManyTail
do
  echo "Checking $mod"
  lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true AuditTwo.lean
lean -DwarningAsError=true AuditThree.lean
lean -DwarningAsError=true AuditMany.lean
echo "Checking referee/RefereeAudit"
lean -DwarningAsError=true referee/RefereeAudit.lean
if [ "${REPLAY:-0}" = 1 ]; then
  python3 -u Replay.py
fi
