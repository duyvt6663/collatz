#!/bin/sh
# From the repository root, run lake env sh experiments/restart-transfer/check.sh
set -eu
# Preserve any relative package paths from the caller's Lake environment.
root=$PWD
pkgpath=
saveIFS=$IFS
IFS=:
for entry in ${LEAN_PATH:-}; do
    case "$entry" in
        /*) pkgpath="$pkgpath:$entry" ;;
        ?*) pkgpath="$pkgpath:$root/$entry" ;;
    esac
done
IFS=$saveIFS
cd "$(dirname "$0")"
mkdir -p ../../.lake
out=$(mktemp -d "$PWD/../../.lake/restart.XXXXXXXX")
mkdir "$out/Relaunch"
export LEAN_PATH="$out$pkgpath"
lean --version
for mod in Basic DigitLift Restart TransferLink ChainLink BackJump Trits \
    SelectA Conceal Mask Hidden LargeJumps JumpHorizon RestartSize RestartBA \
    Overlap JumpCount Bits Visits Separate Few Returns Low Coincidence Aligned \
    LongGap GapBits Alternating Window Beyond Calibration AllDigits Terminal \
    TailChoice BeyondPrefix BeyondWindow BeyondSuffix \
    Growth Packet Extract Recover Forward Irregular WeightedWords TwoDirections \
    ForcedMatches Swap Normalize Seeds Reflect Center Budget Records Tree \
    Bands Half Shadow Rigidity RealLimit Singletons PairCells LocalRanks \
    Counts Anchor Phases \
    Blocks Grid ChainCap Past Cutoff Lifts Arrival Landings Neighbors Lead Tripling Endpoint Interval ShortReversal \
    RankFloor MinimumRecord VisitCost VisitSites VisitTransfer VisitCharge FirstCancellation \
    VerifiedFloor StrictLabel FirstLoss PhaseCode LossThreshold LateEntries PhaseChanges SignedEnergy IncomingWindow ReturnSlots PositiveSample MovingBoundary
do
    echo "Checking Relaunch/$mod"
    lean -DwarningAsError=true -o "$out/Relaunch/$mod.olean" "Relaunch/$mod.lean"
done
lean -DwarningAsError=true -o "$out/Audit.olean" Audit.lean
echo "Checked modules in $out"
for test in check_*.py; do
    echo "Running $test"
    python3 -I -B "$test"
done
