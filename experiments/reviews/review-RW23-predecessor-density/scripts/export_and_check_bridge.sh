#!/bin/bash
# Export the bridge theorems with every dependency, then replay in nanoda and in the Lean 4.33.1 kernel.
R=${WORK:?set WORK to the working folder}
export WORK="$R"
P=$R/assembled/.lake/packages
LP=""
for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP$P/$p/.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$R/assembled/.lake/build/lib/lean:$R/bridge/lib"
export HOME="$R/fakehome" PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin" LEAN_ABORT_ON_PANIC=1
MOD=${1:-CollatzBridge}; shift
ROOTS="$*"
PRIM="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound"
OUT=$R/export/$MOD.ndjson
cd "$R/bridge/src" || exit 1
s=$(date +%s)
sandbox-exec -f "$R/scripts/build.sb" "$R/tools/lean4export-4.30/.lake/build/bin/lean4export" $MOD -- $ROOTS $PRIM > "$OUT" 2> "$OUT.err"
echo "EXPORT_EXIT=$? wall=$(( $(date +%s)-s ))s lines=$(wc -l < "$OUT" | tr -d ' ') bytes=$(stat -f %z "$OUT")"
shasum -a 256 "$OUT"; head -3 "$OUT.err"
cd "$R/export"
s=$(date +%s)
"$R/tools/nanoda_master/target/release/nanoda_bin" nanoda.json < "$OUT" > "$OUT.nanoda.out" 2>&1
echo "NANODA_EXIT=$? wall=$(( $(date +%s)-s ))s :: $(head -1 "$OUT.nanoda.out" | cut -c1-200)"
s=$(date +%s)
"$R/tools/replay433/.lake/build/bin/replay433" "$OUT" $ROOTS > "$OUT.replay433.out" 2>&1
echo "REPLAY433_EXIT=$? wall=$(( $(date +%s)-s ))s"
cat "$OUT.replay433.out" | cut -c1-400
