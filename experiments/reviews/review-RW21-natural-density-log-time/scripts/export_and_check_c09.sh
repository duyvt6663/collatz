#!/bin/bash
# Export the named theorems of one module with every dependency (official lean4export, tag v4.30.0-rc2), then
# replay the export in nanoda and in the Lean 4.33.1 kernel. Usage: export_and_check_c09.sh <tag> <module> <names…>
SCR=${SCR:?set SCR}
W=$SCR/c09; R=$SCR/mazur; P=$R/assembled/.lake/packages
LP=""
for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP$P/$p/.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$W/lib:$W/collatzlib:$W/bridge/lib"
export HOME="$W/fakehome" PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin" LEAN_ABORT_ON_PANIC=1
TAG=$1; MOD=$2; shift; shift
ROOTS="$*"
PRIM="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound"
mkdir -p "$W/export"; OUT=$W/export/$TAG.ndjson
cd "$W/bridge" || exit 1
s=$(date +%s)
sandbox-exec -f "$R/scripts/build.sb" "$R/tools/lean4export-4.30/.lake/build/bin/lean4export" $MOD -- $ROOTS $PRIM > "$OUT" 2> "$OUT.err"
echo "[$TAG] EXPORT_EXIT=$? wall=$(( $(date +%s)-s ))s lines=$(wc -l < "$OUT" | tr -d ' ') bytes=$(stat -f %z "$OUT") sha256=$(shasum -a 256 "$OUT" | cut -c1-64)"
head -2 "$OUT.err"
cd "$W/export"
cat > nanoda.json <<'J'
{"use_stdin": true, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "print_success_message": true}
J
s=$(date +%s)
"$R/tools/nanoda_master/target/release/nanoda_bin" nanoda.json < "$OUT" > "$OUT.nanoda.out" 2>&1
echo "[$TAG] NANODA_EXIT=$? wall=$(( $(date +%s)-s ))s :: $(head -1 "$OUT.nanoda.out" | cut -c1-160)"
s=$(date +%s)
"$R/tools/replay433/.lake/build/bin/replay433" "$OUT" $ROOTS > "$OUT.replay433.out" 2>&1
echo "[$TAG] REPLAY433_EXIT=$? wall=$(( $(date +%s)-s ))s"
cut -c1-330 "$OUT.replay433.out"
