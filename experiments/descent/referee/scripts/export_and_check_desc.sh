#!/bin/bash
# Export the named theorems of one module with every dependency (official lean4export, tag v4.33.0, built with
# Lean 4.33.1), then replay the export in nanoda and in the Lean 4.33.1 kernel from an empty environment.
# Usage: export_and_check_desc.sh <tag> <module> <prims-variant: author|mine> <replay: yes|no> <names…>
SCR=${SCR:?set SCR}; W=${LEAN433:?set LEAN433}
X=$SCR/desc; R=$SCR/mazur
LP=""; for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP$W/upstream/.lake/packages/$p/.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$X/lib" HOME="$X/fakehome" PATH="$W/lean-tool/bin:/usr/bin:/bin" LEAN_ABORT_ON_PANIC=1
TAG=$1; MOD=$2; VAR=$3; REPLAY=$4; shift; shift; shift; shift
ROOTS="$*"
if [ "$VAR" = author ]; then
PRIM="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound"
else
PRIM="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound"
fi
OUT=$X/export/$TAG.ndjson
cd "$X/audit" || exit 1
s=$(date +%s)
sandbox-exec -f "$X/scripts/build433.sb" "$R/tools/lean4export-4.33/.lake/build/bin/lean4export" $MOD -- $ROOTS $PRIM > "$OUT" 2> "$OUT.err"
echo "[$TAG] EXPORT_EXIT=$? wall=$(( $(date +%s)-s ))s lines=$(wc -l < "$OUT" | tr -d ' ') bytes=$(stat -f %z "$OUT") sha256=$(shasum -a 256 "$OUT" | cut -c1-64)"
head -2 "$OUT.err"
[ "$REPLAY" = yes ] || exit 0
cd "$X/export"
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
