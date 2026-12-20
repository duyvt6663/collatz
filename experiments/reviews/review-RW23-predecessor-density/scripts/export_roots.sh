#!/bin/bash
# Export the three public theorems with all their dependencies (official lean4export at tag v4.30.0-rc2),
# plus the kernel's built-in constants, as the official comparator does.
R=${WORK:?set WORK to the working folder}
export WORK="$R"
cd "$R/assembled" || exit 1
export HOME="$R/fakehome" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export LEAN_ABORT_ON_PANIC=1
ROOTS="CollatzPredecessorDensity.predecessors_positive_lower_density CollatzPredecessorDensity.nonconvergence_positive_lower_density_of_counterexample CollatzPredecessorDensity.universal_reaches_one_of_arbitrarily_dense_convergence"
PRIM="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound"
mkdir -p "$R/export"
s=$(date +%s)
sandbox-exec -f "$R/scripts/build.sb" lake env "$R/tools/lean4export-4.30/.lake/build/bin/lean4export" CollatzPredecessorDensity -- $ROOTS $PRIM > "$R/export/roots.ndjson" 2> "$R/export/export.err"
echo "EXPORT_EXIT=$? wall=$(( $(date +%s)-s ))s"
ls -la "$R/export/roots.ndjson"; wc -l < "$R/export/roots.ndjson" | xargs echo "lines:"
head -c 200 "$R/export/roots.ndjson"; echo
shasum -a 256 "$R/export/roots.ndjson"
head -5 "$R/export/export.err"
