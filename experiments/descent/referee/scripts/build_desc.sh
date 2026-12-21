#!/bin/bash
# Fresh compile of every Lean file of the Descent package, each `lean` process in the no-network sandbox, into an
# empty output folder. Lean 4.33.1 (official release, verified) and the Mathlib packages already on this machine.
SCR=${SCR:?set SCR}; W=${LEAN433:?set LEAN433 to the folder holding lean-tool and upstream}
X=$SCR/desc
LP=""; for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP$W/upstream/.lake/packages/$p/.lake/build/lib/lean:"; done
export LEAN_PATH="$LP$X/lib" HOME="$X/fakehome" PATH="$W/lean-tool/bin:/usr/bin:/bin" LEAN_ABORT_ON_PANIC=1
cd "$X/src" || exit 1
[ -z "$(ls -A "$X/lib")" ] || { echo "output folder not empty"; exit 1; }
lean --version
ok=0; bad=0; t0=$(date +%s)
build() {
  s=$(date +%s); mkdir -p "$X/lib/$(dirname "$1")"; out="$X/logs/$(echo "$1" | tr / .).out"
  sandbox-exec -f "$X/scripts/build433.sb" lean $2 -o "$X/lib/$1.olean" "$1.lean" > "$out" 2>&1; rc=$?
  if [ $rc = 0 ]; then ok=$((ok+1)); st=OK; else bad=$((bad+1)); st=FAIL; fi
  echo "$st $1 $(( $(date +%s)-s ))s warnings=$(grep -c 'warning:' "$out") errors=$(grep -c 'error:' "$out") sorry=$(grep -c -i sorry "$out")"
}
for m in Collatz/Statements Collatz/Cycles Collatz/EscapeBlocks Collatz/Escape/Bands Collatz/Escape/Score Collatz/Escape/Tail; do build "$m" ""; done
for m in ManySmall DBase DCount DEscape DLate DUpgrade DLeast DInverse DSmaller DHard DHardSafe DDelay DTwo DResult DRise; do build "$m" "-DwarningAsError=true"; done
s=$(date +%s); sandbox-exec -f "$X/scripts/build433.sb" lean -DwarningAsError=true AuditDescent.lean > "$X/logs/AuditDescent.out" 2>&1
echo "AUDIT_EXIT=$? $(( $(date +%s)-s ))s lines=$(wc -l < "$X/logs/AuditDescent.out" | tr -d ' ')"
echo "BUILD_DONE ok=$ok failed=$bad total=$((ok+bad)) wall=$(( $(date +%s)-t0 ))s"
