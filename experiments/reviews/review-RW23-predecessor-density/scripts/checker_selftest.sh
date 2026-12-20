#!/bin/bash
# Honest, cheating and tampered samples through both checkers, to show each one can say no.
R=${WORK:?set WORK to the working folder}
export WORK="$R"
cd "$R/checkertest" || exit 1
export PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin"
X=$R/tools/lean4export-4.30/.lake/build/bin/lean4export
PRIM="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound"
LEAN_ABORT_ON_PANIC=1 LEAN_PATH=$R/checkertest $X CheckerTest -- honest $PRIM > honest.ndjson || echo "export honest failed"
LEAN_ABORT_ON_PANIC=1 LEAN_PATH=$R/checkertest $X CheckerTest -- cheat $PRIM > cheat.ndjson || echo "export cheat failed"
python3 -I - <<'PY'
import json
import os
d=os.environ['WORK']+'/checkertest/'
out=[];n=0
for line in open(d+'honest.ndjson').read().splitlines():
    o=json.loads(line)
    if str(o.get('natVal'))=='4': o['natVal']='5'; n+=1; line=json.dumps(o,separators=(',',':'))
    out.append(line)
open(d+'tampered.ndjson','w').write('\n'.join(out)+'\n'); print('tampered: literals changed 4 -> 5:',n)
PY
cat > nanoda.json <<'J'
{"use_stdin": true, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true}
J
for f in honest cheat tampered; do
  $R/tools/nanoda_master/target/release/nanoda_bin nanoda.json < $f.ndjson > $f.nanoda.out 2>&1; rc=$?
  echo "[$f] nanoda exit=$rc :: $(tail -1 $f.nanoda.out | cut -c1-160)"
  $R/tools/replay433/.lake/build/bin/replay433 $f.ndjson honest cheat > $f.replay.out 2>&1; rc=$?
  echo "[$f] Lean 4.33.1 kernel exit=$rc :: $(grep -E 'REPLAY_OK|ROOT|MISSING|error|expected to have type' $f.replay.out | tr '\n' ' ' | cut -c1-330)"
done
