"""Replay a built DRise module in two more kernels.

Packaging note (referee): the tools folder comes from REPLAY_TOOLS (see referee/tools/README.md), and
LEAN_EXPORT is optional. The roots and the export command are unchanged.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

base = Path(os.environ['REPLAY_TOOLS'])
targets = [
    'Descent.first_two',
    'Descent.late_descent',
    'Descent.single_descent',
    'Descent.last_odd',
    'Descent.early_only',
    'Descent.top_iff',
    'Descent.top_delay',
    'Descent.drop_of_deficit',
    'Descent.drop_by_count',
    'Descent.hit_by_count',
    'Descent.small_by_late',
    'Descent.late_iff',
    'Descent.hit_by_window',
    'Descent.slope_escape',
    'Descent.fast_tail',
    'Descent.no_escape_iff',
    'Descent.upgrade_obstruction',
    'Descent.upgrade_iff',
    'Descent.landing_iff',
    'Descent.two_more',
    'Descent.two_obstruction',
    'Descent.two_iff',
    'Descent.exact_delay',
    'Descent.least_on_path',
    'Descent.Least.survives',
    'Descent.test_iff',
    'Descent.residual_iff',
    'Descent.odd_excess',
    'Descent.hard_family',
    'Descent.hard_safe',
    'Descent.delayed_upgrade',
]
prims = ('Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble '
         'Nat.land Nat.lor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat '
         'List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind '
         'propext Classical.choice Quot.sound').split()
config = {'use_stdin': True, 'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
          'unpermitted_axiom_hard_error': True, 'nat_extension': True,
          'string_extension': True, 'print_success_message': True, 'pp_to_stdout': True, 'print_axioms': True}
print("Roots",*targets,flush=True)
with tempfile.TemporaryDirectory(prefix='descent-check-') as temp:
    d = Path(temp)
    f = d / 'proof.ndjson'
    j = d / 'config.json'
    j.write_text(json.dumps(config))
    t=time.time()
    with f.open('wb') as out:
        subprocess.run([os.environ.get('LEAN_EXPORT', str(base / 'lean4export-4.33/.lake/build/bin/lean4export')),
                        'DRise', '--', *targets, *prims], stdout=out, check=True)
    with f.open('rb') as stream:
        digest=hashlib.file_digest(stream,'sha256').hexdigest()
    print('export',f.stat().st_size,'bytes',digest,'elapsed',round(time.time()-t,1),flush=True)
    with f.open('rb') as inp:
        p = subprocess.run([base / 'nanoda_master/target/release/nanoda_bin',j], stdin=inp)
    print("nanoda exit", p.returncode,flush=True)
    r = subprocess.run([base / 'replay433/.lake/build/bin/replay433',f,*targets])
    print("Lean 4.33.1 replay exit",r.returncode,flush=True)
    p.check_returncode()
    r.check_returncode()
