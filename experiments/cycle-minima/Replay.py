"""Replay the built modules in two more kernels.

Packaging note (referee): the tools folder comes from CYCLE_TOOLS (see referee/tools/README.md), the export
starts from ManyTail and FourValleys, and the roots are those of the Two-, Three- and Many-Minima packages
plus four on the lcm bound and the bound on logarithms.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

base = Path(os.environ['CYCLE_TOOLS'])
targets = [
    'Hanson.all_n',
    'Hanson.rangeLCM_le_three_pow',
    'OneRise.linear_form',
    'OneRise.log_gap',
    'TwoRise.no_two',
    'TwoRise.up_to_two',
    'TwoRise.two_legs',
    'TwoRise.permanent',
    'TwoRise.bounded_returns',
    'ThreeRise.no_three',
    'ThreeRise.up_to_three',
    'ThreeRise.three_legs',
    'ThreeRise.permanent',
    'ThreeRise.bounded_returns',
    'ThreeRise.any_four',
    'ThreeRise.four_on_every_tail',
    'ManyRise.cycle_bounds',
    'ManyRise.exact_test',
    'ManyRise.through_iff',
    'ManyRise.up_to_thirteen',
    'ManyRise.miss_iff',
    'ManyRise.bounded_returns',
    'ManyRise.all_tests_iff',
    'ManyRise.conjecture_iff',
    'ManyRise.repeat_minima',
    'ManyRise.fourteen_distinct',
    'ManyRise.every_tail',
    'ManyRise.descent_iff',
    'ManyRise.obstruction',
    'ManyRise.false_positives',
    'ManyRise.prefix_obstruction',
    'ManyRise.boundary_example',
]
prims = ('Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble '
         'Nat.land Nat.lor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat '
         'List eagerReduce Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind '
         'propext Classical.choice Quot.sound').split()
config = {'use_stdin': True, 'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
          'unpermitted_axiom_hard_error': True, 'nat_extension': True,
          'string_extension': True, 'print_success_message': True, 'pp_to_stdout': True, 'print_axioms': True}
print("Roots",*targets,flush=True)
with tempfile.TemporaryDirectory(prefix='many-minima-kernel-') as temp:
    d = Path(temp)
    f = d / 'proof.ndjson'
    j = d / 'config.json'
    j.write_text(json.dumps(config))
    t=time.time()
    with f.open('wb') as out:
        subprocess.run([base / 'lean4export-4.30/.lake/build/bin/lean4export',
                        'ManyTail', 'FourValleys', '--', *targets, *prims], stdout=out, check=True)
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
