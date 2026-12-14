"""Repeat the audit, checking all stdout against the recorded runs."""
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
scripts = ['astra/join', 'astra/crosscheck', 'astra/verify', 'astra/triples',
           'astra/graph', 'seeds', 'graph', 'brute', 'extras', 'low', 'compare']
for script in scripts:
    path = here / (script + '.py')
    name = 'graph-independent' if script == 'graph' else path.stem
    with subprocess.Popen([sys.executable, '-B', path.name], cwd=path.parent,
                          stdout=subprocess.PIPE) as child:
        output = child.stdout.read()
        _, code, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(code)
        assert child.returncode == 0, script
    saved = (here / 'logs' / (name + '.txt')).read_bytes().split(b'\nreal ')[0]
    assert output == saved+b'\n', script
    print(script, 'OK, ru_maxrss', usage.ru_maxrss, flush=True)
