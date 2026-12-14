"""Run from the audit directory on macOS. Child maximum RSS is in bytes."""
from pathlib import Path
import os
import resource
import subprocess
import sys
import time

job, = sys.argv[1:]
assert job in ('astra', 'independent', 'instrumented')
os.environ.update(TMPDIR=str(Path('scratch').resolve()), PYTHONDONTWRITEBYTECODE='1')
commands = {'astra': Path('astra/run.sh').read_text().splitlines(),
            'independent': ['./scratch/independent'],
            'instrumented': ['./scratch/instrumented']}
for i, command in enumerate(commands[job]):
    with Path(f'{job}-{i}.txt').open('w') as out:
        print(command, flush=True)
        start = time.monotonic()
        run = subprocess.run(command, cwd='astra' if job=='astra' else '.',
                             shell=True, stdout=out, stderr=subprocess.STDOUT)
        elapsed = time.monotonic()-start
        print(f'exit {run.returncode} wall {elapsed:.6f}s '
              f'child RSS high water {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}', flush=True)
        run.check_returncode()
