"""Measure each binary separately. Run from the audit directory on macOS."""
from datetime import datetime, timezone
from pathlib import Path
import resource
import subprocess
import sys
import time

commands = {'independent':['./independent','9'], 'astra':['./astra/fast','5']}
name, = sys.argv[1:]
cmd = commands[name]
with Path(name+'-progress.txt').open('w') as log:
    print(' '.join(cmd), datetime.now(timezone.utc).isoformat(), file=log, flush=True)
    start = time.monotonic_ns()
    run = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=log)
    elapsed = time.monotonic_ns()-start
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    message = f'{run.stdout.decode().rstrip()}\nexit {run.returncode} wall_ns {elapsed} peak_rss_bytes {rss}'
    print(message, file=log)
    print(message, flush=True)
    run.check_returncode()
    assert run.stdout.endswith(b' unresolved 0\n')
    if name=='astra':
        assert run.stdout==Path('astra/reference.txt').read_bytes()
