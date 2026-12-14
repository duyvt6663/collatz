"""Time one foreground child. macOS ru_maxrss is in bytes."""
import resource
import subprocess
import sys
import time

start = time.monotonic()
status = subprocess.call(sys.argv[1:])
r = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"exit {status} wall {time.monotonic()-start:.3f} user {r.ru_utime:.3f}"
      f" sys {r.ru_stime:.3f} maxrss {r.ru_maxrss}", file=sys.stderr)
sys.exit(status)
