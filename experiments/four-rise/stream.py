"""Build the checked Lean evaluator and run the requested grid points."""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main(args: list[str]) -> None:
    run(["lake", "build", "Collatz.FourRise.StreamSound"], cwd=ROOT, check=True)
    generated = ROOT / ".lake/build/ir/Collatz/FourRise"
    deps = [generated / f"{name}.c" for name in ("Compute", "Lookup", "Search", "Stream")]
    with TemporaryDirectory() as tmp:
        app = Path(tmp) / "StreamRun.c"
        exe = Path(tmp) / "fourstream"
        run(["lake", "env", "lean", "-c", app, HERE / "StreamRun.lean"],
            cwd=ROOT, check=True)
        run(["lake", "env", "leanc", "-O3", *deps, app, "-o", exe],
            cwd=ROOT, check=True)
        run([exe, *args], cwd=ROOT, check=True)


if __name__ == "__main__":
    main(sys.argv[1:])
