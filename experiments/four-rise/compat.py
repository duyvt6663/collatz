"""Check the optional adapter against a second, pinned MCycles checkout."""

import os
from pathlib import Path
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = "430e090901170d12873173ef7a4af3999cfb7d3c"


def main(gemini: Path) -> None:
    def read(*cmd: str) -> str:
        return check_output(cmd, cwd=gemini, text=True).strip()

    if read("git", "rev-parse", "HEAD") != PIN:
        raise SystemExit(f"Use the MCycles checkout at {PIN}.")
    if read("git", "status", "--porcelain", "--", "Collatz", "lake-manifest.json",
            "lean-toolchain", "lakefile.toml"):
        raise SystemExit("The MCycles checkout has local source or dependency changes.")
    for config in ("lean-toolchain", "lake-manifest.json"):
        if (ROOT / config).read_bytes() != (gemini / config).read_bytes():
            raise SystemExit(f"Dependency configuration differs in {config}.")
    run(["lake", "build", "Collatz.FourRise"], cwd=ROOT, check=True)
    run(["lake", "build", "Collatz.MCycles.Certificate"], cwd=gemini, check=True)

    # Lean resolves a module prefix at a single location. Overlay only this
    # package in a temporary directory, leaving both worktrees untouched.
    lib = Path(".lake/build/lib/lean/Collatz")
    with TemporaryDirectory() as tmp:
        collatz = Path(tmp) / "Collatz"
        collatz.mkdir()
        for path in (gemini / lib).iterdir():
            if path.name.split(".")[0] != "FourRise":
                (collatz / path.name).symlink_to(path)
        for path in (ROOT / lib).glob("FourRise*"):
            (collatz / path.name).symlink_to(path)
        env = os.environ.copy()
        env["LEAN_PATH"] = tmp + os.pathsep + read("lake", "env", "printenv", "LEAN_PATH")
        lean = Path(read("lake", "env", "lean", "--print-prefix")) / "bin/lean"
        run([lean, "-DwarningAsError=true", HERE / "Gemini.lean"],
            env=env, cwd=gemini, check=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 compat.py PATH_TO_GEMINI_CHECKOUT")
    main(Path(sys.argv[1]).resolve())
