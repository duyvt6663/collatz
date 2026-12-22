"""Check the cycle adapters against pinned copies of Gemini’s two proof packages."""

import argparse
import os
from pathlib import Path
from subprocess import check_output, run
from shutil import copyfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = "430e090901170d12873173ef7a4af3999cfb7d3c"
PAIR_PIN = "31987db46d2031363809c8cbbc69477235f0e625"


def main(gemini: Path, pairs: Path | None, cached: bool) -> None:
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
    if pairs:
        def pair_read(*cmd: str) -> str:
            return check_output(cmd, cwd=pairs, text=True).strip()

        if pair_read("git", "rev-parse", "HEAD") != PAIR_PIN:
            raise SystemExit(f"Use the pair checkout at {PAIR_PIN}.")
        if pair_read("git", "status", "--porcelain", "--", "Collatz/RiseCaps.lean",
                     "Collatz/Cycles.lean", "Collatz/Statements.lean",
                     "lean-toolchain", "lake-manifest.json"):
            raise SystemExit("The pair sources or dependency configuration have changed.")
        for path in ("lean-toolchain", "lake-manifest.json", "Collatz/Cycles.lean",
                     "Collatz/Statements.lean"):
            if (gemini / path).read_bytes() != (pairs / path).read_bytes():
                raise SystemExit(f"Different pair dependency at {path}.")
        # Some worktrees already contain the cycle branch's Erdos1135 target.
        # The pair module itself imports only Collatz.Cycles.
        if (pairs / "lakefile.toml").read_bytes() not in (
                check_output(["git", "show", "HEAD:lakefile.toml"], cwd=pairs),
                (gemini / "lakefile.toml").read_bytes()):
            raise SystemExit("Unexpected pair build configuration.")
        if not cached:
            run(["lake", "build", "Collatz.RiseCaps"], cwd=pairs, check=True)
    run(["lake", "build", "Collatz.FourRise"], cwd=ROOT, check=True)
    run(["lake", "build", "Collatz.MCycles.Certificate"], cwd=gemini, check=True)

    # Lean resolves a module prefix at a single location. Construct a
    # temporary module tree without copying anything into the checkouts.
    lib = Path(".lake/build/lib/lean/Collatz")
    with TemporaryDirectory() as tmp:
        collatz = Path(tmp) / "Collatz"
        collatz.mkdir()
        for path in (gemini / lib).iterdir():
            if path.name.split(".")[0] not in {"FourRise", "RiseCaps"}:
                (collatz / path.name).symlink_to(path)
        for path in (ROOT / lib).glob("FourRise*"):
            (collatz / path.name).symlink_to(path)
        if pairs:
            pair_lib = pairs / lib
            if not (pair_lib / "RiseCaps.olean").is_file():
                raise SystemExit("Missing pair build. Run without --cached-pairs.")
            for path in pair_lib.glob("RiseCaps.*"):
                (collatz / path.name).symlink_to(path)
        env = os.environ.copy()
        env["LEAN_PATH"] = tmp + os.pathsep + read("lake", "env", "printenv", "LEAN_PATH")
        lean = Path(read("lake", "env", "lean", "--print-prefix")) / "bin/lean"
        for name in (["Gemini", "Pairs"] if pairs else ["Gemini"]):
            src = Path(tmp) / f"{name}.lean"
            copyfile(HERE / src.name, src)
            run([lean, "-j1", "-DwarningAsError=true", "-R", tmp,
                 "-o", src.with_suffix(".olean"), src], env=env, cwd=gemini, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cycle_checkout", type=Path)
    parser.add_argument("pair_checkout", nargs="?", type=Path)
    parser.add_argument("--cached-pairs", action="store_true",
                        help="Use an existing trusted build of the pinned pair module.")
    args = parser.parse_args()
    if args.cached_pairs and not args.pair_checkout:
        parser.error("--cached-pairs needs a pair checkout")
    main(args.cycle_checkout.resolve(),
         args.pair_checkout.resolve() if args.pair_checkout else None, args.cached_pairs)
