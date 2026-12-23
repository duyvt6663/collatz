"""Check the cycle adapters against pinned copies of Gemini’s proof packages."""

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
COMBINED_PIN = "8f69dcd0690bfcdd3911c30167eee3980d70a66d"


def main(gemini: Path, pairs: Path | None, cached: bool, combined: bool,
         cached_combined: bool) -> None:
    def read(*cmd: str) -> str:
        return check_output(cmd, cwd=gemini, text=True).strip()

    pin = COMBINED_PIN if combined else PIN
    inputs = ("Collatz", "lake-manifest.json", "lean-toolchain", "lakefile.toml")
    if read("git", "rev-parse", "HEAD") != pin:
        raise SystemExit(f"Use the MCycles checkout at {pin}.")
    if read("git", "status", "--porcelain", "--", *inputs, "Erdos1135"):
        raise SystemExit("The MCycles checkout has local source or dependency changes.")
    if cached_combined and not (
            gemini / ".lake/build/lib/lean/Collatz/MCyclesUnconditional.olean").is_file():
        raise SystemExit("Missing cycle build. Run without --cached-combined.")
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
    if not cached_combined:
        target = "Collatz.MCyclesUnconditional" if combined else "Collatz.MCycles.Certificate"
        run(["lake", "build", target], cwd=gemini, check=True)

    # Lean resolves a module prefix at a single location. Construct a
    # temporary module tree without copying anything into the checkouts.
    lib = Path(".lake/build/lib/lean/Collatz")
    with TemporaryDirectory() as tmp:
        collatz = Path(tmp) / "Collatz"
        collatz.mkdir()
        omit = {"FourRise"} if combined else {"FourRise", "RiseCaps"}
        for path in (gemini / lib).iterdir():
            if path.name.split(".")[0] not in omit:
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
        names = ["Gemini", "Combined"] if combined else ["Gemini"]
        if pairs:
            names.append("Pairs")
        for name in names:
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
    parser.add_argument("--combined", action="store_true",
                        help="Use the short list of 17 bounds at 8f69dcd.")
    parser.add_argument("--cached-combined", action="store_true",
                        help="Use a trusted existing build of those cycle sources.")
    args = parser.parse_args()
    if args.combined and args.pair_checkout:
        parser.error("--combined already includes the pair bounds")
    if args.cached_combined and not args.combined:
        parser.error("--cached-combined requires --combined")
    if args.cached_pairs and not args.pair_checkout:
        parser.error("--cached-pairs needs a pair checkout")
    main(args.cycle_checkout.resolve(),
         args.pair_checkout.resolve() if args.pair_checkout else None,
         args.cached_pairs, args.combined, args.cached_combined)
