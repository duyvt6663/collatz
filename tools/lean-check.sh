#!/usr/bin/env bash
# Lean check that fits a 10 GiB sandbox (Daytona's per-sandbox disk limit): elan, the pinned toolchain, shallow
# clones of the manifest's packages, the toolchain's compiler parts removed once Mathlib's cache tool is built (in a
# sandbox only), and the Mathlib cache unpacked in two passes so its downloads never sit beside the whole tree.
#
#   bash tools/lean-check.sh                       # lake build Collatz
#   bash tools/lean-check.sh experiments/x/Foo.lean Collatz.Statements
#       a .lean file is checked with lake env lean; any other argument is a lake build target
#
# Writes out/lean-check.log (each step with the disk in use) and out/lean-check.txt (one line per target: ok/fail).
# Locally it needs only elan; the setup steps are skipped once .lake/packages/mathlib is built.
set -euo pipefail
mkdir -p out
log() { echo "[$(date +%T)] $* | disk $(df -h . | awk 'NR==2{print $3"/"$2}')" | tee -a out/lean-check.log; }
log start
if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none >/dev/null 2>&1
fi
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)" >/dev/null 2>&1 || true
log toolchain
if [ ! -d .lake/packages/mathlib/.lake/build/lib ]; then
  python3 - <<'PY'
import json, os, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = os.path.join(".lake/packages", p["name"])
    if os.path.isdir(d):
        continue
    os.makedirs(d)
    git = lambda *a: subprocess.run(["git", "-C", d, *a], check=True, capture_output=True)
    git("init", "-q"); git("remote", "add", "origin", p["url"])
    git("fetch", "-q", "--depth", "1", "origin", p["rev"]); git("checkout", "-q", "FETCH_HEAD")
PY
  log packages
  lake exe cache --help >/dev/null 2>&1 || true
  if [ -n "${LUSH_SANDBOX_ID:-}${LEAN_CHECK_TRIM:-}" ]; then  # a throwaway sandbox: a lean_lib needs no linker
    TC=$(lean --print-prefix)
    rm -rf "$TC"/lib/lean/*.a "$TC"/lib/*.a "$TC"/include "$TC"/bin/clang* "$TC"/lib/clang 2>/dev/null || true
    log trimmed
  fi
  lake exe cache get >/dev/null 2>&1 || true
  rm -rf "$HOME/.cache/mathlib"
  lake exe cache get 2>&1 | tail -1
  rm -rf "$HOME/.cache/mathlib"
  log mathlib-cache
fi
[ $# -eq 0 ] && set -- Collatz
: > out/lean-check.txt
status=0
deps=""
for t in "$@"; do
  name="out/lean-$(echo "$t" | tr '/.' '__').log"
  if [[ "$t" == *.lean ]]; then
    # A file that imports this project's modules needs them built first: lake env lean only reads .olean files.
    if [ -z "$deps" ] && grep -q '^import Collatz' "$t"; then lake build Collatz > out/lean-deps.log 2>&1 || true; deps=1; fi
    cmd=(lake env lean "$t")
  else cmd=(lake build "$t"); fi
  if "${cmd[@]}" > "$name" 2>&1; then
    echo "ok   $t" | tee -a out/lean-check.txt
  else
    echo "fail $t" | tee -a out/lean-check.txt; status=1
    tail -20 "$name"
  fi
done
log done
exit $status
