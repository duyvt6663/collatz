#!/usr/bin/env bash
# The check every pull request to main must pass (.github/workflows/lean.yml); run it locally the same way:
#   bash tools/ci-check.sh
# 1. No escape hatch in the library: sorry, admit, a declared axiom, or a switch that skips the kernel.
# 2. Every module under Collatz/ builds, not only the ones Collatz.lean imports.
# 3. Every theorem in the library depends only on Lean's three standard axioms (propext, Classical.choice, Quot.sound).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

echo "== 1. escape hatches"
# Comments and strings are not code, but a false alarm there is cheap to fix and a miss is not.
if grep -rnwE --include='*.lean' 'sorry|admit|axiom|native_decide|implemented_by|debug\.skipKernelTC' Collatz Collatz.lean; then
  echo "refused: the lines above use sorry, admit, axiom, native_decide, implemented_by or debug.skipKernelTC" >&2
  exit 1
fi
echo "none"

echo "== 2. build every module"
mapfile -t modules < <(find Collatz -name '*.lean' | sort | sed -e 's/\.lean$//' -e 's#/#.#g')
echo "${#modules[@]} modules"
if [ -n "${CI_BUILD_BUDGET_MINUTES:-}" ] && command -v timeout > /dev/null; then
  # In the workflow the build has a time budget (.github/workflows/lean.yml). When the budget runs out, what is
  # built so far stays in .lake/build and exit status 75 tells the workflow to go on in its next stage.
  code=0
  timeout --signal=TERM --kill-after=60 "${CI_BUILD_BUDGET_MINUTES}m" lake build Collatz "${modules[@]}" || code=$?
  if [ "$code" -eq 124 ] || [ "$code" -eq 137 ]; then
    echo "the build did not finish within ${CI_BUILD_BUDGET_MINUTES} minutes"
    exit 75
  fi
  [ "$code" -eq 0 ] || exit "$code"
else
  lake build Collatz "${modules[@]}"
fi

echo "== 3. axioms behind every theorem"
mkdir -p .lake/ci
{
  for m in "${modules[@]}"; do echo "import $m"; done
  cat <<'LEAN'
open Lean Elab Command

-- Fails when a theorem of this library depends on an axiom other than Lean's three standard ones.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array String := #[]
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some modName := env.header.moduleNames[idx.toNat]? | continue
    unless (`Collatz).isPrefixOf modName do continue
    unless info matches .thmInfo _ do continue
    if name.isInternal then continue
    checked := checked + 1
    let axioms ← liftCoreM (Lean.collectAxioms name)
    let extra := axioms.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      bad := bad.push s!"{name} ({modName}): {extra.toList}"
  logInfo m!"{checked} theorems checked"
  unless bad.isEmpty do
    throwError m!"theorems that depend on other axioms:\n{"\n".intercalate bad.toList}"
LEAN
} > .lake/ci/AxiomCheck.lean
lake env lean .lake/ci/AxiomCheck.lean
echo "ok"
