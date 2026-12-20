#!/bin/sh
# Run from a checkout with the pinned Lean toolchain and Mathlib cache.
set -eu
cd "$(dirname "$0")/../.."
lake build Collatz Collatz.Escape
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean --version

check_module() {
    module="$1"
    source_file="$(printf '%s' "$module" | tr . /).lean"
    report=$(lean -DwarningAsError=true "$source_file") || {
        printf '%s\n' "$report" >&2
        exit 1
    }
    printf '%s\n' "$report"
    if [ "$module" = Collatz.Escape ]; then
        count=$(printf '%s\n' "$report" | grep -Ec \
            '(depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]|does not depend on any axioms)$')
        test "$count" -eq 114
    fi
    leanchecker "$module"
    printf 'PASS  %s\n' "$module"
}

check_module Collatz.EscapeBlocks
for name in Bands Score Fibers Tail Rows Variation Charges Certificate Capture \
    Winners Persistent Lifetime Atoms Turnover Shift Trajectory Offset Components \
    Witness Rivals Best Height Diagonal Trace Origin FreshScore Separation Calibration MassBridge \
    BinaryCut Period Full FullMass Least Example; do
    check_module "Collatz.Escape.$name"
done
check_module Collatz.Escape
