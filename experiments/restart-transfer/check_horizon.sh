#!/bin/sh
# From the repository root, run lake env sh experiments/restart-transfer/check_horizon.sh
set -eu
root=$PWD
pkgpath=
saveIFS=$IFS
IFS=:
for entry in ${LEAN_PATH:-}; do
    case "$entry" in
        /*) pkgpath="$pkgpath:$entry" ;;
        ?*) pkgpath="$pkgpath:$root/$entry" ;;
    esac
done
IFS=$saveIFS

dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rc_file=$(mktemp)
log=$(mktemp)
trap 'rm -f "$rc_file" "$log"' EXIT

{ sh "$dir/check.sh"; echo $? >"$rc_file"; } 2>&1 | tee "$log"
rc=$(cat "$rc_file")
if [ "$rc" -ne 0 ]; then
    exit "$rc"
fi

out=$(sed -n 's/^Checked modules in //p' "$log" | tail -n 1)
if [ -z "$out" ] || [ ! -d "$out/Relaunch" ]; then
    echo "Failed to locate check.sh build output directory" >&2
    exit 1
fi

cd "$dir"
export LEAN_PATH="$out$pkgpath"
echo "Checking Relaunch/HorizonCeiling"
lean -DwarningAsError=true -o "$out/Relaunch/HorizonCeiling.olean" "Relaunch/HorizonCeiling.lean"
echo "Checking HorizonAudit"
lean -DwarningAsError=true -o "$out/HorizonAudit.olean" "HorizonAudit.lean"
echo "Running leanchecker --fresh Audit"
leanchecker --fresh Audit
echo "Running leanchecker --fresh HorizonAudit"
leanchecker --fresh HorizonAudit
echo "Horizon verification passed cleanly in $out"
