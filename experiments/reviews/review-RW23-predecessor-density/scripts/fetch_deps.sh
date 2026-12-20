#!/bin/bash
# Fetch the nine pinned external packages (shallow, exact revisions from the package's lake-manifest.json),
# then Mathlib's prebuilt cache for that revision. Official upstream sources only.
set -u
R=${WORK:?set WORK to the working folder}
export WORK="$R"
export PATH="$R/lean-4.30.0-rc2/bin:$PATH"
cd "$R/assembled" || exit 1
python3 -I - <<'PY'
import json, os, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = os.path.join(".lake/packages", p["name"])
    if os.path.isdir(os.path.join(d, ".git")):
        print("have", p["name"]); continue
    os.makedirs(d)
    git = lambda *a: subprocess.run(["git", "-C", d, *a], check=True, capture_output=True)
    git("init", "-q"); git("remote", "add", "origin", p["url"])
    git("fetch", "-q", "--depth", "1", "origin", p["rev"]); git("checkout", "-q", "FETCH_HEAD")
    head = subprocess.run(["git","-C",d,"rev-parse","HEAD"],capture_output=True,text=True).stdout.strip()
    print("fetched", p["name"], head, "OK" if head == p["rev"] else "REV MISMATCH")
PY
echo "PACKAGES_DONE $(date +%T)"
lake exe cache get 2>&1 | tail -25
echo "CACHE_EXIT=$? $(date +%T)"
ls .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean 2>&1
find .lake/packages/mathlib/.lake/build/lib/lean -name "*.olean" | wc -l
du -sh .lake
echo FETCH_DEPS_DONE
