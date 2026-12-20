#!/bin/bash
R=${WORK:?set WORK to the working folder}
export WORK="$R"
echo "== lean4export @ v4.30.0-rc2 with Lean 4.30.0-rc2"
( cd $R/tools/lean4export-4.30 && PATH="$R/lean-4.30.0-rc2/bin:/usr/bin:/bin" lake build lean4export 2>&1 | tail -4; ls -la .lake/build/bin/lean4export )
echo "LEAN4EXPORT_EXIT=$?"
echo "== nanoda_lib v0.3.2 (cargo build --release)"
( cd $R/tools/nanoda_lib && cargo build --release 2>&1 | tail -6; ls -la target/release/ | grep -i nanoda )
echo "NANODA_EXIT=$?"
echo TOOLS_DONE
