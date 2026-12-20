#!/bin/bash
R=${WORK:?set WORK to the working folder}
export WORK="$R"
cd "$R/export" || exit 1
cat > nanoda.json <<'J'
{"use_stdin": true, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "print_success_message": true}
J
echo "START $(date -u +%FT%TZ) nanoda $(git -C $R/tools/nanoda_master rev-parse HEAD)"
s=$(date +%s)
/usr/bin/time -l "$R/tools/nanoda_master/target/release/nanoda_bin" nanoda.json < roots.ndjson
echo "NANODA_EXIT=$? wall=$(( $(date +%s)-s ))s $(date -u +%FT%TZ)"
