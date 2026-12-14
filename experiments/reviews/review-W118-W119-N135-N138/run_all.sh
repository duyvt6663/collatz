#!/bin/sh
# Re-runs every script of this review and writes outputs.txt. Each script < 2 min, < 100 MB.
cd "$(dirname "$0")"
{
for f in author/w117_cap_check.py author/w117_replay.py author/w118_table.py author/w118_four_step.py author/w119_certificates.py author/w119_length.py \
         mine/table_and_mirror.py mine/four_step_bruteforce.py mine/constants_check.py mine/mirror_cycle.py mine/w119_unobserved_example.py; do
  echo "=== $f"; d=$(dirname $f); b=$(basename $f)
  ( cd $d && /usr/bin/time -p python3 $b ) 2>&1; echo "exit $?"
done
for s in 1 -1; do echo "=== mine/w119_length_int.py $s"; ( cd mine && /usr/bin/time -p python3 w119_length_int.py $s ) 2>&1; done
echo "=== mine/w119_paths.py"; ( cd mine && /usr/bin/time -p python3 w119_paths.py ) 2>&1
} > outputs.txt
