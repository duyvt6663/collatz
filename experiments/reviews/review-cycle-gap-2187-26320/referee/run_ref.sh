#!/bin/zsh
# Runs the referee's counter over all 50 cells of each row, in batches of 5 cells.
cd "$(dirname "$0")"
for row in B A; do
  : > ref_$row.txt
  for i in 0 5 10 15 20 25 30 35 40 45; do
    { /usr/bin/time -l ./ref_count $i $((i+5)) < table_$row.txt >> ref_$row.txt ; } 2>> time_ref_$row.txt
  done
done
echo done > ref_done.txt
