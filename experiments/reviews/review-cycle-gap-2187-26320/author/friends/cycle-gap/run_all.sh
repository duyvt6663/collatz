#!/bin/zsh
# Referee wrapper: runs the author's documented commands unchanged, logging time and memory.
cd "$(dirname "$0")"
run() { local name=$1; shift; { /usr/bin/time -l "$@" ; } > out_$name.txt 2>&1; echo "$name exit $?" >> out_status.txt; }
rm -f out_status.txt
run controls python3 -B controls.py &
run baseline python3 -B baseline.py &
wait
for i in 0 5 10 15 20 25 30 35 40 45; do
  run A_$i python3 -B certificate.py A $i $((i+5)) &
  run B_$i python3 -B certificate.py B $i $((i+5)) &
  wait
done
echo done >> out_status.txt
