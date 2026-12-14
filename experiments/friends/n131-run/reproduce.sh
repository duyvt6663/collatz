#!/bin/sh
# Run from experiments/friends/n131-run in a fresh copy.
set -eu
mkdir -p scratch
export TMPDIR="$PWD/scratch"
compile_cpp() {
    c++ -O3 -std=c++17 -pthread "$1" -o "$2"
}
(
    cd orig
    compile_cpp replay.cpp replay
    python3 ../measure.py ./replay >second.txt 2>second.stderr
    sed 's/tuned=true/tuned=false/' replay.cpp >../scratch/first.cpp
    compile_cpp ../scratch/first.cpp ../scratch/first
    python3 ../measure.py ../scratch/first >run.txt 2>run.stderr
    python3 check.py >check.txt
    python3 small.py >small.txt 2>small.log
    mv replay ../scratch/replay
)
for n in 46 47; do
    compile_cpp cut$n.cpp scratch/cut$n
    python3 measure.py scratch/cut$n >cut$n.txt 2>cut$n.time
    if [ "$n" = 46 ]; then
        fee=4
        source=orig/replay.cpp
    else
        fee=7
        source=scratch/first.cpp
    fi
    sed "s/(tuned?7:4)/$fee/" "$source" >scratch/cross$n.cpp
    compile_cpp scratch/cross$n.cpp scratch/cross$n
    python3 measure.py scratch/cross$n >cross$n.txt 2>cross$n.stderr
done
python3 measure.py python3 controls.py >controls.txt 2>controls.time
python3 audit.py >audit.txt
cat orig/check.txt orig/small.txt controls.txt audit.txt
