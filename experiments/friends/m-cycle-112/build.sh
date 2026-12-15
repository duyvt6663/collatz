#!/bin/sh
set -eu
if [ "$#" -eq 0 ]; then set -- two three four witnesses direct; fi
for name in "$@"; do
    c++ -std=c++17 -O3 -I/opt/homebrew/include -L/opt/homebrew/lib "$name.cpp" -lgmpxx -lgmp -o "$name"
done
