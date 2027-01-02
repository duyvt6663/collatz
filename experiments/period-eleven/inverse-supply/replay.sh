#!/bin/sh
set -eu
cd "$(dirname "$0")"
for test in rows sieve cross rises squares audit trits height
do
    python3 -I -B "$test.py"
done
