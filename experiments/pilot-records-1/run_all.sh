#!/bin/sh
set -eu
cd "$(dirname "$0")"
node records.js 1000000000 records-1e9.tsv run-1e9.log
python3 verify_records.py records-1e9.tsv | tee verification-1e9.txt
