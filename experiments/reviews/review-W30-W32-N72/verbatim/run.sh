set -eu
python3 -m unittest test_decode test_full
clang++ -std=c++17 -O3 buckets.cpp -o buckets
./buckets > buckets.out
python3 audit_future.py buckets.out
python3 decode.py
python3 full.py
python3 heights.py .crafter/routes.out
