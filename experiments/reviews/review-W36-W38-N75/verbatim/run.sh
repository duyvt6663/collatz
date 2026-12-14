set -eu
python3 -m unittest test_ancestry test_record test_bounds
python3 record.py
python3 ancestry.py
python3 check_reverse.py
python3 band_bound.py
clang++ -std=c++17 -O3 recordsum.cpp -o recordsum
./recordsum > totals.txt 2> details.txt
grep '^D ' details.txt > curve.txt
grep -v '^D ' details.txt > high.txt
python3 audit_curve.py totals.txt curve.txt
python3 compare.py totals.txt high.txt
