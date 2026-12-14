set -eu
python3 -m unittest -v test_join test_pairs
python3 join.py
python3 pair_decode.py
python3 audit_pairs.py
