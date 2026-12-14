set -eu
python3 -m unittest test_switch
python3 switch_search.py
python3 -c 'from switch_search import survivors; print(list(survivors(86,42)))'
c++ -std=c++17 -O3 switch_min.cpp -o switch_min
./switch_min
python3 local_history.py
