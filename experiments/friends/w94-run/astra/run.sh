python3 common.py
python3 shallow.py
c++ -O3 -std=c++17 -pthread interval.cpp -o interval
python3 test_interval.py
./interval > full.log && cat full.log
