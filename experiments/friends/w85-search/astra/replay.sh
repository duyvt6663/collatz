python3 horizon.py
python3 small_test.py
python3 audit.py
c++ -O3 -std=c++17 -pthread fast.cpp -o fast
./fast 5 >fast.log
cat fast.log
