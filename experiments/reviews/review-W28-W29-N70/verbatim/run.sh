set -eu
mkdir -p .crafter
curl -fsSL https://pcbarina.fit.vut.cz/path-records.htm -o .crafter/records25.html
clang++ -std=c++17 -O3 stress.cpp -o stress
clang++ -std=c++17 -O3 split.cpp -o split
clang++ -std=c++17 -O3 routes.cpp -o last_exit
python3 -m unittest test_stress test_split test_exit
./stress 29 > .crafter/stress29.out
./split 29 > .crafter/split.out
./last_exit 29 > .crafter/exit.out 2> .crafter/routes.out
python3 stress.py .crafter/stress29.out .crafter/records25.html
python3 split_audit.py .crafter/stress29.out .crafter/split.out
python3 exit_audit.py .crafter/stress29.out .crafter/exit.out
python3 route_audit.py .crafter/routes.out .crafter/exit.out
