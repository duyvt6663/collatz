set -eu
gmp=${GMP:-/opt/homebrew/opt/gmp}
for src in "$@"; do
  clang++ -O3 -std=c++17 -Wall -Wextra -I"$gmp/include" "$src.cpp" -L"$gmp/lib" -lgmpxx -lgmp -o "$src"
done
