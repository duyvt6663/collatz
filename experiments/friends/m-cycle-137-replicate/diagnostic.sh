set -eu
for n in 120 78; do ./mult 5 "$n" 0; done
for n in 78 81 120 125; do ./mult 4 "$n" 0; done
