set -eu
for n in 79 122 203 269 325 358 432 498 522 697 845 931; do
  ./windows 3 "$n" 9
done
