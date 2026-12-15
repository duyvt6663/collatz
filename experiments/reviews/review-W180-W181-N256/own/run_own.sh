#!/bin/sh
# Independent checks for review-W180-W181-N256 (no script appears in W180 or W181, so nothing to run verbatim).
cd "$(dirname "$0")"
python3 own_reduction.py | tee own_reduction.out    # W181 both directions, strictness, finite sign words, Section 2, Dubickas constant, mirror
python3 own_general.py   | tee own_general.out      # remark: radius 1/p <-> digits {0, p-q} for several p/q
python3 own_mn.py        | tee own_mn.out           # M_1..M_42 by meet in the middle, lifting and direct search; writes mn.json
python3 own_w180.py 12   | tee own_w180.out         # W180 inequality (1) exhaustive on short words; ranks on record words; late-window check
