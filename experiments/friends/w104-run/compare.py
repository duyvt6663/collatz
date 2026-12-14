"""Observe W104 in fresh runs without editing its source or globals."""
from collections import Counter
from pathlib import Path
import runpy
import sys

from independent import census, rows, step

astra = Path(__file__).resolve().parent / 'astra'
sys.path.insert(0, str(astra))
import seeds

limit = 2**76


def observed_census():
    seen = {5: [], 6: []}

    def observe(frame, event, arg):
        if event == 'call' and frame.f_code.co_name == 'visit':
            local = frame.f_locals
            q = len(local['word'])
            if q in seen:
                seen[q].extend(range(local['r'], limit + 1, local['step']))

    sys.setprofile(observe)
    try:
        totals, records = seeds.census(limit)
    finally:
        sys.setprofile(None)
    return totals, records, {q: sorted(xs) for q, xs in seen.items()}


def mirror_length(seed):
    # Read the parity word using a separate state counter. The state
    # saturates at 9 until the first even, then counts off E O E E.
    q = state = 0
    while seed != 1:
        odd = seed % 2
        if state <= 9 and odd:
            state = min(9, state + 1)
        elif state >= 9 and odd == (state == 10):
            state += 1
            if state == 13:
                q += 1
                state = 0
        else:
            break
        seed = step(seed, -1)
    return q


def main():
    totals, records, observed = observed_census()
    prefix = runpy.run_path(str(astra / 'prefix.py'), run_name='__main__')
    ours = census(limit, 1, 5)
    assert ours.counts == totals and max(totals) == 6
    assert ours.minima == {q: record[0] for q, record in records.items()}
    assert ours.seeds == observed
    assert ours.seeds[6] == sorted(prefix['winners'])
    for seed, word, endpoint in rows(ours.seeds[6], 1):
        assert (word, endpoint) == seeds.direct(seed)
    print('matched census, minima, five-block list, both six-block lists and endpoints')
    # Negating an input negates its trajectory when the sign is flipped.
    # Thus reflected candidates cover every possible six-block mirror seed.
    mirror = census(limit, -1, 6)
    lengths = Counter()
    winners = []
    for seed in prefix['seeds']:
        x = (-seed) % limit or limit
        q = mirror_length(x)
        lengths[q] += 1
        if q >= 6:
            winners.append(x)
    assert max(lengths) == max(mirror.counts) == 6
    assert sorted(winners) == mirror.seeds[6]
    print('matched mirror six-block list', sorted(lengths.items()))


if __name__ == '__main__':
    main()
