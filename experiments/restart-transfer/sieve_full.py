"""Opt-in large sieve. Compile all three modes and independently replay listed starts."""
from pathlib import Path
from runpy import run_path


def full():
    core = run_path(str(Path(__file__).with_name('check_records.py')))
    for case, (bits, first, counts, listed, top, peak) in enumerate(core['RECORDS']):
        print('Running case', case, 'with', bits, 'input bits', flush=True)
        log = core['run'](bits, first, 40, 16, case)
        observed, hits, longest, heaviest = core['inspect'](log, bits, first, 40, case)
        assert (observed, len(hits), longest, heaviest) == (counts, listed, top, peak)
        if case == 0:
            cutoff = run_path(str(Path(__file__).with_name('check_cutoff.py')))
            assert {y: v[0] for y, v in hits.items() if v[0] >= 107} == {
                cutoff['WIN']: 107, cutoff['LAST']: 111}
            cutoff['transition']()
        print('\n'.join(log.splitlines()[:5]))
        print('Independent replays at or above', first+42, 'steps:', len(hits), flush=True)


if __name__ == '__main__':
    assert __debug__
    full()
