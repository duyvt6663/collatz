"""Optional replay of the 35 listed record holders in Oliveira e Silva's file."""

import gzip
from pathlib import Path
import sys


def main(path):
    data = gzip.decompress(Path(path).read_bytes())
    assert str(20 << 58).encode() in data
    rows = []
    for line in data.splitlines():
        parts = line.split()
        if not parts or not parts[0].isdigit():
            continue
        x, drop, peak, t = map(int, parts)
        assert 1 < x < 20 << 58
        if rows:
            assert rows[-1][0] < x and rows[-1][1] < drop
        y = x
        for i in range(drop):
            assert y >= x, (x, i)
            y = (3 * y + 1) // 2 if y % 2 else y // 2
        assert y < x
        rows.append((x, drop))
    assert len(rows) == 35 and rows[-1] == (2602714556700227743, 1005)
    print("Replayed all 35 listed descents. The final first descent is at step 1005.")
    print("Completeness of the search below 20 * 2^58 remains an external input.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main(sys.argv[1])
