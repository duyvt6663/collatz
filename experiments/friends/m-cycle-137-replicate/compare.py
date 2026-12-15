"""Compare the replication against the original m-cycle-112 tables."""
from subprocess import check_output

from proof import HERE, full, read_logs, verify, window

# The outstanding inputs in sections 4 and 5 of review-m-cycle-137.md.
OUTSTANDING = {
    (2, 971691), (2, 1039710), (2, 1600000), (2, 2540000), (2, 4015000),
    (2, 5888465), (3, 1129), (3, 1371), (3, 1834), (3, 2228), (3, 2982),
    (3, 3499), (3, 5582), (3, 8903), (3, 14197), (3, 22633), (3, 36078),
    (4, 320), (4, 527), (4, 852), (5, 120),
}


def original(name):
    path = "669cff3:experiments/friends/m-cycle-112/" + name
    text = check_output(["git", "show", path], cwd=HERE, text=True)
    for line in text.splitlines():
        if line and not line.startswith("#"):
            yield line.split()


def diagnostics(results):
    # The repeat run also charged duplicates. Apart from elapsed time
    # its ordinary output must agree with the distinct-start run.
    caps = {key for key, v in results.items() if v.steps >= 0}
    primary_rows = {line.rsplit("|", 1)[0]
                    for line in (HERE / "longer.log").read_text().splitlines()}
    repeated = set()
    for line in (HERE / "repeat.log").read_text().splitlines():
        key, _ = window(line)
        assert key in caps and key not in repeated
        assert line.rsplit("|", 1)[0] in primary_rows
        repeated.add(key)
    checks = {}
    for line in (HERE / "multiplicity.log").read_text().splitlines():
        tag, r, n, count = line.split()
        key = int(r), int(n)
        assert tag == "multiplicity" and key not in checks
        checks[key] = int(count)
    assert checks.keys() == repeated == caps
    return checks


def main():
    results = read_logs()
    maxima = {}
    for fields in original("rises.txt"):
        r, n, best, *word = map(int, fields)
        assert (r, n) not in maxima
        maxima[r, n] = best, tuple(word)
    caps = {}
    for tag, r, n, count, steps in original("cycle.txt"):
        key = int(r), int(n)
        assert tag == "cycle" and key not in caps
        caps[key] = int(count), int(steps)
    checks = diagnostics(results)
    assert checks.keys() == caps.keys()

    print("r N computed original seconds witness")
    rows = []
    for (r, n), v in sorted(results.items()):
        if v.steps >= 0:
            count, steps = caps[r, n]
            assert checks[r, n] == count >= v.hits and steps == v.steps
            if (r, n) in maxima:
                assert maxima[r, n][0] == v.maximum
            print(r, n, "cycle", n, "distinct", v.hits, "checks", count,
                  "post-peak", v.steps, "seconds", v.seconds)
        else:
            best, word = maxima[r, n]
            assert best == v.maximum and len(word) == 2*r - 1
            print(r, n, v.maximum, best, round(v.seconds, 4),
                  "same" if word == v.word else "tie")
            rows.append((r, n, best, -1, *word))
    assert OUTSTANDING <= full <= results.keys()
    print("Outstanding searches checked", len(OUTSTANDING))
    print("Checking original attaining words separately")
    verify(rows)


if __name__ == "__main__":
    main()
