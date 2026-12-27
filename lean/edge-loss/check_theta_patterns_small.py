"""Check concrete play, all table fields and the eight schedules in ThetaPatterns.md."""

from collections import Counter
import sys

from check_rank_three_small import WORDS, exact, graphs
from check_two_theta_small import load, noncactus


# At a vacant centre take U from the first child. Discharge the
# occupied centre either by L or by a jump D -> C between children.
SCHEDULES = (
    (("UL",), ((0, (0,)),)),
    (("UC", "D"), ((0, (1, 0)),)),
    (("UCU", "DL"), ((0, (1, 0)), (0, (1,)))),
    (("UCUC", "D", "D"), ((0, (1, 0)), (0, (2, 0)))),
    (("UCD", "DC", "U"), ((0, (1, 0)), (2, (0, 1)))),
    (("UC", "DL", "U"), ((0, (1, 0)), (2, (1,)))),
    (("UCL", "D", "U"), ((0, (1, 0)), (2, (0,)))),
    (("UCC", "D", "U", "D"), ((0, (1, 0)), (2, (3, 0)))),
)


def verify_schedules():
    for words, schedule in SCHEDULES:
        projections = [""] * len(words)
        for i, through in schedule:
            projections[i] += "U"
            if len(through) == 1:
                projections[through[0]] += "L"
            else:
                a, b = through
                assert a != b
                projections[a] += "D"
                projections[b] += "C"
        assert tuple(projections) == words


def margin(fields):
    sums = []
    for words, _ in SCHEDULES:
        row = [fields[2*WORDS.index(w)] for w in words]
        if min(row) > -1000:
            sums.append(sum(row))
    return max(sums)


def check(lines):
    verify_schedules()
    cactus, theta = load(lines), load(lines)
    assert not any(line.strip() for line in lines)
    counts, zeros = Counter(), Counter()
    for n, edges in graphs(8):
        rank = len(edges)-n+1
        if rank > 2:
            continue
        hard = noncactus(n, edges)
        assert not hard or rank == 2
        for t, fields in exact(n, edges):
            (theta if hard else cactus)(t, fields)
            m = margin(fields)
            assert m >= 0
            counts[rank, hard] += 1
            if m == 0:
                zeros[n, rank, hard] += 1
    print("roots", sorted(counts.items()), "all", counts.total())
    print("fields", 40*counts.total(), "exact zeros", sorted(zeros.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(iter(sys.stdin))
