"""Conditions for the transfer at distance two. Input from check_branch_relay.cpp."""
import sys
from check_branch_relay import graph, payments, worst


def run(stream):
    assert list(map(int, stream.readline().split())) == [1, 5, -1000, 16, 270]
    words = stream.readline().split()
    assert words[0] == '-'
    words[0] = ''
    entries = list(map(int, stream.readline().split()))
    slots = list(zip(entries[::2], entries[1::2], strict=True))
    rows = []
    for raw in stream:
        flag, *scores = map(int, raw.split())
        rows.append((flag, scores))
    assert len(rows) == 270 and words[1:3] == ["D", "U"]
    assert min(max(row[2]+5, row[4]+6)+5*t for t,row in rows) == 6
    groups = [[] for _ in range(5)]
    for first in ['D', 'other', 'path']:
        adj = graph(1, first)
        # Order of the independent subsets of R, then the occupation at y.
        ends = [(s, y) for s in range(1 << len(adj))
                if all(not (s >> i & s >> j & 1) for i, a in enumerate(adj) for j in a)
                for y in (0, 1) if not (s & 2 and y)]
        for (s, y), (b, prices) in zip(ends, payments(1, first, words, True), strict=True):
            assert y == b
            costs = [None if c is None else 5*c+6 for c in prices]
            pair = worst(rows, costs, slots, -1000)
            groups[0].append(pair)
            if first == 'D' and not y:
                groups[1].append(pair)
            if s & 2:
                groups[2].append(pair)
            if first == 'path' and not y:
                groups[3].append(pair)
                if s & 2:
                    groups[4].append(pair)
    for i, group in enumerate(groups):
        t0, t1 = map(min, zip(*group))
        value = max(-t0, -5-t1)
        print(i, len(group), t0, t1, value)
        assert value <= [9, 8, 7, 7, 5][i]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    run(sys.stdin)
