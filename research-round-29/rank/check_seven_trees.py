"""SevenTrees.md. Check the profile partition and the projected cost test."""
from collections import Counter
from heapq import heappop, heappush
from itertools import permutations
from pathlib import Path
import sys

from check_distance_small import boards, numbers


def partition(directory):
    with (directory / "three.rows").open(encoding="utf-8") as rows:
        assert tuple(map(int, next(rows).split())) == (3, 17, 40, -1000)
        assert int(next(rows)) == 487
        for _ in range(487):
            next(rows)
        assert int(next(rows)) == 222
        groups = Counter()
        for i in range(222):
            t, *v = map(int, next(rows).split())
            assert len(v) == 40
            d, de, u, ue, dd = v[2], v[3], v[4], v[5], v[8]
            if v[0] != -1000:
                assert i == 0
                groups["one"] += 1
            elif max(d, u, dd) >= 0:
                groups["nonnegative"] += 1
            else:
                assert t == 1
                if min(d, ue) >= -2:
                    groups["I"] += 1
                else:
                    assert min(de, u) >= -1
                    groups["II"] += 1
                print("weak", i, t, d, de, u, ue, dd)
        print("trees", sorted(groups.items()))


def projected(n, edges, k):
    # Directly label states by the C flag and number of D,L moves.
    full = (1 << n)-1
    near = [set() for _ in range(n)]
    for a, b in edges:
        near[a].add(b)
        near[b].add(a)
    jumps = [(a, b, c) for b in range(n) for a, c in permutations(near[b], 2)]
    todo = [(0, full, False, 0)]
    done = set()
    while todo:
        h, s, fill, count = heappop(todo)
        if (s, fill, count) in done:
            continue
        done.add((s, fill, count))

        def has(i):
            return s >> i & 1

        def pay(t, dl=0):
            heappush(todo, (h+1, t, fill, min(k+2, count+dl)))

        if not any(has(a) and has(b) for a, b in edges):
            if ((fill and (not has(0) or count >= k))
                    or (count and (not has(0) or count >= k+2))):
                return h
        if has(0):
            pay(s-1, 1)
            for j in near[0]:
                pay((s-1) ^ (1 << j), 1-has(j))
        else:
            heappush(todo, (h, s+1, True, count))
        for a, b, c in jumps:
            if has(a) and has(b) and not has(c):
                pay(s-(1 << a)-(1 << b)+(1 << c))
    raise AssertionError("no qualifying terminal position")


def residual(n, g, links):
    extension = [(u, n+i) for i, u in enumerate(links)]
    size = n+len(links)
    return size-5*numbers(size, g+extension, 0)[2]


def seven(n, g):
    return ([residual(n, g, [0]*j) for j in range(5)]
            + [residual(n, g, [0, n, n+1]+[0]*k) for k in (0, 1)])


def examples():
    tests = [
        ("01", 0),
        ("01 03 13 14 23 24", 1),
        ("01 12 13 24 35 16 67 28", 2),
        ("01 02 12", 5),
        ("03 13 15 23 24", 6),
    ]
    for e, i in tests:
        g = [tuple(map(int, pair)) for pair in e.split()]
        values = seven(1+max(map(max, g)), g)
        assert values.index(min(values)) == i and values.count(min(values)) == 1
        print("unique", i, values)


def main():
    partition(Path(sys.argv[1]))
    examples()
    cases = Counter()
    for n in range(2, 6):
        for g in boards(n):
            base = numbers(n, g, 0)[1]
            for k in range(3):
                extra = [(0, n), (n, n+1), (n+1, n+2)]
                extra += [(0, n+3+i) for i in range(k)]
                full = numbers(n+k+3, g+extra, 0)[1]
                assert full == 1+projected(n, g, k)
                assert full-base in (1, 2)
                cases[k, full-base] += 1
    print("projection", cases.total(), sorted(cases.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
