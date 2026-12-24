"""Check the two directions of counting with exact exceptional terms."""
from collections import Counter
from itertools import combinations


def cores(n):
    edges = [(1 << u, 1 << v) for u, v in combinations(range(n), 2)]
    for bits in range(1 << len(edges)):
        pairs = [x | y for k, (x, y) in enumerate(edges) if bits >> k & 1]
        reach = 1
        for _ in range(n):
            for p in pairs:
                if reach & p:
                    reach |= p
        if reach == (1 << n)-1:
            yield pairs


def check(n, pairs, counts):
    full = (1 << n)-1
    ids = [s for s in range(full+1) if not any(s & p == p for p in pairs)]
    w = max(map(int.bit_count, ids))
    big = [s for s in ids if s.bit_count() == w]
    a = [min((s & t).bit_count() for t in big) for s in range(full+1)]
    ones = [1 << i for i in range(n)]
    for odd in (False, True):
        masks = [s for s in range(full+1) if s.bit_count() >= 2 and (a[s] > 0) == odd]
        for b in range(n+2):
            active = {s for s in masks if b+a[s] > s.bit_count()}
            exits = Counter()
            total = weighted = 0
            for s in active:
                c = s.bit_count()
                inc = sum(not (s & i) and a[s | i] == a[s] for i in ones)
                dec = sum(bool(s & i) and a[s ^ i] == a[s] for i in ones) if c > 2 else 0
                total += inc-dec
                weighted += (c+1)*inc-c*dec
                for i in ones:
                    t = s | i
                    if t not in active and a[t] == a[s]:
                        exits[t] += 1
            rev = {}
            for t in masks:
                if b+a[t] != t.bit_count():
                    continue
                d = sum((t ^ i) in active for i in ones if t & i)
                if d:
                    rev[t] = d
            assert exits == rev
            assert total == sum(rev.values())
            assert weighted == sum(t.bit_count()*d for t, d in rev.items())
            assert sum(d*d for d in rev.values()) == sum(rev[t] for t in exits.elements())
            counts["tests"] += 1
            counts["marked"] += total
            counts["unmarked"] += len(rev)
            counts["squares"] += sum(d*d for d in rev.values())
    counts["graphs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    for n in (4, 5):
        for pairs in cores(n):
            check(n, pairs, counts)
    print(dict(counts))
