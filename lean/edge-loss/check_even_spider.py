"""A finite proof for the last two sites, plus direct play on small stars."""
from collections import Counter, deque
from itertools import combinations_with_replacement

from check_odd_spider import Replay, brute


def check_short(k):
    # Position i is bit i-1. Insertion C and removal U have zero B-cost.
    # At a given mask allow all B up to k+2, not just the least one.
    n = 2*k
    full = (1 << n)-1
    todo = deque([(full, 0)])
    seen = set()
    records = set()
    while todo:
        mask, b = todo.popleft()
        if b > k+2 or (mask, b) in seen:
            continue
        seen.add((mask, b))
        if not (mask & (mask >> 1)):
            j = k-mask.bit_count()
            pi = b-k+2*j
            if pi <= 2:
                records.add((pi, j, mask & 1))
        if mask & 1:
            todo.append((mask-1, b+2))
            if mask & 2:
                todo.append((mask-3, b))
            else:
                todo.append((mask+1, b+2))
        else:
            todo.append((mask+1, b))
        for i in range(n-2):
            if (mask >> i) & 7 in (3, 6):
                todo.append((mask ^ (7 << i), b+1))
    assert records == {(1, 0, 1), (1, 1, 0), (1, 1, 1)}
    print("base", n, len(seen), sorted(records))


def even(ks):
    s, k = len(ks), sum(ks)
    return k-s//3-s%3, k-s//3


def realize(ks, free):
    # The i-th arm in Replay has sites 1 through 2*k_i.
    m = len(ks) % 3
    special = free and m
    b = Replay(ks, None)
    b.size = [2*k for k in ks]
    for i, n in enumerate(b.size):
        b.pegs.remove((i, n+1))
    start = 0
    extra = []
    if special:
        b.pegs.add(b.x)
        if m == 1:
            b.pegs.remove((0, 2))
            b.jump(b.x, (0, 1), (0, 2))
            b.finish(0, 3)
        else:
            path = ([(0, i) for i in range(b.size[0], 0, -1)] + [b.x]
                    + [(1, i) for i in range(1, b.size[1]+1)])
            b.pegs.remove(path[2])
            b.jump(*path[:3])
            for j in range(1, len(path)-2, 2):
                b.jump(path[j+2], path[j+1], path[j])
        start = m
    else:
        extra = list(range(m))
        start = m
    for a in range(start, len(ks), 3):
        donor = a+1
        for j in extra:
            b.send(j)
            b.transfer(donor, j)
            donor = j
        b.send(a)
        b.transfer(donor, a)
        for j in extra:
            b.finish(j, 4)
        extra = []
        b.send(a+2)
        b.jump(b.x, (a, 1), (a, 2))
        b.finish(a, 3)
        b.finish(a+1, 3)
        b.finish(a+2, 4)
    return b.check(even(ks)[free])


def test():
    for k in (3, 4, 5):
        check_short(k)
    results = Counter()
    for s in range(3, 5):
        for ks in combinations_with_replacement(range(3, 8), s):
            if sum(ks) > 13:
                continue
            x, f, h = brute([2*k for k in ks], lengths=True)
            assert (x, f) == even(ks), (ks, x, f)
            results["cases"] += 1
            results["states"] += h
    print("direct", results["cases"], results["states"])
    for s in range(3, 11):
        for ks in combinations_with_replacement(range(3, 9), s):
            for free in (False, True):
                results["moves"] += realize(ks, free)
                results["replays"] += 1
    print("replays", results["replays"], "moves", results["moves"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    test()
