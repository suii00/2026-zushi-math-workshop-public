"""Independent finite checks for RareShape.md. Standard Python 3.12."""
from itertools import combinations
from math import comb


def restricted_counts():
    """Hypergeometric counts for the second inequality of (13)."""
    fields = 0
    for n in range(3, 19):
        for c in range(1, (52*n)//100+1):
            for d in range(1, n):
                for l in range(max(0, c+d-n), min(c, d)+1):
                    for w in range(1, n+1):
                        all_sets = good = 0
                        for k in range(min(w, c)+1):
                            all_sets += comb(c, k)*comb(n-c, w-k)
                            good += comb(c-l, k)*comb(n-c-d+l, w-k)
                            assert good <= all_sets
                            assert (all_sets-good)*(n-c) <= d*w*all_sets
                            fields += 1
    return fields


def small_graphs(n):
    """Use all independent sets in the graph, before and after insertion."""
    edges = tuple((1 << i) | (1 << j) for i, j in combinations(range(n), 2))
    subsets = range(1 << n)
    cases = [0, 0, 0, 0]
    for emask in range(1 << len(edges)):
        occupied = [e for i, e in enumerate(edges) if emask >> i & 1]
        independent = [s for s in subsets if all(s & e != e for e in occupied)]
        w0 = max(map(int.bit_count, independent))
        max_sets = [s for s in independent if s.bit_count() == w0]
        y = 1 << n
        for B in range(1, y):
            surviving = [s for s in independent if s & B == 0]
            wB = max(map(int.bit_count, surviving))
            max_B = [s for s in surviving if s.bit_count() == wB]
            new_sets = independent + [s | y for s in surviving]
            w = max(map(int.bit_count, new_sets))
            best = [s for s in new_sets if s.bit_count() == w]
            assert w == max(w0, wB+1)
            assert all(s & y for s in best) == (wB == w0)
            # A single connection vertex, used when the path is extended.
            assert all(s & y for s in best) == any(s & B == 0 for s in max_sets)
            for C in subsets:
                if C.bit_count() < 2:
                    continue
                a0 = min((s & C).bit_count() for s in max_sets)
                aB = min((s & C).bit_count() for s in max_B)
                for kappa in (0, 1):
                    new_C = C | kappa*y
                    a = min((s & new_C).bit_count() for s in best)
                    eps = int(a > 0)
                    if wB == w0:
                        assert a == aB + kappa
                        assert wB+aB-eps <= wB+aB-int(aB > 0)
                        cases[0] += 1
                        if kappa == 0 and any(s & B == 0 and
                                               (s & C).bit_count() == a0
                                               for s in max_sets):
                            assert w == w0+1 and a == a0
                            cases[1] += 1
                    elif eps == int(a0 > 0):
                        assert any(s in best and (s & C).bit_count() == a0
                                   for s in max_sets)
                        cases[2] += 1
                    else:
                        assert eps == 0 and a0 > 0
                        assert wB == w0-1 and aB == kappa == 0
                        assert wB+aB-eps <= w0+a0-int(a0 > 0)
                        cases[3] += 1
    return tuple(cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("counts", restricted_counts())
    print("small graphs", small_graphs(5))
