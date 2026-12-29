"""DyadicSupport.md の有限検査。Python 3.12。"""

from itertools import permutations, product

from check_transfers import all_pairs, direct, states
from dyadic import bits


def routes(moves):
    best = [[1 if u == v else None for v in range(3)] for u in range(3)]
    for u, v, q, _ in moves:
        best[u][v] = q
    for w, u, v in product(range(3), repeat=3):
        if best[u][w] and best[w][v]:
            q = max(best[u][w], best[w][v])
            best[u][v] = min(q, best[u][v] or q)
    return best


def check_scale():
    max_cases = scale_cases = strong_cases = 0
    for qs in product((0, 1, 2, 4), repeat=6):
        moves = [(u, v, q, q)
                 for (u, v), q in zip(permutations(range(3), 2), qs) if q]
        best = routes(moves)
        for mass in range(1, 9):
            usable = [(u, v, q, q) for u, v, q, _ in moves if q <= mass]
            undirected = None
            if all(all(row) for row in routes(usable)):
                sizes = {}
                for u, v, q, _ in usable:
                    sizes[u, v] = sizes[v, u] = min(q, sizes.get((u, v), q))
                undirected = routes([(u, v, q, q) for (u, v), q in sizes.items()])
            points = states(mass)
            rows = all_pairs(points, moves)
            for i, p in enumerate(points):
                if mass not in p:
                    continue
                for target in range(3):
                    actual = max(y[target] for j, y in enumerate(points)
                                 if rows[i] >> j & 1)
                    q = best[p.index(mass)][target]
                    assert (actual > 0) == (q is not None and mass >= q)
                    if q and mass >= q:
                        assert actual >= mass//q*q
                    if not mass & (mass-1):
                        assert actual == (mass if q and mass >= q else 0)
                    if undirected:
                        d = undirected[p.index(mass)][target]
                        assert actual == mass//d*d
                        strong_cases += 1
                    max_cases += 1
            for d in (2, 4):
                if mass % d:
                    continue
                reduced = [(u, v, max(1, q//d), max(1, q//d))
                           for u, v, q, _ in moves]
                pts = states(mass//d)
                small = all_pairs(pts, reduced)
                lifts = [points.index(tuple(x*d for x in p)) for p in pts]
                for i, a in enumerate(lifts):
                    for j, b in enumerate(lifts):
                        assert (small[i] >> j & 1) == (rows[a] >> b & 1)
                        scale_cases += 1
    print("scale", max_cases, scale_cases, strong_cases)


def force(moves, s, target, odd=False):
    m = sum(s)
    items = [(v, q) for v, x in enumerate(s) for q in bits(x)]
    r = len(items)
    first, last = len(s), len(s)+r
    extra = []
    extra.extend((first, v, 2, 2) for v in range(first+1, last))
    for j, (v, q) in enumerate(items):
        h = last+1+j
        extra.extend(((first+j, h, 1, 1), (first+j+1, h, 1, 1), (h, v, q, q)))
    end = last+1+r
    if odd:
        extra.extend(((first, last, 2, 2), (last, end, 1, 1),
                      (target, end, m, m), (end, first, 2*m, 2*m)))
    else:
        extra.extend((target, v, m, m) for v in (first, last))
    start = [0]*(end + int(odd))
    start[first], start[last] = (m+1, 0) if odd else (m-1, 1)
    goal = [0]*len(start)
    goal[end if odd else target] = m + int(odd)
    return direct(moves + extra, tuple(start), tuple(goal))


def check_force():
    cases = success = worst = odd_max = 0
    starts = [(2, 2, 0), (2, 2, 4), (6, 2, 0), (2, 0, 6)]
    for qs in product((1, 2, 4), repeat=3):
        moves = [(i, (i+1) % 3, d, d) for i, d in enumerate(qs)]
        for s in starts:
            for target in range(3):
                end = tuple(sum(s) if i == target else 0 for i in range(3))
                expected, _ = direct(moves, s, end)
                actual, size = force(moves, s, target)
                other, odd_size = force(moves, s, target, True)
                assert actual == expected == other
                worst = max(worst, size)
                odd_max = max(odd_max, odd_size)
                success += actual
                cases += 1
    print("force", cases, success, worst, odd_max)


if __name__ == "__main__":
    check_scale()
    check_force()
