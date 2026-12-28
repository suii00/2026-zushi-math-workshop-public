"""Direct board checks with shortest distances, not boundary tables."""
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import sys
from check_odd_arm_sweep_small import bits


def projections(executable):
    # Construct ordered paths on the six-point model. Only the state
    # of centres 0,1 is local. Each arm decides its own feasibility.
    edges = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 5)}
    adjacent = edges | {(j, i) for i, j in edges}
    paths = [(i, j, k) for i, j, k in permutations(range(6), 3)
             if (i, j) in adjacent and (j, k) in adjacent]
    words = ["", "S", "U", "SR", "UR", "SD", "UD", "URU", "SS", "URUR",
             "SRU", "SU", "US", "SUR", "URD", "URR", "URS"]
    pending = [(1, "", "", 2)]
    seen, best = set(), {}
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        mask, a, b, visits = current
        if a and b and visits == 3:
            for i in (0, 1):
                for j in (0, 1):
                    remaining = mask.bit_count()-i-j
                    if remaining < 0:
                        continue
                    key = (words.index(a)+17*i, words.index(b)+17*j)
                    best[key] = max(best.get(key, -10), -2*remaining)
        for i, j, k in paths:
            if not a and not b and (i, j, k) not in {(2, 0, 1), (3, 0, 1)}:
                continue
            if any(v < 2 and not (mask >> v & 1) for v in (i, j)):
                continue
            if k < 2 and mask >> k & 1:
                continue
            # A jump from one centre over an arm into the other centre
            # has the same effect as exchanging the source and middle.
            if j >= 2 and i < 2 and k < 2:
                continue
            next_words = [a, b]
            if j < 2:
                if i >= 2:
                    next_words[i-2] += "S"
                if k >= 2:
                    next_words[k-2] += "R"
            else:
                next_words[j-2] += "D" if i < 2 else "U"
            if all(w in words for w in next_words):
                new = mask ^ sum(1 << v for v in (i, j, k) if v < 2)
                pending.append((new, *next_words, visits | (3-new)))
    raw = subprocess.check_output([str(Path(executable).resolve()), "--diamond"], text=True)
    checked = [tuple(map(int, row.split())) for row in raw.splitlines()]
    assert sorted((i, j, x) for (i, j), x in best.items()) == checked
    print("projections after first jump", len(seen)-1, len(checked), flush=True)


def board(shape):
    p = [10, 11, 12]
    q = [13, 14]
    n = 17
    g = (1 << n)-1
    edges = {e for i in (0, 4) for e in combinations(range(i, i+4), 2)}
    edges.update(zip(p, p[1:]))
    edges.update(zip(q, q[1:]))
    edges.update([(0, 10), (4, 13), (8, 12), (9, 14), (8, 9)])
    edges.update([(13, 15), (13, 16), (15, 16)])
    if shape == "diamond":
        edges.update([(9, 12), (8, 14)])
    a, b = len(p), len(q)
    near = {1 << i: 0 for i in range(n)}
    for i, j in edges:
        near[1 << i] |= 1 << j
        near[1 << j] |= 1 << i
    dist = [[0 if i == j else 1 if near[1 << i] >> j & 1 else n
             for i in range(n)] for j in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                dist[i][j] = min(dist[i][j], dist[i][k]+dist[k][j])

    def length(triple):
        costs = [[min(dist[w][u], dist[w][v]) for w in range(n)] for u, v in triple]
        pair = min(sum(min(col[u], col[v]) for col in costs) for u, v in triple)
        branch = min(map(sum, zip(*costs)))
        return min(pair, branch)-2

    @cache
    def opt(s):
        if not s:
            return 0, 0
        p = s & -s
        a, b = opt(s-p)
        return (max(a, 1+opt((s-p) & ~near[p])[0]),
                max([b]+[1+opt(s-p-q)[1] for q in bits(s & near[p])]))

    def independent(s):
        return not any(near[i] & s for i in bits(s))

    alpha, nu = opt(g)
    assert n-alpha-nu == 3
    targets = [2, 6, 10, 12, 14, 15]
    assert len(targets) == alpha and independent(sum(1 << i for i in targets))
    chosen = ((0, 1), (4, 5), (8, 9))
    rest = g ^ sum(1 << i for i in set().union(*chosen))
    assert opt(rest) == (alpha, n-6-alpha)
    matching = {(2, 3), (6, 7), (15, 16)}
    matching.update([tuple(p[-2:]), tuple(q[-2:])])
    assert matching <= edges and len(matching) == n-6-alpha
    used = set().union(*matching)
    assert len(used) == 2*len(matching)
    assert all(rest >> i & 1 for i in used)
    assert opt(rest-(1 << p[-1]))[0] < alpha
    assert opt(rest-(1 << q[-1]))[0] < alpha
    assert length(chosen) == a+b
    count = 0
    for triple in combinations(edges, 3):
        d = sum(1 << i for i in set().union(*triple))
        if d.bit_count() == 6 and opt(g-d) == (alpha, n-6-alpha):
            assert length(triple) >= a+b
            count += 1

    jumps = sorted((i+j, k) for j in near for i in bits(near[j]) for k in bits(near[j]-i))

    @cache
    def reaches(s):
        if s.bit_count() == goal:
            return independent(s)
        return any(reaches(s-x+y) for x, y in jumps if s & (x+y) == x)

    for goal in range(alpha, (alpha-1)//2, -1):
        reaches.cache_clear()
        if any(reaches(g-i) for i in near):
            print(shape, n, alpha, nu, count, goal, flush=True)
            return
    raise AssertionError()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    projections(sys.argv[1])
    board("path")
    board("diamond")
