"""Direct board checks with shortest distances, not boundary tables."""
from functools import cache
from itertools import combinations
from check_odd_arm_sweep_small import bits


def board(shape, remove_y_edges):
    p = [12, 13, 14]
    q = [15, 16, 17] if shape == "fork" else [15, 16]
    n = 18 if shape == "fork" else 19
    g = (1 << n)-1
    edges = {e for i in (0, 4, 8) for e in combinations(range(i, i+4), 2)}
    edges.update(zip(p, p[1:]))
    edges.update(zip(q, q[1:]))
    edges.update([(0, p[0]), (8, q[0]), (4, p[-1]), (4 if shape == "fork" else 5, q[-1])])
    if shape != "fork":
        edges.update([(15, 17), (15, 18), (17, 18)])
    if remove_y_edges:
        edges -= {(5, 6), (5, 7)}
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
    targets = [2, 6, 10]+p[::2]+([16, 17] if shape != "fork" else q[::2])
    assert len(targets) == alpha and independent(sum(1 << i for i in targets))
    chosen = ((0, 1), (4, 5), (8, 9))
    rest = g ^ sum(1 << i for i in set().union(*chosen))
    assert opt(rest) == (alpha, n-6-alpha)
    matching = {(i, i+1) for i in (2, 6, 10)}
    if shape != "fork":
        matching.add((17, 18))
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
            print(shape, remove_y_edges, n, alpha, nu, count, goal, flush=True)
            return
    raise AssertionError()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    board("fork", False)
    board("path", False)
    board("path", True)
