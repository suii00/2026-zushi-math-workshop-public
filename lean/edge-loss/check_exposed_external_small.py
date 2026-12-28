"""Direct board checks with shortest distances, not boundary tables."""
from functools import cache
from itertools import combinations
from check_odd_arm_sweep_small import bits


def board(terminal, centre):
    p, q = [8, 9, 10], [11, 12, 13]
    x, y, h = 14, 15, 16
    marked = centre in {"x", "y", "fork"}
    n = 19+2*marked
    g = (1 << n)-1
    edges = {e for i in (0, 4) for e in combinations(range(i, i+4), 2)}
    edges.update(zip(p, p[1:]))
    edges.update(zip(q, q[1:]))
    edges.update([(0, 8), (4, 11), (10, x), (x, y), (13, h), (17, 18)])
    edges.add((13, x if centre == "fork" else y))
    hub = h if terminal == "A" else 13
    edges.update([(hub, 17), (hub, 18)])
    if marked:
        c = x if centre == "x" else y
        edges.update([(c, 19), (c, 20), (19, 20)])
        if centre == "fork":
            edges.update([(x, 19), (x, 20)])
    elif centre == "move":
        edges.add((y, h))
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
    targets = [2, 6, 8, 10, 11, 17, 13 if terminal == "A" else h]+([19] if marked else [])
    assert len(targets) == alpha and independent(sum(1 << i for i in targets))
    chosen = ((0, 1), (4, 5), (x, y))
    rest = g ^ sum(1 << i for i in set().union(*chosen))
    assert opt(rest) == (alpha, n-6-alpha)

    def arms(pair):
        def visit(tip, path):
            if len(path) == 3:
                if near[tip] & ((1 << x) | (1 << y)):
                    yield path
                return
            for nxt in bits(near[tip] & rest):
                if nxt not in path:
                    yield from visit(nxt, path+(nxt,))

        return {s for start in pair for s in visit(1 << start, ())}

    assert arms(chosen[0]) == {tuple(1 << i for i in p)}
    assert arms(chosen[1]) == {tuple(1 << i for i in q)}
    left = sum(1 << i for i in p)
    right = sum(1 << i for i in q)
    assert all(not (near[z] & (rest-left)) for z in bits(left))
    assert opt(left+right)[1] == 2
    matching = {(2, 3), (6, 7), (9, 10), (11, 12), (13, h), (17, 18)}
    if marked:
        matching.add((19, 20))
    assert matching <= edges and len(matching) == n-6-alpha
    used = set().union(*matching)
    assert len(used) == 2*len(matching)
    assert all(rest >> i & 1 for i in used)
    assert rest-sum(1 << i for i in used) == 1 << p[0]
    assert opt(rest-(1 << p[-1]))[0] < alpha
    assert opt(rest-(1 << (13 if terminal == "A" else h)))[0] < alpha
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
            print(terminal, centre, n, alpha, nu, count, goal, flush=True)
            return
    raise AssertionError()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    board("A", "neither")
    board("A", "x")
    board("A", "y")
    board("B", "y")
    board("B", "move")
    board("A", "fork")
    board("B", "fork")
