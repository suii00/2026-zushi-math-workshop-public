"""Direct board checks with shortest distances, not boundary tables."""
from functools import cache
from itertools import combinations
from check_odd_arm_sweep_small import bits


def board(a, b, fork, covered):
    p = list(range(12, 12+a))
    q = list(range(12+a, 12+a+b))
    n = 12+a+b+a-2+covered
    g = (1 << n)-1
    edges = {e for i in (0, 4, 8) for e in combinations(range(i, i+4), 2)}
    edges.update(zip(p, p[1:]))
    edges.update(zip(q, q[1:]))
    edges.update([(0, p[0]), (8, q[0]), (4, p[-1]), (4 if fork else 5, q[-1])])
    assert a in (3, 4) and b == 3
    leaves = list(range(12+a+b, n))
    attached = p[:-2]+([q[0]] if covered else [])
    edges.update(zip(attached, leaves))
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
    targets = [2, 6, 10, p[-2]]+leaves+([q[-2]] if covered else q[::2])
    assert len(targets) == alpha and independent(sum(1 << i for i in targets))
    assert p[-1] not in targets
    chosen = ((0, 1), (4, 5), (8, 9))
    rest = g ^ sum(1 << i for i in set().union(*chosen))
    assert opt(rest) == (alpha, n-6-alpha)
    matching = {(i, i+1) for i in (2, 6, 10)}
    matching.update(zip(attached, leaves))
    matching.update([tuple(p[-2:]), tuple(q[-2:])])
    assert matching <= edges and len(matching) == n-6-alpha
    used = set().union(*matching)
    assert len(used) == 2*len(matching)
    assert all(rest >> i & 1 for i in used)
    assert (q[-1] not in targets) == covered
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
        if s.bit_count() == alpha:
            return independent(s)
        return any(reaches(s-x+y) for x, y in jumps if s & (x+y) == x)

    assert any(reaches(g-i) for i in near)
    print(a, b, "BB" if covered else "BA", "fork" if fork else "path", n, alpha, nu, count, alpha, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    for flag in (False, True):
        for size in (3, 4):
            for cover in (False, True):
                board(size, 3, flag, cover)
