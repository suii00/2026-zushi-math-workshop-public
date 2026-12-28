"""Direct board checks with shortest distances, not boundary tables."""
from functools import cache
from itertools import combinations
from check_odd_arm_sweep_small import bits


def board(k, attachments, fork, pos):
    p = list(range(12, 12+k))
    n = 12+k+len(attachments)
    g = (1 << n)-1
    edges = {e for i in (0, 4, 8) for e in combinations(range(i, i+4), 2)}
    edges.update(zip(p, p[1:]))
    edges.update([(0, p[0]), (4, p[-1]), (4 if fork else 5, 8)])
    external = {i: 12+k+j for j, i in enumerate(attachments)}
    for i, leaf in external.items():
        edges.add((p[i], leaf))
    near = {1 << i: 0 for i in range(n)}
    for i, j in edges:
        near[1 << i] |= 1 << j
        near[1 << j] |= 1 << i
    dist = [[0 if i == j else 1 if near[1 << i] >> j & 1 else n
             for i in range(n)] for j in range(n)]
    for w in range(n):
        for i in range(n):
            for j in range(n):
                dist[i][j] = min(dist[i][j], dist[i][w]+dist[w][j])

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
    targets = [2, 6, 10]+[p[i] for i in pos]
    targets.extend(leaf for i, leaf in external.items() if i not in pos)
    assert len(targets) == alpha and independent(sum(1 << i for i in targets))
    z = attachments[-1]
    assert z == 0 or z-1 not in pos
    assert k-z & 1 and tuple(i for i in pos if i > z) == tuple(range(z+2, k, 2))
    chosen = ((0, 1), (4, 5), (8, 9))
    rest = g ^ sum(1 << i for i in set().union(*chosen))
    assert opt(rest) == (alpha, n-6-alpha)
    assert n-6-alpha == 3+(k+len(attachments))//2
    fixed = {(i, i+1) for i in range(2, 12, 4)}
    i = 0
    while i < k:
        if i in external:
            fixed.add((p[i], external[i]))
            i += 1
        else:
            fixed.add((p[i], p[i+1]))
            i += 2
    assert fixed <= edges and len(set().union(*fixed)) == 2*len(fixed) == n-6
    assert length(chosen) == k
    count = 0
    for triple in combinations(edges, 3):
        d = sum(1 << i for i in set().union(*triple))
        if d.bit_count() == 6 and opt(g-d) == (alpha, n-6-alpha):
            assert length(triple) >= k
            count += 1

    jumps = sorted((i+j, k) for j in near for i in bits(near[j]) for k in bits(near[j]-i))

    @cache
    def reaches(s):
        if s.bit_count() == alpha:
            return independent(s)
        return any(reaches(s-x+y) for x, y in jumps if s & (x+y) == x)

    assert any(reaches(g-i) for i in near)
    label = "".join("A" if h in pos else "B" for h in range(k))
    print(label, "fork" if fork else "path", n, alpha, nu, count, alpha, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    for flag in (False, True):
        board(5, [2], flag, [0, 2, 4])
        board(5, [2], flag, [0, 4])
        board(6, [2, 3], flag, [0, 3, 5])
