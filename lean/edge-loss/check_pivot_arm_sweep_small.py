"""Direct board checks with shortest distances, not boundary tables."""
from functools import cache
from itertools import combinations
from check_odd_arm_sweep_small import bits


def board(k, attachments, fork, expected):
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
    chosen = ((0, 1), (4, 5), (8, 9))
    rest = g ^ sum(1 << i for i in set().union(*chosen))
    assert opt(rest) == (alpha, n-6-alpha)
    weights = {1 << i: 1 << (k-j-1) for j, i in enumerate(p)}

    @cache
    def best(s):
        if not s:
            return (0, 0), (0, 0, 0, 0)
        u = s & -s
        indep, match = best(s-u)
        a, b = best((s-u) & ~near[u])[0]
        v = weights.get(u, 0)
        indep = max(indep, (1+a, b+v))
        for y in bits(near[u] & s):
            i, j, h, r = best(s-u-y)[1]
            w = weights.get(y, 0)
            link = int(bool(v and w))
            match = max(match, (1+i, j+link, h+bool(v)+bool(w),
                                r+(v+w if not link else 0)))
        return indep, match

    (size, inside), (match, pairs, covered, external_mask) = best(rest)
    assert size == alpha and match == n-6-alpha
    assert pairs == (k-2)//2 and covered == k and external_mask == 3 << (k-2)
    label = "".join("A" if weights[1 << j] & inside else "B" for j in p)
    assert label == expected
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
    print(label, "fork" if fork else "path", n, alpha, nu, count, alpha, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    for flag in (False, True):
        board(6, [0, 1], flag, "ABABAB")
        board(6, [0, 1, 2], flag, "ABBABA")
        board(6, [0, 1, 4], flag, "ABABBA")
        board(8, [0, 1, 4], flag, "ABABBABA")
