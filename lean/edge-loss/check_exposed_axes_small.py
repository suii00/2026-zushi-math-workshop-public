"""Direct board checks with shortest distances, not boundary tables."""
from functools import cache
from itertools import combinations
from check_odd_arm_sweep_small import bits


def board(lengths, external=False, triangles=0):
    spare = 13+sum(lengths)+int(external)
    n = spare+max(0, 2*triangles-1)
    g = (1 << n)-1
    edges = {e for i in (0, 4, 8) for e in combinations(range(i, i+4), 2)}
    matching = {(2, 3), (6, 7), (10, 11)}
    targets = [2, 6, 10]
    holes = []
    if triangles:
        edges -= {(0, 2), (0, 3)}
        edges.add((0, spare))
        holes.append(spare)
        targets.append(spare)
        for j in range(1, triangles):
            u = spare+2*j-1
            edges.update({(1, u), (1, u+1), (u, u+1)})
            targets.append(u)
            matching.add((u, u+1))
    p = 13
    labels = []
    for h, m in enumerate(lengths):
        arm = list(range(p, p+m))
        edges.update(zip(arm, arm[1:]))
        edges.add((4*h, p))
        edges.add((arm[-1], 12))
        if h == 2 and external:
            edges.add((p, spare-1))
            matching.add((p, spare-1))
            targets.append(spare-1)
            tail = arm[1:]
        else:
            tail = arm
        targets.extend(tail[::2])
        matching.update(zip(tail[::2], tail[1::2]))
        if len(tail) % 2:
            if h == 0:
                matching.add((arm[-1], 12))
            else:
                holes.append(arm[-1])
        labels.append("".join("A" if i in targets else "B" for i in arm))
        p += m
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
    assert len(targets) == alpha and independent(sum(1 << i for i in targets))
    chosen = ((0, 1), (4, 5), (8, 9))
    rest = g ^ sum(1 << i for i in set().union(*chosen))
    assert opt(rest) == (alpha, n-6-alpha)
    assert matching <= edges and len(matching) == n-6-alpha
    assert sum(1 << i for i in set().union(*matching)) == rest-sum(1 << i for i in holes)
    assert 2*len(matching) == len(set().union(*matching))
    assert length(chosen) == 1+sum(lengths)
    count = 0
    for triple in combinations(edges, 3):
        d = sum(1 << i for i in set().union(*triple))
        if d.bit_count() == 6 and opt(g-d) == (alpha, n-6-alpha):
            assert length(triple) >= 1+sum(lengths)
            count += 1

    jumps = sorted((i+j, k) for j in near for i in bits(near[j]) for k in bits(near[j]-i))

    @cache
    def reaches(s):
        if s.bit_count() == goal:
            return independent(s)
        return any(reaches(s-x+y) for x, y in jumps if s & (x+y) == x)

    top = alpha if n <= 24 else alpha-3
    for goal in range(top, (alpha-1)//2, -1):
        reaches.cache_clear()
        if any(reaches(g-i) for i in near):
            print(external, triangles, "/".join(labels), n, alpha, nu, count, goal, flush=True)
            return
    raise AssertionError()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    board((3, 3, 2))
    board((3, 3, 3))
    board((3, 3, 3), True)
    board((3, 3, 3), triangles=1)
    board((3, 3, 3), triangles=2)
    board((5, 5, 5))
