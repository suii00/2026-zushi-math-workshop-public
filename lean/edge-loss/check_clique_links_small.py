"""Independent checks with 0-1 shortest paths for CliqueLinks and CliqueRigidity."""

from itertools import combinations
from check_clique_cover_small import solve


def groups(n, low=2):
    # Remaining vertices outside the cliques form H.
    if n < low:
        return
    for i in range(low, n+1):
        yield [i]
        for tail in groups(n-i, i):
            yield [i, *tail]


def extensions(base, optional):
    for m in range(len(optional)+1):
        for more in combinations(optional, m):
            yield base | set(more)


def connected(s, edges):
    component = {min(s)}
    while True:
        old = len(component)
        for i, j in edges:
            if i in s and j in s and (i in component or j in component):
                component.update((i, j))
        if old == len(component):
            return component == s


def check(n, root, edges, reps, links):
    independent = reps | links
    b = set(range(n)) - independent
    neighbours = [set() for _ in range(n)]
    for i, j in edges:
        neighbours[i].add(j)
        neighbours[j].add(i)
    fixed, free = solve(n, edges, root, sum(1 << i for i in independent))
    assert 5*(fixed-len(b)) <= n-2*(root in b)-(root in links)
    if 5*(fixed-len(b)) == n:
        assert len(neighbours[root]) == 1
        p, = neighbours[root]
        v, = neighbours[p] - reps
        assert v in links
        q, = neighbours[v] - {p}
        assert q in b
    if 5*(free-len(b)) == n:
        assert n == len(edges) == 5
        p, = neighbours[root]
        assert len(neighbours[p]) == 3
        assert all(len(neighbours[j]) == 2 for j in set(range(n)) - {root, p})
        assert len(neighbours[p] & (neighbours[v] - {p})) == 0
    return int(5*(fixed-len(b)) == n), int(5*(free-len(b)) == n)


def all_small():
    total = prescribed = unrestricted = 0
    for n in range(2, 7):
        for sizes in groups(n):
            base, reps, pos = set(), set(), 0
            for size in sizes:
                reps.add(pos)
                base.update(combinations(range(pos, pos+size), 2))
                pos += size
            links = set(range(pos, n))
            independent = reps | links
            possible = [e for e in combinations(range(n), 2)
                        if e not in base and not set(e) <= independent]
            for edges in extensions(base, possible):
                if not connected(set(range(n))-reps, edges):
                    continue
                for x in range(n):
                    f, g = check(n, x, edges, reps, links)
                    total += 1
                    prescribed += f
                    unrestricted += g
    print("small rooted cases and equalities", total, prescribed, unrestricted)


def ten():
    # x-p-v-q-r and one W_2 arm on q.
    base = {(i, i+1) for i in range(4)} | {(3, 5), (5, 6), (6, 7), (5, 8), (8, 9)}
    optional = [tuple(sorted((i, j))) for i in (4, 7, 9) for j in (1, 3, 6, 8)
                if tuple(sorted((i, j))) not in base]
    total = prescribed = unrestricted = 0
    for edges in extensions(base, optional):
        f, g = check(10, 0, edges, {0, 4, 7, 9}, {2, 5})
        total += 1
        prescribed += f
        unrestricted += g
    print("ten vertices and equalities", total, prescribed, unrestricted)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    all_small()
    ten()
