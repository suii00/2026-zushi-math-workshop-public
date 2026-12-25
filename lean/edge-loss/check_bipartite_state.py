"""Every proper state of both colourings on small connected bipartite boards."""
from functools import cache
from itertools import permutations

from check_assigned_hole_small import connected_coloured, graphs, vertices


def check(adj):
    n = len(adj)
    all_bits = (1 << n) - 1
    jumps = [(1 << i | 1 << j, 1 << k) for j, row in enumerate(adj)
             for i, k in permutations(vertices(row), 2)]

    @cache
    def best(p):
        return max((best(p ^ take ^ dest) for take, dest in jumps
                    if take & p == take and not dest & p), default=p.bit_count())

    @cache
    def matching(p):
        if not p:
            return 0
        x = p & -p
        return max([matching(p ^ x)] +
                   [1 + matching(p ^ x ^ (1 << j))
                    for j in vertices(adj[x.bit_length()-1] & p)])

    sides = [1, 0]
    todo = [0]
    for v in todo:
        other = int(bool(1 << v & sides[0]))
        fresh = adj[v] & ~(sides[0] | sides[1])
        sides[other] |= fresh
        todo.extend(vertices(fresh))

    if sides[0] | sides[1] != all_bits or any(
            adj[x] & side for side in sides for x in vertices(side)):
        raise ValueError(("colour", adj))
    total = tight = covered = tight_covered = 0
    for p in range(1, all_bits):
        for m in sides:
            h, x = m & ~p, p & ~m
            r, f = matching(h | x), best(p)
            delta = 3*f - (p & m).bit_count() - r
            if delta < 0:
                raise ValueError(("state", adj, p, m, r, f))
            total += 1
            tight += (delta == 0)
            if (p | m == all_bits and r == h.bit_count()
                    and m.bit_count() == n - matching(all_bits)):
                covered += 1
                tight_covered += (delta == 0)
    best.cache_clear()
    matching.cache_clear()
    return total, tight, covered, tight_covered


if __name__ == "__main__":
    for n in range(2, 10):
        reps = weight = 0
        counts = [0]*4
        for adj, k in graphs(n):
            reps += 1
            weight += k
            counts = [a+b for a, b in zip(counts, check(adj))]
        if 2*weight != connected_coloured(n):
            raise ValueError(("count", n))
        print(n, reps, weight, *counts, flush=True)
