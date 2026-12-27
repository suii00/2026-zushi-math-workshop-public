"""Initial holes at mixed pairs, for PortArcs.md."""
from functools import cache
from itertools import combinations_with_replacement

from check_simplicial_pairs_small import bits, clique, numbers


def check(m, entry, mate, owners):
    n = 12 + 2*m
    points = [1 << i for i in range(n)]
    a, b, c, d, e, f, x, y, u, v, w, z = points[:12]
    core = points[12:]
    adj = dict.fromkeys(points, 0)
    for pair in ((a, c), (b, c), (d, f), (e, f), (a, x), (x, y),
                 (x, f), (c, core[entry])):
        clique(adj, pair)
    for p, q in zip(core, core[1:]):
        clique(adj, (p, q))
    groups = [core[2*i:2*i+2] for i in range(m)]
    groups[mate].append(y)
    groups[owners[0]].extend((u, v))
    groups[owners[1]].extend((w, z))
    for g in groups:
        clique(adj, g)

    full = sum(points)
    h = full - x - y - u - v - w - z
    assert numbers(adj, full) == (4+m, 5+m)
    assert numbers(adj, h) == (4+m, 2+m)
    s = {p for p in bits(h) if numbers(adj, h-p)[1] == 2+m}
    assert s == {a, b, d, e}
    moves = {(p+q, r) for q in adj for p in bits(adj[q]) for r in bits(adj[q]-p)}

    @cache
    def play(k):
        return max((play(k-i+j) for i, j in moves if k & (i | j) == i),
                   default=k.bit_count())

    result = play(full-x)
    play.cache_clear()
    assert 2*result >= 4+m
    return result


for m in (1, 2, 3):
    answers = [check(m, i, j, t) for i in range(2*m) for j in range(m)
               for t in combinations_with_replacement(range(m), 2)]
    print(m, len(answers), min(answers), max(answers))
