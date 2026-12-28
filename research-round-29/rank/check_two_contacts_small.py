"""Uncut shortest paths and the two successive cuts of TwoContacts.md."""
from collections import Counter
from check_cactus_four_small import alpha, examples, numbers, parts, rank


def sample():
    for n, edges in examples(6):
        a = set(range(n))
        for z in a:
            if sum(z in e for e in edges) < 2 or len(list(parts(a-{z}, edges))) != 1:
                continue
            if alpha(a-{z}, edges) != alpha(a, edges):
                continue
            for v in a-{z}:
                yield n, edges, z, v
    # Two nonadjacent contacts facing a graph of rank two.
    k = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 5)]
    for z, v in ((6, 7), (7, 6)):
        yield 8, k+[(6, 2), (6, 4), (7, 3), (7, 5)], z, v


def run():
    cuts, games = Counter(), Counter()
    seen = set()
    for n, edges, z, v in sample():
        y = n
        g = edges+[(y, z), (y, v)]
        h = set(range(n+1))
        side = h-{y, z}
        k = side-{v}
        t = alpha(h, g)-alpha(h-{y}, g)
        assert alpha(h, g) == alpha(side, g)+t
        assert alpha(side, g)-alpha(k, g) == 1-t and rank(side, g) <= 3
        if t and len(list(parts(k, g))) == 1 and rank(k, g) == 2:
            assert sum(v in e and z not in e for e in edges) <= 2
            cuts["joint"] += 1
        cuts["compulsory" if t else "optional"] += 1
        key = n, tuple(edges), min(z, v), max(z, v)
        if key in seen:
            continue
        seen.add(key)
        # (distance to the core, position of an extra leaf, if present)
        for distance, position in ((0, -1), (1, 1), (2, 0), (2, 1), (2, 2), (3, -1)):
            x = n+distance
            b = g+[(j, j+1) for j in range(y, x)]
            if position >= 0:
                b += [(n+position, x+1)]
            size = x+1+(position >= 0)
            a, m, d = numbers(size, b, x)
            assert d == m+a-size and 5*d <= size
            games[distance, position] += 1
    print("cuts", sorted(cuts.items()))
    print("games", sorted(games.items()), "total", games.total())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    run()
