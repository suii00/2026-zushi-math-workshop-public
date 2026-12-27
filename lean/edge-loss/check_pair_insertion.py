"""Independent finite checks for PairInsertion.md."""

from collections import Counter
from itertools import combinations, permutations, product

from check_simplicial_pairs_small import bits, clique, numbers, play

# The centre has bit 0. The endpoints have bits 1 and 2, 3 and 4.
MUST = ((0, 1), (1, 2), (0, 3), (3, 4))
MAY = tuple(e for e in combinations(range(5), 2) if e not in MUST)


def add_pairs(k):
    return [(a, b) for i in range(k)
            for a, b in ((0, 2*i+1), (2*i+1, 2*i+2))]


def board(n, edges):
    g = {1 << i: 0 for i in range(n)}
    for x, y in edges:
        clique(g, (1 << x, 1 << y))
    return g


def search(g, initial, accept, limit):
    moves = {(u | v, w) for v in g for u, w in permutations(bits(g[v]), 2)}
    seen = {initial}
    todo = [initial]
    for s in todo:
        depth = initial.bit_count()-s.bit_count()
        if accept(s):
            return depth
        if depth == limit:
            continue
        for pair, dest in moves:
            if s & (pair | dest) == pair:
                t = s-pair+dest
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    raise AssertionError((g, initial))


def simple():
    for k in (2, 3):
        p = 2*k+1
        g = board(p+1, add_pairs(k)+[(0, p)])
        for keep in (1, 1 << p):
            initial = (1 << p)-2+keep
            assert search(g, initial, lambda s: s == keep, 2*k) == 2*k
    g = board(7, add_pairs(3))
    assert search(g, 126, lambda s: s == 1, 5) == 5
    print("restorations 4 triples 1")


def two():
    depths = Counter()
    for labels in product(range(5), repeat=4):
        # A positive label chooses one occupied old neighbour. If the
        # endpoints have a common unique neighbour use the same label.
        # In all other cases no endpoint having a contact may remain.
        forbidden = 0
        contacts = []
        for i, p in enumerate(labels):
            if p:
                contacts.append((4+p, 1+i))
                if p != labels[i ^ 1]:
                    forbidden |= 1 << (1+i)
        for mask in range(1 << len(MAY)):
            extra = [e for i, e in enumerate(MAY) if mask >> i & 1]
            g = board(9, list(MUST)+extra+contacts)

            def independent(s):
                return not s & forbidden and all(not g[v] & s for v in bits(s))

            depths[search(g, 510, independent, 4)] += 1
    assert sum(depths.values()) == 40000
    print("contacts", sum(depths.values()), sorted(depths.items()))


def counterexamples():
    for k in range(2, 6):
        n = 2*k+2
        stars = [(0, 1)]+[(i//k, i+2) for i in range(2*k)]
        base = board(n, stars)
        large = board(n+2, stars+[(n, n+1)]
                      +[(n+i//k, i+2) for i in range(2*k)])
        for g, f in ((base, 2*k), (large, 2*k-1)):
            assert numbers(g, sum(g))[0] == 2*k
            assert play(g, sum(g)) == f
        print("stars", k, 2*k, 2*k-1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    simple()
    two()
    counterexamples()
