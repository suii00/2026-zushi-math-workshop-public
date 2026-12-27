"""Recheck the nine boards of order 12 and every extension in HoleShift.md."""
from collections import Counter

from check_hole_order_small import Board

# Each pair of hexadecimal digits describes an edge, with a=10, b=11.
BOARDS_12 = [
    (9, "02 09 17 23 34 48 56 57 58 9a 9b"),
    (9, "01 09 12 23 37 45 46 47 48 68 9a 9b"),
    (9, "01 09 12 23 38 46 47 56 57 58 9a 9b"),
    (9, "01 09 12 23 35 45 46 47 48 67 68 9a 9b"),
    (10, "01 09 12 27 36 46 58 68 78 9a ab"),
    (10, "07 09 16 24 26 28 35 37 38 9a ab"),
    (10, "04 09 13 14 18 25 26 27 28 67 9a ab"),
    (10, "05 09 16 17 24 25 28 36 37 38 9a ab"),
    (10, "03 09 12 13 18 45 46 47 48 56 57 9a ab"),
]


def signature(b):
    # An isomorphism invariant obtained from walks of lengths one through six.
    history = [(1,)] * b.n
    for _ in range(6):
        history = [history[i] + (sum(history[j][-1] for j in b.adj[i]),)
                   for i in range(b.n)]
    return tuple(sorted(history))


def check():
    signatures = set()
    rank, extensions = Counter(), Counter()
    for hole, line in BOARDS_12:
        edges = [tuple(int(d, 16) for d in pair) for pair in line.split()]
        b = Board(12, edges)
        signatures.add(signature(b))
        rank[len(edges) - 11] += 1
        assert b.alpha == 7
        loss = [b.loss(i) for i in range(12)]
        assert max(loss) == 4 and loss.index(4) == hole and loss.count(4) == 1
        sites = sorted(i for i in range(12) if b.adj[i] == {hole})
        assert sites == ([10, 11] if hole == 9 else [11])
        h, w = 12, 13
        for option in range(1, 1 << len(sites)):
            base = edges + [(h, w)] + [(h, i) for j, i in enumerate(sites)
                                       if option >> j & 1]
            for subset in range(1 << 12):
                x = Board(14, base + [(w, i) for i in range(12) if subset >> i & 1])
                d = x.loss(h)
                assert d <= 4
                extensions[d] += 1
    assert len(signatures) == 9 and rank == {0: 3, 1: 4, 2: 2}
    assert sum(extensions.values()) == 69632
    print("rank", dict(sorted(rank.items())), "extensions", dict(sorted(extensions.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
