"""Ordinary one-hole play on the graphs from PetalWords.md."""

from itertools import combinations_with_replacement, permutations

from check_petal_words import H, T, X, board, economical, formulas, independent_number


def check_witness(adj, moves):
    # Replace U(X,H) by a single hole at H followed by (T,X,H).
    assert moves[0] == (X, H)
    taken = set(range(len(adj))) - {H}
    swap = {H: T, T: H}
    jumps = [(T, X, H)] + [tuple(swap.get(x, x) for x in m) for m in moves[1:]]
    for a, b, c in jumps:
        assert a in adj[b] and c in adj[b]
        assert a in taken and b in taken and c not in taken
        taken.difference_update((a, b))
        taken.add(c)
    assert all(adj[x].isdisjoint(taken) for x in taken)
    return len(taken)


def ordinary_maximum(adj):
    n = len(adj)
    full = (1 << n) - 1
    frontier = {full ^ (1 << x) for x in range(n)}
    triples = [((1 << a) | (1 << b), 1 << c)
               for b, row in enumerate(adj) for a, c in permutations(row, 2)]
    while frontier:
        following = set()
        for s in frontier:
            terminal = True
            for pair, last in triples:
                if s & pair == pair and s & last == 0:
                    terminal = False
                    following.add(s ^ pair ^ last)
            if terminal:
                return s.bit_count()
        frontier = following
    raise AssertionError


def plain(widths):
    # Only the blocks sharing the common vertex 0. Start with that hole.
    adj = [set()]
    centers = []
    for k in widths:
        z = len(adj)
        centers.append(z)
        adj.extend(set() for _ in range(k+1))
        for j in range(z+1, z+k+1):
            for a in (0, z):
                adj[j].add(a)
                adj[a].add(j)
    taken = set(range(1, len(adj)))

    def jump(a, b, c):
        assert a in adj[b] and c in adj[b]
        assert a in taken and b in taken and c not in taken
        taken.difference_update((a, b))
        taken.add(c)

    b = widths.count(2)
    s = len(widths)
    for _ in range(min(b, s//3)):
        a = centers.pop(0)
        for i in (1, 2):
            z = centers.pop()
            jump(z, z+1, 0)
            jump(a+i, 0, z+1)
    while centers:
        a = centers.pop()
        jump(a, a+1, 0)
        if centers:
            z = centers.pop()
            jump(z+1, 0, a+1)
            jump(z+2, z, z+1)
        else:
            jump(a+2, 0, a+1)
    assert all(adj[x].isdisjoint(taken) for x in taken)
    loss = max((s-b+1)//2, (s+2)//3)
    assert len(taken) == sum(widths) - loss
    if len(adj) <= 16:
        assert independent_number(adj) == sum(widths)
        assert ordinary_maximum(adj) == len(taken)
        return 1
    return 0


def test():
    pure = sizes = replayed = exact = 0
    for s in range(1, 13):
        for rest in combinations_with_replacement(range(2, 6), s):
            pure += plain(rest)
            sizes += 1
            for k in (2, 3, 4, 5):
                w = (k,) + rest
                adj, petals = board(w)
                m, _ = formulas(w)
                value = len(adj) - m - 1
                b, c = rest.count(2), int(k == 2)
                loss = max((s-b-c+1)//2, (s-c+2)//3)
                assert value == 1+sum(w)-loss
                assert check_witness(adj, economical(w, petals)) == value
                replayed += 1
                if len(adj) <= 16 or w == (3, 3, 3, 3):
                    assert ordinary_maximum(adj) == value
                    assert independent_number(adj) - value == m - s - 3
                    exact += 1
    print("bare witnesses", sizes, "all hole positions", pure)
    print("ordinary witnesses", replayed, "all hole positions", exact)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    test()
