"""Unlabelled connected boards. Check every nonbridge deletion up to order six."""
from functools import cache
from itertools import combinations, permutations


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def count(n):
    pairs = list(combinations(range(n), 2))
    codes = {e: 1 << i for i, e in enumerate(pairs)}
    relabel = [[codes[tuple(sorted((p[i], p[j])))] for i, j in pairs]
               for p in permutations(range(n))]
    canonical = {}
    for graph in range(1 << len(pairs)):
        if graph in canonical:
            continue
        indices = [x.bit_length() - 1 for x in bits(graph)]
        for p in relabel:
            canonical[sum(p[i] for i in indices)] = graph
    full = (1 << n) - 1

    @cache
    def score(graph):
        adj = [0] * n
        for (i, j), bit in codes.items():
            if graph & bit:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        reach = 1
        for _ in range(n):
            for v in bits(reach):
                reach |= adj[v.bit_length() - 1]
        if reach != full:
            return None

        # The pair records the three toggled bits and the two required pegs.
        moves = []
        for y, neighbors in enumerate(adj):
            for x, z in permutations(bits(neighbors), 2):
                occupied = x | (1 << y)
                moves.append((occupied | z, occupied))

        @cache
        def best(pegs):
            return max((best(pegs ^ mask) for mask, need in moves
                        if pegs & mask == need), default=pegs.bit_count())

        return max(best(full ^ hole) for hole in bits(full))

    total = drops = 0
    for graph in set(canonical.values()):
        before = score(graph)
        if before is None:
            continue
        total += 1
        after = [score(canonical[graph ^ e]) for e in bits(graph)]
        drops += any(v is not None and v < before for v in after)
    return total, drops


if __name__ == "__main__":
    for n, expected in enumerate([(1, 0), (2, 0), (6, 1), (21, 3), (112, 11)], 2):
        result = count(n)
        assert result == expected
        print(n, "connected classes", result[0], "ED", result[1])
