"""Small witnesses for two distinctions in the planar cut arguments."""
from itertools import permutations


def good(n, edges, ranks):
    assert len(set(ranks)) == len(ranks) == len(edges)
    sources = [1 << i for i in range(n)]
    for _, (u, v) in sorted(zip(ranks, edges)):
        if sources[u] & sources[v]:
            return False
        sources[u] = sources[v] = sources[u] | sources[v]
    return True


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    path = [(0, 1), (1, 2), (2, 3)]
    assert good(4, path, [2, 1, 3])
    assert not good(5, path + [(0, 4), (3, 4)], [2, 1, 3, 4, 5])

    outer = [(i, (i + 1) % 6) for i in range(6)]
    fixed = [1, 3, 5, 2, 4, 6]
    assert good(6, outer, fixed)
    whole = outer + [(0, 6), (6, 3)]
    n = 0
    for a, b in permutations(range(1, 9), 2):
        slots = [i for i in range(1, 9) if i not in (a, b)]
        assert not good(7, whole, [slots[r - 1] for r in fixed] + [a, b])
        n += 1
    assert n == 56 and good(7, whole, [1, 2, 4, 6, 5, 7, 8, 3])
    print("C5 check passed, 56 C6 insertions excluded, reordered labelling verified")
