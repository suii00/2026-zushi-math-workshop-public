"""Direct enumeration of components and boards in RigidFour.md."""

from collections import Counter
from itertools import combinations, permutations

from check_simplicial_pairs_small import bits, clique, numbers, play


def verify():
    adj = list(combinations(range(4), 2))
    counts = Counter()
    rooted = initial = 0
    for label in range(1 << 6):
        edges = [adj[i] for i in range(6) if label >> i & 1]
        g = {1 << i: 0 for i in range(4)}
        for i, j in edges:
            clique(g, (1 << i, 1 << j))
        seen = 1
        for _ in range(3):
            for u in bits(seen):
                seen |= g[u]
        if seen != 15 or numbers(g, 15) != (2, 2):
            continue
        degrees = tuple(sorted(s.bit_count() for s in g.values()))
        counts[degrees] += 1
        targets = [u+v for u, v in combinations(g, 2) if not v & g[u]]
        hits = [s for s in range(1, 16) if all(s & m for m in targets)]
        minimal = [s for s in hits if all(s-i not in hits for i in bits(s))]
        assert all(s.bit_count() <= 2 for s in minimal)
        choices = []
        for k in range(len(minimal)+1):
            for chosen in combinations(minimal, k):
                if any(a & b for a, b in combinations(chosen, 2)):
                    continue
                assert k <= 2
                choices.append(chosen)

        # Test all labellings of the path rather than applying
        # a preselected automorphism of a particular graph.
        ports = set()
        starts = set()
        for a, b, c, d in permutations(g):
            if not (b & g[a] and c & g[b] and d & g[c]):
                continue
            other = bool(a & g[c]), bool(a & g[d]), bool(b & g[d])
            if other == (False, False, False):
                ports.update((a, b))
            elif other == (True, False, False):
                ports.update((b, c, d))
            elif other in ((False, True, False), (True, False, True),
                           (True, True, False)):
                ports.add(b)
            else:
                continue
            for chosen in choices:
                if not chosen or other == (True, True, False):
                    continue
                if other == (True, False, True) and a not in chosen:
                    continue
                starts.add(chosen)
        assert ports == set(g)
        assert starts == set(choices) - {()}
        rooted += len(ports)*len(choices)
        initial += len(starts)
    print("components", sorted(counts.items()))
    print("port cases", rooted, "initial cases", initial)


def board(extra, selected, port):
    # Path 0-1-2-3 and path 4-5-6. Link the latter's centre
    # to one vertex of the former. Add three pairs 78, 9a, bc.
    g = {1 << i: 0 for i in range(13)}
    for u, v in [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (5, port)] + extra:
        clique(g, (1 << u, 1 << v))
    assert numbers(g, 127) == (4, 3)
    assert {i for i in range(7) if numbers(g, 127-(1 << i))[1] == 3} == {4, 6}
    for j, sites in enumerate(selected + [(4,)]):
        a = 1 << (7+2*j)
        clique(g, (a, 2*a))
        for u in sites:
            clique(g, (a, 1 << u))
            clique(g, (2*a, 1 << u))
    # For singleton blockers the first two pairs must also be
    # prevented from increasing the independence number jointly.
    if any(len(s) == 1 for s in selected):
        clique(g, tuple(1 << i for i in range(7, 11)))
    full = sum(g)
    assert numbers(g, full) == (4, 6)
    ans = play(g, full)
    assert 2 <= ans <= 4
    return ans


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify()
    for extra, chosen in [
        ([], [(0, 1), (2, 3)]),
        ([(0, 3)], [(0, 3), (1, 2)]),
        ([(0, 2)], [(0, 1), (3,)]),
        ([(0, 2), (1, 3)], [(0,), (3,)]),
    ]:
        print("board", extra, *(board(extra, chosen, v) for v in range(4)))
