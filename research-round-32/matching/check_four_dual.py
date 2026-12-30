"""Seven marked vertices. Play from vertex covers to the three prescribed pegs."""

from itertools import combinations, permutations


V = frozenset("abcdefg")
EDGES = ["ab", "bc", "cd"] + [
    i+j for i, j in combinations(sorted(V), 2) if i+j not in ("ab", "bc", "cd")
]
BIT = {frozenset(e): 1 << i for i, e in enumerate(EDGES)}


def inside(s):
    return sum(BIT[frozenset(pair)] for pair in combinations(s, 2))


def paths(pegs):
    if len(pegs) == 3:
        if pegs == frozenset("abc"):
            yield 0
        return
    for i, j in permutations(pegs, 2):
        for k in V - pegs:
            edges = inside((i, j)) | inside((j, k))
            for suffix in paths((pegs - {i, j}) | {k}):
                yield edges | suffix


def main():
    # The fixed path stays on one side of any cut with no crossing edge.
    cuts = [inside(V) ^ inside(s) ^ inside(V - set(s))
            for n in range(1, 4) for s in combinations("efg", n)]
    # Two disjoint edges ab, cd give alpha <= 5.
    ind = {n: [inside(s) for s in combinations(V, n)] for n in (4, 5)}
    tests = set()
    for size in range(3, 6):
        for cover in combinations(V, size):
            forbidden = inside(V - set(cover))
            tests.update((needed, forbidden) for needed in paths(frozenset(cover))
                         if not needed & forbidden)
    connected = four = 0
    bad = set()
    for graph in range(7, 1 << len(EDGES), 8):
        if not all(graph & cut for cut in cuts):
            continue
        connected += 1
        if any(not graph & m for m in ind[5]) or all(graph & m for m in ind[4]):
            continue
        four += 1
        if not any(graph & yes == yes and not graph & no for yes, no in tests):
            bad.add(graph)

    expected = set()
    for g in "efg":
        u, v = sorted(set("efg") - {g})
        base = 7 | inside(("d", g)) | inside((u, v))
        bu, bv = inside(("b", u)), inside(("b", v))
        for branch in (bu, bv, bu | bv):
            for extra in (0, inside("ad")):
                expected.add(base | branch | extra)
    assert bad == expected
    print("dual", 1 << (len(EDGES) - 3), connected, four, len(bad))


if __name__ == "__main__":
    main()
