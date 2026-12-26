"""All ordinary jumps on double cliques with prescribed path decorations."""
from collections import Counter
from itertools import combinations, product

from check_two_gaps_small import verify


def shape(k, leaves):
    # The two remaining K2 components have forced perfect matchings.
    # Enumerate the internal matching and take every compatible leaf.
    scores = []
    for word in product((0, 1), repeat=k-1):
        if any(x and y for x, y in zip(word, word[1:])):
            continue
        used = {v for i, x in enumerate(word, 1) if x for v in (i, i+1)}
        ext = len(set(leaves) - used)
        m = sum(word)
        adjacent = sum(x*y for x, y in zip(word, word[2:]))
        scores.append((m+ext, m, 2*m+ext, -adjacent))
    _, m, cover, neg = max(scores)
    if cover < k:
        assert k % 2 and 2*m == k-1
        return "odd"
    if m:
        assert neg >= -1
    return "covered" if m else "no internal edge"


def test(k, leaves, count):
    n = 8+k+len(leaves)
    edges = set(combinations(range(4), 2)) | set(combinations(range(4+k, 8+k), 2))
    edges.update((i, i+1) for i in range(3, 4+k))
    edges.update((3+t, 8+k+i) for i, t in enumerate(leaves))
    verify(n, edges, count)
    count[shape(k, leaves)] += 1


def main():
    count = Counter()
    for k in (3, 4, 5):
        for r in range(k+1):
            for leaves in combinations(range(1, k+1), r):
                test(k, leaves, count)
    # Three matching edges separated by two externally covered vertices.
    test(8, (3, 6), count)
    # A double run separated from a single matching edge.
    test(7, (5,), count)
    for k in (7, 9, 11):
        test(k, (), count)
    assert count["gap two"] == count["graphs"] == 61
    for key in ("graphs", "odd", "covered", "no internal edge", "tight"):
        print(key, count[key])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
