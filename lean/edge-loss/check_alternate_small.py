"""Path examples with alternating matched and unmatched vertices."""
from collections import Counter
from itertools import combinations, product

from check_two_gaps_small import verify


def square(k):
    # Two triangles at y and v. Number the inner path 1,...,k.
    x, y, u, v, z, w, a, b, c, d = range(k+1, k+11)
    path = [y, x, *range(1, k+1), u, v]
    edges = set(zip(path, path[1:]))
    edges.update({(x, z), (z, 2), (u, w), (w, k-1)})
    for tri in [(y, a, b), (v, c, d)]:
        edges.update(combinations(tri, 2))
    target = set(range(1, k+1, 2)) | {z, w, a, c}
    if k == 7:
        edges.add((4, k+11))
        target.add(k+11)
    edges |= {(j, i) for i, j in edges}
    pegs = {i for i, j in edges} - {u}
    jumps = [(c, v, u), (k, u, v)]
    jumps.extend((i-2, i-1, i) for i in range(k, 2, -2))
    jumps.extend([(y, x, 1), (b, a, y), (v, d, c)])
    for i, j, h in jumps:
        assert (i, j) in edges and (j, h) in edges and i != h
        assert {i, j} <= pegs and h not in pegs
        pegs.difference_update({i, j})
        pegs.add(h)
    assert pegs == target - {a} | {y}
    assert not any({i, j} <= pegs for i, j in edges)
    assert len(pegs) == k+2
    print("squares", k, "jumps", len(jumps), "pegs", len(pegs))


def main():
    for k in (3, 4, 5):
        count = Counter()
        for side in (0, 1):
            matched = list(range(4+side, 4+k, 2))
            internal = [(i, j) for i, j in combinations(range(4, 4+k), 2)
                        if j > i+1 and (i in matched or j in matched)]
            for flags in product((False, True), repeat=len(internal)):
                edges = set(combinations(range(4), 2))
                edges.update(combinations(range(4+k, 8+k), 2))
                edges.update((i, i+1) for i in range(3, 4+k))
                edges.update((i, 8+k+j) for j, i in enumerate(matched))
                edges.update(e for e, f in zip(internal, flags) if f)
                verify(8+k+len(matched), edges, count)
        assert count["graphs"] == count["gap two"] > 0
        print("alternating", k, dict(count))
    for k in (5, 7):
        square(k)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
