"""Examples with an entire run of three or four matching edges."""
from collections import Counter
from itertools import combinations, product

from check_two_gaps_small import verify


def base(k):
    n = 8+k
    edges = set(combinations(range(4), 2)) | set(combinations(range(n-4, n), 2))
    edges.update((i, i+1) for i in range(3, n-4))
    return n, edges


def main():
    count = Counter()
    for k in (6, 8):
        n, edges = base(k)
        verify(n, edges, count)

    # A two-vertex branch forces its own perfect matching.
    # Closing the triangle forces the path vertex off the target.
    n, edges = base(6)
    for v, triangle in product(range(4, 10), (False, True)):
        e = edges | {(v, n), (n, n+1)}
        if triangle:
            e.add((v, n+1))
        verify(n+2, e, count)

    # At p2 and p5 the two attached triangles force both
    # covering vertices at the p2,p3 or p4,p5 transition.
    e = edges | {(5, n), (5, n+1), (n, n+1),
                 (8, n+2), (8, n+3), (n+2, n+3)}
    verify(n+4, e, count)
    assert count["graphs"] == count["gap two"] == 15
    print("boards", count["graphs"], "gap two", count["gap two"], "tight", count["tight"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
