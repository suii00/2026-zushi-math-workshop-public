"""Choose one vertex or edge for each possible root of a rank-four block.

Read check_rank_four_kernels.py on stdin, write input to check_stretch.cpp.
An interior root is a new vertex splitting the chosen edge.
"""
from itertools import permutations
import sys


def roots(n, edges):
    group = []
    for p in permutations(range(n)):
        moved = [tuple(sorted((p[a], p[b]))) for a, b in edges]
        if sorted(moved) == edges:
            group.append((p, moved))
    for r in range(n):
        if min(p[r] for p, _ in group) == r:
            yield n, r, edges
    for j, (a, b) in enumerate(edges):
        # Equal parallel edges may be exchanged independently.
        if min(edges.index(moved[j]) for _, moved in group) == j:
            yield n+1, n, edges[:j]+[(a, n)]+edges[j+1:]+[(b, n)]


def main():
    data = sys.stdin.read().splitlines()
    assert len(data) == 22 and data[17] == "kernels 17 no deletion 2"
    vertices = interiors = patterns = 0
    for row, line in enumerate(data[:17], 1):
        deg, code, _, _ = line.split(" | ")
        n = len(deg)
        edges = [tuple(map(int, e)) for e in code.split()]
        assert edges == sorted(edges) and len(edges) == n+3
        for v, r, cut in roots(n, edges):
            vertices += v == n
            interiors += v > n
            patterns += 1 << len(cut)
            print(row, v, r, *(10*a+b for a, b in cut))
    assert (vertices, interiors, patterns) == (38, 48, 34272)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
