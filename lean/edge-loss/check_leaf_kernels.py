"""Rank four with one leaf. Read check_rank_four_kernels.py on stdin."""
from collections import Counter
import sys

from check_cut_roots import cores
from check_rank_four_kernels import cactus, connected
from check_stretch_roots import roots


def kernels():
    lines = sys.stdin.read().splitlines()
    assert len(lines) == 22 and lines[17] == "kernels 17 no deletion 2"
    for i, line in enumerate(lines[:17], 1):
        degrees, edges, _, _ = line.split(" | ")
        yield i, len(degrees), [tuple(map(int, s)) for s in edges.split()]
    for j, (n, edges) in enumerate(cores(), 101):
        yield j, n, edges


def main(core=False):
    count = Counter()
    for i, n, edges in kernels():
        vs = set(range(n))
        assert len(edges) == n + 3 and connected(vs, edges)
        if cactus(vs, edges):
            count["cactus"] += 1
            continue
        # Deleting a point on a loop also detaches the interior of that loop
        # if the deleted point is its base. Loops themselves are cacti.
        marks = [v for v in vs if cactus(vs-{v}, [e for e in edges if v not in e])]
        if any(not connected(vs-{v}, edges) or (v, v) in edges for v in marks):
            count["detached"] += 1
            continue
        if any(cactus(vs, edges[:j]+edges[j+1:]) for j in range(len(edges))):
            count["edge"] += 1
            continue
        count["left"] += 1
        for k, a, paths in roots(n, edges):
            if a in marks:
                continue
            if marks and sum(u in marks and v in marks for u, v in (edges if core else paths)) >= len(marks) + core:
                continue
            assert all(u < v for u, v in paths)
            print(i, k, a, sum(1 << v for v in marks), *(10*u+v for u, v in paths))
            count["marked"] += 1
    print(dict(count), file=sys.stderr)
    assert sum(count.values()) - count["marked"] == 111


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    assert sys.argv[1:] in ([], ["--core"])
    main(bool(sys.argv[1:]))
