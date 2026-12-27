"""Generate all remaining rank-four cores for two leaves. Read check_rank_four_kernels.py."""
from collections import Counter
import sys

from check_leaf_kernels import kernels
from check_rank_four_kernels import cactus, connected
from check_stretch_roots import roots


def generate(outer):
    count = Counter()
    for i, n, edges in kernels():
        vs = set(range(n))
        assert len(edges) == n + 3 and connected(vs, edges)
        if cactus(vs, edges):
            count["cactus"] += 1
            continue
        marks = [v for v in vs if cactus(vs - {v}, [e for e in edges if v not in e])]
        if any(not connected(vs - {v}, edges) or (v, v) in edges for v in marks):
            count["detached"] += 1
            continue
        if any(cactus(vs, edges[:j]+edges[j+1:]) for j in range(len(edges))):
            count["edge"] += 1
            continue
        # After the earlier filters, deleting a mark always leaves a connected
        # graph. If the remaining kernel has n-2 edges it is a tree.
        if any(sum(v not in e for e in edges) == n - 2 for v in marks):
            count["forest"] += 1
            continue
        if marks and sum(u in marks and w in marks for u, w in edges) >= len(marks) + 2:
            count["pairs"] += 1
            continue
        count["left"] += 1
        for k, a, paths in roots(n, edges):
            if a in marks:
                continue
            if outer and marks and sum(u in marks and w in marks for u, w in paths) >= len(marks) + 1:
                continue
            # For a core root only, AdjacentDeletion applies when a segment
            # flagged here has no interior point.
            flag = 0
            for j, (u, w) in enumerate(paths):
                if a in (u, w) and u != w:
                    rest = set(range(k)) - {u, w}
                    if cactus(rest, [e for e in paths if set(e) <= rest]):
                        flag |= 1 << j
            print(i, k, a, sum(1 << v for v in marks), flag, *(10*u + w for u, w in paths))
            count["representatives"] += 1
    print(dict(count), file=sys.stderr)
    assert sum(count.values()) - count["representatives"] == 111
    assert (count["left"], count["representatives"]) == (17, 66 if outer else 85)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    assert sys.argv[1:] in (["--outer"], ["--core"])
    generate(sys.argv[1] == "--outer")
