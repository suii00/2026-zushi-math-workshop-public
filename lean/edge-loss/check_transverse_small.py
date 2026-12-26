"""Direct one-hole plays with matching partners outside the path."""
from collections import Counter
from itertools import combinations
from check_two_gaps_small import verify


def main():
    for k in (3, 4):
        count = Counter()
        marked = 0
        path = range(4, 4+k)
        chords = [(i, j) for i, j in combinations(path, 2) if j > i+1]
        for mask in range(1 << len(chords)):
            internal = {(i, i+1) for i in range(4, 3+k)}
            internal.update(e for b, e in enumerate(chords) if mask >> b & 1)
            for leaves in range(1 << k):
                if not leaves & (leaves >> 1):
                    continue
                matched = {i for i in path if leaves >> (i-4) & 1}
                # Use all leaves and all unmatched internal vertices.
                if any(u not in matched and v not in matched for u, v in internal):
                    continue
                edges = set(combinations(range(4), 2)) | set(combinations(range(4+k, 8+k), 2))
                edges.update(internal)
                edges.update({(3, 4), (3+k, 4+k)})
                edges.update((i, 8+k+b) for b, i in enumerate(sorted(matched)))
                # H has two edges outside the path and the indicated leaf
                # matching, of size |H|-(k+2). The two cliques and the
                # matched pairs bound the independence number by k+2.
                verify(8+k+len(matched), edges, count)
                marked += len(matched) < k
        assert count["graphs"] == count["gap two"] > 0
        print(k, count["graphs"], "with unmatched", marked, "tight", count["tight"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
