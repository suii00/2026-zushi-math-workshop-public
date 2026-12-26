"""Generate the additional cores of connected leafless rank-four graphs.

Loops contribute two to the degree. A mark on a loop splits it into two
parallel paths, so the usual prohibition on two bare copies applies.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product

from check_rank_four_kernels import candidates, connected
from check_stretch_roots import roots


def cores():
    for n in range(1, 7):
        vertices = set(range(n))
        for d in combinations_with_replacement(range(3, 9), n):
            if sum(d) != 2*n+6:
                continue
            perms = [p for p in permutations(range(n)) if tuple(d[i] for i in p) == d]
            for counts in product(*(range(x//2+1) for x in d)):
                sub = [x-2*y for x, y in zip(d, counts)]
                loops = [(i, i) for i in range(n) for _ in range(counts[i])]
                for bare in candidates(sub):
                    if not connected(vertices, bare):
                        continue
                    if not loops and all(connected(vertices-{a}, bare) for a in vertices):
                        continue
                    edges = sorted(list(bare)+loops)
                    for p in perms:
                        if sorted(tuple(sorted((p[a], p[b]))) for a, b in edges) < edges:
                            break
                    else:
                        yield n, edges


def main():
    sizes = Counter()
    count = patterns = 0
    for row, (n, edges) in enumerate(cores(), 1):
        sizes[n] += 1
        for v, r, cut in roots(n, edges):
            count += 1
            patterns += 1 << len(cut)
            print(row, v, r, *(10*x+y for x, y in cut))
    assert sizes == {1: 1, 2: 6, 3: 18, 4: 31, 5: 26, 6: 12}
    assert (count, patterns) == (685, 226416)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
