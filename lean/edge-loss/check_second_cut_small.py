"""Full games on rank-five examples, and direct checks of the joint repair."""
from collections import Counter
from itertools import combinations, permutations

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import canonical


def full():
    seen, counts = set(), Counter()
    for n, edges in examples(7):
        for edge in combinations(range(n), 2):
            if edge in edges or edge[::-1] in edges:
                continue
            g = edges+[edge]
            key = n, canonical(n, g)
            if key in seen:
                continue
            seen.add(key)
            assert len(g) == n+4
            good = [s for s in range(1 << n)
                    if all(not (s >> i & s >> j & 1) for i, j in g)]
            alpha = max(s.bit_count() for s in good)
            for y in range(n):
                degree = sum(y in a for a in g)
                if degree < 3 or any(not (s >> y & 1) for s in good if s.bit_count() == alpha):
                    continue
                for extra in ([], [(0, 1)], [(0, 1), (0, 2)]):
                    x = n+1+len(extra)
                    board = g+[(n, y), (n, x)]+[(n+i, n+j) for i, j in extra]
                    a, m, d = numbers(x+1, board, x)
                    assert a == alpha+len(extra)+1
                    assert 5*d <= x+1 and d == m+a-x-1
                    counts[n, degree] += 1
    print("full", sorted(counts.items()))


def repair():
    # vertices 0,1,2,3 stand for y,z,w,p. p may be occupied in the
    # ambient board. No jump through an additional exterior vertex is used.
    tested = Counter()
    for r in (2, 3):
        n = r+4
        vertices = set(range(4, n))
        links = list(combinations(sorted(vertices), 2))
        possible = links+[(u, v) for u in range(3) for v in sorted(vertices)]+[(1, 2)]
        for code in range(1 << len(possible)):
            edges = [(0, i) for i in (1, 2, 3)]
            edges += [a for i, a in enumerate(possible) if code >> i & 1]
            adj = [set() for _ in range(n)]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            if any(not (adj[i] & vertices) for i in vertices) or len(adj[1] & vertices) > 1:
                continue
            now = [(1 << i) | (1 << j) for i, j in edges]
            kept = [(1 << i) | (1 << j) for i, j in edges
                    if i == 0 or i in vertices]
            jumps = [((1 << i) | (1 << j), 1 << k)
                     for j in range(n) for i, k in permutations(adj[j], 2) if k != 3]
            good = {s for s in range(1 << n) if all(s & e != e for e in now)}
            remaining = {s for s in range(1 << n) if all(s & e != e for e in kept)}-good
            for step in (1, 2):
                earlier = {s for s in range(1 << n)
                           if any(s & (a | b) == a and s ^ a ^ b in good for a, b in jumps)}
                tested[r, step] += len(earlier & remaining)
                remaining -= earlier
                good |= earlier
            assert not remaining
    print("repair", sorted(tested.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    repair()
    full()
