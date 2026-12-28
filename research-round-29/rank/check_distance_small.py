"""Terminal star insertions and direct games for the distance estimate."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_move_to_leaf import connected, numbers


def boards(n):
    pairs = list(combinations(range(n), 2))
    for bits in range(1 << len(pairs)):
        g = [e for j, e in enumerate(pairs) if bits >> j & 1]
        if connected(n, g):
            yield g


def terminal(n, g, totals):
    # Symmetry fixes the centre at 0. Add any nonempty subset of its
    # missing edges, then use every legal jump, without root operations.
    new = [(0, j) for j in range(1, n) if (0, j) not in g]
    for bits in range(1, 1 << len(new)):
        edges = g+[e for j, e in enumerate(new) if bits >> j & 1]
        near = [set() for _ in range(n)]
        for a, b in edges:
            near[a].add(b)
            near[b].add(a)
        jumps = [(1 << i | 1 << j, 1 << k)
                 for j in range(n) for i, k in permutations(near[j], 2)]
        pairs = [(1 << a) | (1 << b) for a, b in edges]
        for s in range(1, 1 << n, 2):
            if any(s & e == e for e in pairs[:len(g)]):
                continue
            if all(s & e != e for e in pairs[len(g):]):
                continue
            pool = {s}
            for steps in (1, 2):
                pool = {v ^ a ^ b for v in pool for a, b in jumps if v & (a | b) == a}
                if any(all(v & e != e for e in pairs) for v in pool):
                    totals[steps] += 1
                    break
            else:
                raise AssertionError((g, edges, s))


def games(n, g, totals):
    # Centre 0 in H. Attach a path and, for odd lengths, one extra leaf.
    rank = len(g)-n+1
    for length in (4, 5, 6, 7):
        root = n+length-1
        order = root+1+length % 2
        edges = g+[(0, n)]+[(j, j+1) for j in range(n, root)]
        if length % 2:
            edges.append((n+1, root+1))
        _, _, d = numbers(order, edges, root)
        assert order-5*d >= length//4-3-10*max(0, rank-4)
        assert order-5*d >= 0  # stronger in these small examples
        totals[rank, length] += 1


def main():
    count, direct = Counter(), Counter()
    for n in range(2, 7):
        for g in boards(n):
            terminal(n, g, count)
            if n <= 4:
                games(n, g, direct)
    pairs = list(combinations(range(5), 2))
    for skipped in (0, 1, 2):
        games(5, pairs[skipped:], direct)
    print("terminal", sorted(count.items()))
    print("games", direct.total(), "ranks", sorted({r for r, _ in direct}))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
