"""Audit the local classification on small graphs by holes at each exact cost."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_cut_residual import graphs  # Only unlabelled input graphs.


def balances(root, moves, ends, allow_d):
    """Maximise C-D by hole set at each fixed cost 0..5, before taking prices."""
    states = {0: 0}
    for h in range(6):
        # At most one free step in each gap.
        for holes, p in list(states.items()):
            if holes & root:
                key = holes ^ root
                states[key] = max(states.get(key, -100), p+1)
        yield max((p for holes, p in states.items() if holes in ends), default=-100)
        if h == 5:
            return
        after = {}
        for holes, p in states.items():
            for take, put, score in moves:
                if score and not allow_d:
                    continue
                if holes & (take | put) == put:
                    key = holes ^ take ^ put
                    after[key] = max(after.get(key, -100), p+score)
        states = after


def check(n, edges, counts):
    es = {frozenset(e) for e in edges}
    ordinary = [(1 << x | 1 << y, 1 << z, 0) for x, y, z in permutations(range(n), 3)
                if {x, y} in es and {y, z} in es]
    ends = {h for h in range(1 << n) if all((1 << x | 1 << y) & h for x, y in edges)}
    tau = min(h.bit_count() for h in ends)
    for root in range(n):
        p = 1 << root
        neighbours = [1 << y for y in range(n) if {root, y} in es]
        moves = ordinary + [(p, 0, -1)]
        for v in neighbours:
            moves.extend([(v | p, 0, 0), (p, v, 0)])
        full = list(balances(p, moves, ends, True))
        if max(full[:4]) < -5:
            counts['outside'] += 1
            continue
        pure = list(balances(p, moves, ends, False))
        m = next(i for i in range(4) if full[i] != -100)
        w = full[m]
        if w >= 0:
            assert w == pure[m]
        else:
            assert w == -1 and len(neighbours) == 1 and 2 <= m == tau and n >= 2*m+1
            assert all(not h & p for h in ends if h.bit_count() == tau)
        row = next(((k, full[m+k]-w) for k in range(1, 6-m) if full[m+k]-w > 2*k),
                   (1, 2) if w < 0 else (0, 0))
        assert row in {(0, 0), (1, 2), (1, 3), (1, 4), (2, 5)}
        a, b = row
        if a:
            assert pure[m+a] >= w+b
        for u, v in [(0, 1), (1, 4), (1, 3), (2, 5), (1, 2)]:
            actual = min(v*i-u*q for i, q in enumerate(full) if q != -100)
            assert actual == v*m-u*w-max(0, u*b-v*a)
        counts[row] += 1


if __name__ == '__main__':
    counts = Counter()
    for n, edges in graphs(7):
        check(n, edges, counts)
    print('total', counts.total(), 'outside', counts.pop('outside'))
    print('included', counts.total(), sorted(counts.items()))
