"""Ordinary solitaire only. Evaluate all single and double holes on small boards."""
from collections import Counter
from functools import cache
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_cut_residual import graphs  # Only graph generation.


def board(n, edges, stats):
    vertices = [1 << i for i in range(n)]
    full = sum(vertices)
    adj = {i: set() for i in vertices}
    for i, j in edges:
        adj[1 << i].add(1 << j)
        adj[1 << j].add(1 << i)
    moves = [(a | b, c) for b in vertices for a, c in permutations(adj[b], 2)]

    @cache
    def score(pegs):
        value = -1
        for take, put in moves:
            if pegs & take == take and not pegs & put:
                value = max(value, score(pegs ^ take ^ put))
        return pegs.bit_count() if value < 0 else value

    independent = {0}
    for v in vertices:
        independent.update([s | v for s in independent if not s & sum(adj[v])])
    alpha = max(map(int.bit_count, independent))
    maxima = [s for s in independent if s.bit_count() == alpha]
    singles = {v: score(full ^ v) for v in vertices}
    low = {v for v in vertices if 2 * singles[v] < alpha}
    leaves = {v for v in vertices if len(adj[v]) == 1}
    if 2 * max(singles.values()) == alpha:
        assert not leaves
        stats["free equality"] += 1
    assert any(not s & sum(low) for s in maxima)
    assert not low & leaves
    stats["graphs"] += 1
    stats["holes"] += n
    stats["leaf"] += len(leaves)
    stats["low"] += len(low)
    for v in vertices:
        nv = adj[v]
        if v in low:
            count = len(nv & leaves)
            assert count in (1, 2) and len(nv) == count + 1
            stats[f"support-{count}"] += 1
            assert 2 * singles[v] == alpha - 1
            assert not any(adj[v] & adj[u] or v in adj[u] for u in low - {v})
        for w in vertices:
            if v != w:
                assert singles[v] + score(full ^ v ^ w) >= alpha
        if all(singles[v] + singles[w] == alpha for w in nv):
            stats["flat"] += 1
            stats[f"flat-{n}"] += 1
            if any(not s & v for s in maxima):
                assert strong_return(vertices, adj, v) * 2 >= alpha
                stats["returns"] += 1


def strong_return(vertices, adj, contact):
    outside = 1 << len(vertices)
    extended = {v: ns.copy() for v, ns in adj.items()}
    extended[outside] = {contact}
    extended[contact].add(outside)
    moves = [(a | b, c) for b, ns in extended.items() for a, c in permutations(ns, 2)]

    @cache
    def opt(pegs):
        if not pegs & (outside | contact):
            if all(not (pegs & v and pegs & sum(ns)) for v, ns in extended.items()):
                return pegs.bit_count()
        return max((opt(pegs ^ take ^ put) for take, put in moves
                    if pegs & take == take and not pegs & put), default=-1)
    return opt(sum(vertices))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    counts = Counter()
    for size, edges in graphs(8):
        board(size, edges, counts)
    print(dict(sorted(counts.items())))
