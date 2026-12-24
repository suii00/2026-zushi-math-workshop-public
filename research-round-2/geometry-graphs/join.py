"""Test two-terminal joins of pentagon patches with independent edge orders."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-1/13-16"))
from labels14 import FACES, RANKS, disk_boundary, edge, girth, good, graph_of


def join(first, second, edges):
    mapping = dict(zip(second, first))
    mapping.update({v: i for i, v in enumerate(
        (v for v in range(13) if v not in mapping), 13)})
    faces = FACES + [tuple(mapping[v] for v in face) for face in FACES]
    new_edges, adj = graph_of(faces)
    first_ids = [new_edges.index(e) for e in edges]
    second_ids = [new_edges.index(edge(mapping[x], mapping[y])) for x, y in edges]
    return adj, first_ids, second_ids


def witness(adj, first_ids, second_ids, rng):
    by_rank = sorted(range(len(RANKS)), key=RANKS.__getitem__)
    left = [first_ids[i] for i in by_rank]
    right = [second_ids[i] for i in by_rank]
    positions = [
        tuple(range(0, 36, 2)), tuple(range(1, 36, 2)),
        tuple(range(18)), tuple(range(18, 36)),
    ]
    positions.extend(tuple(sorted(rng.sample(range(36), 18))) for _ in range(400))
    for trial, pos in enumerate(positions):
        weave = set(pos)
        ia, ib = iter(left), iter(right)
        ranks = [None] * 36
        for rank in range(36):
            ranks[next(ia if rank in weave else ib)] = rank
        if good(adj, ranks):
            return trial
    return None


if __name__ == "__main__":
    boundary = disk_boundary(FACES)
    edges, _ = graph_of(FACES)
    pairs = [pair for pair in combinations(boundary, 2) if edge(*pair) not in edges]
    rng = Random(1402)
    counts = Counter()
    for first in pairs:
        for u, v in pairs:
            for second in [(u, v), (v, u)]:
                adj, left, right = join(first, second, edges)
                assert len(adj) == 24 and len(set(left + right)) == 36
                if girth(adj) < 5:
                    counts["girth below 5"] += 1
                    continue
                trial = witness(adj, left, right, rng)
                key = "unresolved" if trial is None else "fixed weave" if trial < 4 else "random weave"
                counts[key] += 1
    print(len(pairs), "boundary pairs on each patch", dict(counts))
