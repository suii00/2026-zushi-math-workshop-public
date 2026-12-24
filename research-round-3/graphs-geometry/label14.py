"""Resolve the previous 17 joins; store full ranks and verify by two definitions."""
import argparse
from itertools import combinations
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "research-round-2/geometry-graphs"))
from join import FACES, RANKS, disk_boundary, edge, girth, good, graph_of, join, witness


def count_walks(adj, ranks):
    """Increasing walks with distinct ranks, processed in the order of their last edge."""
    endpoints = [None] * len(ranks)
    for u, neighbors in enumerate(adj):
        for v, i in neighbors:
            endpoints[ranks[i]] = (u, v)
    sources = [1 << u for u in range(len(adj))]
    for u, v in endpoints:
        # At most one increasing walk from any source to a given target.
        # Includes the empty walk. A repeated vertex would also violate this test.
        if sources[u] & sources[v]:
            return False
        sources[u], sources[v] = sources[u] | sources[v], sources[u] | sources[v]
    return True


def change_order(order, adj, rng):
    trial = list(order)
    for _ in range(65):
        a, b = rng.sample(range(len(trial)), 2)
        trial[a], trial[b] = trial[b], trial[a]
        if not count_walks(adj, trial):
            trial[a], trial[b] = trial[b], trial[a]
    return trial


def all_unresolved():
    boundary = disk_boundary(FACES)
    edges, _ = graph_of(FACES)
    pairs = [p for p in combinations(boundary, 2) if edge(*p) not in edges]
    old_seed = Random(1402)
    for p in pairs:
        for u, v in pairs:
            for q in ((u, v), (v, u)):
                adj, left, right = join(p, q, edges)
                if girth(adj) >= 5 and witness(adj, left, right, old_seed) is None:
                    yield (*p, *q), adj, (left, right)


def solve():
    _, patch = graph_of(FACES)
    rng = Random(31415)
    orders = [list(RANKS)]
    assert count_walks(patch, orders[0])
    for _ in range(125):
        orders.append(change_order(rng.choice(orders), patch, rng))
    rows = []
    for key, adj, copies in all_unresolved():
        for n in range(25000):
            # Each copy uses an independently modified, certified good order.
            left, right = ([ids[i] for i in sorted(range(18), key=rng.choice(orders).__getitem__)]
                           for ids in copies)
            seq = [0] * 18 + [1] * 18
            rng.shuffle(seq)
            stack = iter(left), iter(right)
            ranks = [None] * 36
            for rank, side in enumerate(seq):
                ranks[next(stack[side])] = rank
            if count_walks(adj, ranks):
                assert good(adj, ranks)
                rows.append((key, ranks))
                break
        else:
            raise ValueError(f"failed at {key}")
    return rows


def verify(rows):
    expected = {k: adj for k, adj, _ in all_unresolved()}
    assert len(expected) == len(rows) == 17
    assert len({k for k, _ in rows}) == 17
    for k, ranks in rows:
        assert sorted(ranks) == list(range(36))
        assert good(expected[k], ranks) and count_walks(expected[k], ranks)
    print("17 former unresolved joins verified, total 64/64")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    dest = HERE / "14-witnesses.tsv"
    if args.regenerate:
        rows = solve()
        verify(rows)
        dest.write_text("u v p q\tedge ranks in lexicographic order\n" + "".join(
            " ".join(map(str, k)) + "\t" + " ".join(map(str, r)) + "\n" for k, r in rows))
    else:
        rows = []
        for s in dest.read_text().splitlines()[1:]:
            k, r = s.split("\t")
            rows.append((tuple(map(int, k.split())), list(map(int, r.split()))))
        verify(rows)
