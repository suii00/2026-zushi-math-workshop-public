"""Direct forward verification of the rank two and three hits on fifteen points."""
from functools import cache
from itertools import combinations, product, zip_longest
from math import comb
from square_trees import trees
from check_example import jumps, terminal_counts


def parse(line):
    fields = line.split()
    assert fields[:1] == ["hit"] and fields[2:5] == ["15", "7", "9"]
    edges = {(0, 1), (1, 2), (2, 3)}
    n = 4
    for i, tree in enumerate(fields[5:9]):
        path = [i]
        for ch in tree:
            if ch == "(":
                edges.add((path[-1], n))
                path.append(n)
                n += 1
            elif ch == ")":
                path.pop()
        assert path == [i]
    assert n == 15
    for xy in fields[9:]:
        edges.add(tuple(map(int, xy.split("-"))))
    assert len(edges) == 13 + int(fields[1])
    return edges


def direct(edges):
    vertices = frozenset(range(15))
    starts = [vertices - {i} for i in vertices]
    return max(terminal_counts(jumps(sorted(edges)), starts))


@cache
def depths(code):
    counts = []
    h = 0
    for ch in code:
        if ch == "(":
            if h == len(counts):
                counts.append(0)
            counts[h] += 1
            h += 1
        else:
            h -= 1
    return counts


def neighbouring(layers):
    return sum(comb(a, 2) for a in layers) + sum(a*b for a, b in zip(layers, layers[1:]))


@cache
def expected_counts(n):
    """Count eligible extensions from layer sizes, without listing any chords."""
    totals = [0]*5
    for i, j, k in combinations(range(1, n), 3):
        parts = map(trees, [i, j-i, k-j, n-k])
        for labels in product(*parts):
            if labels[::-1] < labels:
                continue
            levels = [depths(s) for s in labels]
            all_levels = [sum(row) for row in zip_longest(*levels, fillvalue=0)]
            free = neighbouring(all_levels) - n
            internal = sum(map(neighbouring, levels)) - (n-4)
            totals[0] += 1
            for q in range(1, 5):
                totals[q] += comb(free, q) - comb(internal, q)
    return totals


def main():
    import sys
    hits = []
    rows = {}
    for line in sys.stdin:
        if line.startswith("hit "):
            hits.append(parse(line))
        elif line.startswith("rank "):
            rank, n, bases, tests, num = map(int, line.split()[1::2])
            assert (rank, n) not in rows
            expected = expected_counts(n)
            assert (bases, tests) == (expected[0], expected[rank-1])
            assert num == (0 if n < 15 else rank)
            rows[rank, n] = tests
    ranks = (2, 3, 4, 5) if '--rank5' in sys.argv[1:] else (2, 3, 4)
    assert set(rows) == {(r, n) for r in ranks for n in range(4, 16-(r >= 4))}
    for r in ranks:
        print("rank", r, "through 14", sum(rows[r,n] for n in range(4, 15)))
    # X A B Y, five points on the tail, four inside the other cycle, two leaves.
    base = {(0, 1), (1, 2), (2, 3), (1, 4), (1, 9), (2, 12), (12, 13), (2, 14)}
    base |= {(i, i+1) for i in [4, 5, 6, 7, 9, 10, 11]}
    variants = [base, base | {(5, 8)}, base | {(10, 13)}]
    counts = [0, 0, 0]
    for edges in hits:
        found = []
        for v in (12, 13):
            # The number 11 in the enumeration labels Z.
            label = [*range(11), 12, 0, 0, 14]
            label[v], label[25-v] = 11, 13
            assert sorted(label) == list(range(15))
            board = {tuple(sorted([label[i], label[j]])) for i, j in edges}
            if board in variants:
                found.append(variants.index(board))
        assert len(set(found)) == 1
        counts[found[0]] += 1
    assert counts == [2, 2, 1]
    for i, h in enumerate(variants):
        g = h | {(0, 3)}
        assert direct(g) == 7 and direct(h) == 9
        degree = sorted(sum(v in e for e in g) for v in range(15))
        triangles = sum(all(e in g for e in combinations(t, 2))
                        for t in combinations(range(15), 3))
        bridges = 0
        for drop in g:
            seen = {0}
            for _ in range(14):
                for a, b in g - {drop}:
                    if a in seen or b in seen:
                        seen.update((a, b))
            bridges += len(seen) < 15
        assert bridges == [7, 4, 6][i]
        print("type", i, "hits", counts[i], "triangles", triangles, "bridges", bridges,
              "degrees", degree, "F", 7, 9)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
