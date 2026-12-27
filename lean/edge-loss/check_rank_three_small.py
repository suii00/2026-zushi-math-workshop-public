"""Compare all 40 fields to direct play on connected graphs through seven vertices."""

from collections import Counter, defaultdict
from functools import cache
from itertools import chain, combinations, permutations, product
import sys


WORDS = ("", "D", "U", "DC", "DD", "DL", "DU", "UC", "UD", "UL",
         "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC")
PAIRS = ((2, 5), (2, 14), (2, 29), (5, 8), (5, 10), (5, 11))
MISSING = -1000


def canonical(n, edges):
    adjacent = [set() for _ in range(n)]
    for a, b in edges:
        adjacent[a].add(b)
        adjacent[b].add(a)
    colors = [len(row) for row in adjacent]
    while True:
        labels = [(colors[i], tuple(sorted(colors[j] for j in row)))
                  for i, row in enumerate(adjacent)]
        numbers = {key: j for j, key in enumerate(sorted(set(labels)))}
        refined = [numbers[x] for x in labels]
        if len(set(colors)) == len(numbers):
            break
        colors = refined
    groups = defaultdict(list)
    for i, c in enumerate(refined):
        groups[c].append(i)
    best = None
    for parts in product(*(permutations(groups[i]) for i in sorted(groups))):
        order = tuple(chain.from_iterable(parts))
        code = sum(1 << (i*n+j) for i in range(n) for j in range(i)
                   if order[i] in adjacent[order[j]])
        if best is None or code < best:
            best = code
    return best


def graphs(limit):
    # A leaf of a spanning tree can be deleted while preserving connectivity.
    previous = {0: []}
    for n in range(2, limit+1):
        result = {}
        for edges in previous.values():
            for size in range(1, min(n-1, n+2-len(edges))+1):
                for selected in combinations(range(n-1), size):
                    new = edges + [(v, n-1) for v in selected]
                    result[canonical(n, new)] = new
        for edges in result.values():
            yield n, edges
        previous = result


def exact(n, edges):
    full = (1 << n)-1
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    pairs = [(1 << a) | (1 << b) for a, b in edges]
    independent = {s for s in range(full+1) if all(s & e != e for e in pairs)}
    alpha = max(s.bit_count() for s in independent)
    triples = [((1 << a) | (1 << b), 1 << c)
               for b, row in enumerate(adj) for a, c in permutations(row, 2)]

    @cache
    def close(s):
        out = {s}
        for take, put in triples:
            if s & take == take and not s & put:
                out.update(close(s ^ take ^ put))
        return frozenset(out)

    for x, neighbors in enumerate(adj):
        bit = 1 << x
        t = alpha - max(s.bit_count() for s in independent if not s & bit)
        prefixes = {"": close(full)}
        fields = []
        for w in WORDS:
            if w:
                step = w[-1]
                nxt = set()
                for s in prefixes[w[:-1]]:
                    if step == "C":
                        if not s & bit:
                            nxt.update(close(s | bit))
                    elif s & bit:
                        if step == "D":
                            nxt.update(close(s ^ bit))
                        else:
                            for a in neighbors:
                                if bool(s & (1 << a)) == (step == "U"):
                                    nxt.update(close(s ^ bit ^ (1 << a)))
                prefixes[w] = nxt
            ends = independent & prefixes[w]
            for empty in (False, True):
                fields.append(max((n+5*(s.bit_count()-alpha) for s in ends
                                   if not (empty and s & bit)), default=MISSING))
        for i, j in PAIRS:
            fields.append(MISSING if MISSING in (fields[i], fields[j]) else fields[i]+fields[j])
        yield t, fields


def check(lines):
    assert list(map(int, next(lines).split())) == [3, 17, 40, MISSING]
    for count in (487, 222, 8969):
        assert int(next(lines)) == count
        for _ in range(count):
            next(lines)
    size = int(next(lines))
    assert size == 11657
    rows = [tuple(map(int, next(lines).split())) for _ in range(size)]
    assert all(len(r) == 41 for r in rows)
    assert not any(line.strip() for line in lines)

    @cache
    def allowed(column, threshold):
        return sum(1 << i for i, r in enumerate(rows) if r[column] <= threshold)

    mandatory = allowed(0, 1) ^ allowed(0, 0)
    graphs_per_rank, roots = Counter(), Counter()
    for n, edges in graphs(7):
        rank = len(edges)-n+1
        assert 0 <= rank <= 3
        graphs_per_rank[rank] += 1
        for t, values in exact(n, edges):
            possible = mandatory if t else allowed(0, 0)
            for j, score in enumerate(values, 1):
                possible &= allowed(j, score)
            assert possible, (n, edges, t, values)
            roots[rank] += 1
    print("graphs", sorted(graphs_per_rank.items()))
    print("roots", sorted(roots.items()), "fields", 40*roots.total())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(iter(sys.stdin))
