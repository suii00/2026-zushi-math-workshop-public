"""Component.md. Direct play on connected graphs through eight vertices."""
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_rank_three_small import canonical


def extend(n, old):
    # Delete a leaf of a spanning tree for the reverse construction.
    new = {}
    for edges in old:
        for size in range(1, n):
            for subset in combinations(range(n - 1), size):
                graph = edges + [(v, n - 1) for v in subset]
                new[canonical(n, graph)] = graph
    return new.values()


def inspect(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    def neighbors(s):
        return set().union(*(adj[v] for v in s))

    def components(rest):
        while rest:
            part = frozenset([min(rest)])
            while extra := (neighbors(part) & rest) - part:
                part = part | extra
            yield part
            rest = rest - part

    @cache
    def profile(board):
        independent = {}
        for k in range(len(board) + 1):
            for subset in combinations(board, k):
                s = frozenset(subset)
                near = neighbors(s) & board
                if not s & near:
                    independent[s] = k - len(near)
        alpha, gap = max(map(len, independent)), max(independent.values())
        t = frozenset.intersection(*(s for s, d in independent.items() if d == gap))

        @cache
        def after(s):
            if s in independent:
                return len(s)
            return max(after((s - {a, b}) | {c}) for b in s
                       for a in adj[b] & s for c in (adj[b] & board) - s)

        def difference(x):
            f = after(board - {x})
            m = max(after(board - {x, y}) for y in adj[x] & board)
            return 2 * alpha - 1 - f - m - (len(board) - alpha)

        return t, neighbors(t) & board, difference

    full = frozenset(range(n))
    t, s, diff = profile(full)
    for k in components(t | s):
        for c in components(full - k):
            tc, sc, local = profile(c)
            assert (tc, sc) == (t & c, s & c) and len(c) >= 2
            for x in t & k:
                for v in c & neighbors(k):
                    assert v not in tc | sc and diff(x) <= local(v)
                    yield diff(x) == local(v)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    graphs = [[]]
    for n in range(2, 9):
        graphs = extend(n, graphs)
        cases = [same for edges in graphs for same in inspect(n, edges)]
        print(n, len(graphs), len(cases), sum(cases))
