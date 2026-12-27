"""Rank prescribed in SharedSquare.md. Check the graph with ALL optional edges."""
from collections import Counter
from functools import cache

from check_example import jumps, successors, terminal_counts
from check_odd_cycle import expand, transitions

# A B X Y Z b1 b2 p1 p2 p3 p4 p5 W u1 u2 u3
# W = z_{2t-2}. The u group consists of z_{2t-1} and the former leaves at Z.
FIXED = 16
EDGES = [(0, 2), (2, 3), (3, 1), (0, 1), (1, 4), (1, 5), (1, 6), (0, 7),
         (7, 8), (8, 9), (9, 10), (10, 11), (8, 11)]
EDGES += [(j, i) for j in (4, 12) for i in (13, 14, 15)]


@cache
def paths(n):
    chain = [0, *range(FIXED, n), 12]
    return jumps(EDGES + list(zip(chain, chain[1:])))


def starts():
    for pair in ({1, 2}, {1, 3}, {3, 5}):
        pegs = pair | {0, 4, 8, 10, 12}
        yield "".join(str(int(i in pegs)) for i in range(FIXED)) + "*0"


def normalize(word):
    s = list(word)
    for i, j in [(5, 7), (13, 16)]:
        assert "0" in s[i:j]
        s[i:j] = sorted(s[i:j], reverse=True)
    return "".join(s)


def after(word):
    return {normalize(w) for w in transitions(word, fixed_size=FIXED, graph_paths=paths)}


def closure():
    todo = set(starts())
    seen = set()
    while todo:
        s = todo.pop()
        assert s.count("1") >= 2
        seen.add(s)
        todo.update(after(s) - seen)
    assert all(after(s) <= seen for s in seen)
    print("closed", len(seen), sorted(Counter(s.count("1") for s in seen).items()))
    assert len(seen) == 749
    return seen


def direct(states, t, r, s):
    # A second labelling, as in the construction with the long outer cycle.
    k = 2*t+4
    n = k+5+r+s
    edges = [(i, i+1) for i in range(k-1)] + [(1, k-2), (1, k), (k+1, k+4)]
    edges += [(i, i+1) for i in range(k, k+4)]
    leaves = set(range(k+5, k+5+r))
    extra = set(range(k+5+r, n))
    edges += [(k-2, i) for i in leaves]
    edges += [(v, i) for v in (k-3, k-5) for i in extra]
    whole = edges + [(0, k-1)]
    large = jumps(whole)
    order = [1, k-2, 0, k-1, k-3, None, None, *range(k, k+5),
             k-5, None, None, None, *range(2, k-5)]
    length = 2*t-3
    words = {w[:FIXED] + suffix for w in states for suffix in expand(w[FIXED:], length)}
    group = extra | {k-4}
    start = frozenset([1, k-2, k+1, k+3, *range(3, k-2, 2)])
    todo = {start | {0}, start | {k-1}}
    if r == 1:
        todo.add((start-{k-2}) | {k-1, k+5})
    seen = set()
    while todo:
        p = todo.pop()
        assert len(p) >= 2
        stored = [str(int(i in p)) for i in order]
        assert len(p & group) <= 2 and len(p & leaves) <= 1
        stored[5] = str(int(bool(p & leaves)))
        for j in range(len(p & group)):
            stored[13+j] = "1"
        assert "".join(stored) in words
        seen.add(p)
        todo.update(successors(large, p) - seen)
    print("direct", t, r, s, len(seen))
    if n <= 17:
        initial = [frozenset(range(n)) - {i} for i in range(n)]
        for graph, expected in [(edges, n-t-4), (whole, n-t-6)]:
            assert max(terminal_counts(jumps(graph), initial)) == expected
        print("forward", n, len(whole)-n+1, n-t-6, n-t-4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    closed = closure()
    for args in [(2, 1, 1), (2, 1, 3), (3, 1, 1), (4, 3, 5), (7, 1, 9)]:
        direct(closed, *args)
