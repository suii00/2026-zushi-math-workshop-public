"""A square sharing one edge with any even cycle of length at least six."""

from collections import Counter
from functools import cache
from itertools import combinations

from check_example import jumps, successors, terminal_counts
from check_odd_cycle import expand, transitions

# Fixed positions A B X Y Z b1 b2 z1 z2 p1 p2 p3 p4 p5.
# The two bits at each leaf group are kept in decreasing order.
FIXED = 14
EDGES = [(0, 2), (2, 3), (3, 1), (1, 4), (0, 1),
         (1, 5), (1, 6), (4, 7), (4, 8),
         (0, 9), (9, 10), (10, 11), (11, 12), (12, 13)]


def starts():
    for pair in ({1, 2}, {1, 3}, {3, 5}):
        start = pair | {0, 4, 10, 12}
        yield "".join(str(int(v in start)) for v in range(FIXED)) + "01*0"


@cache
def paths(n):
    chain = [0, *range(FIXED, n), 4]
    return jumps(EDGES + list(zip(chain, chain[1:])))


def canonical(word):
    row = list(word)
    for a in (5, 7):
        assert row[a:a+2] != ["1", "1"]
        if row[a+1] == "1":
            row[a:a+2] = "10"
    return "".join(row)


def next_words(word):
    return {canonical(w) for w in transitions(word, fixed_size=FIXED, graph_paths=paths)}


def closure():
    todo = set(starts())
    seen = set()
    while todo:
        w = todo.pop()
        assert w.count("1") >= 2
        seen.add(w)
        todo.update(next_words(w) - seen)
    assert all(next_words(w) <= seen for w in seen)
    print("closure", len(seen), sorted(Counter(w.count("1") for w in seen).items()))
    assert len(seen) == 534
    return seen


def concrete(states, length):
    return {frozenset(i for i, ch in enumerate(s[:FIXED] + tail) if ch == "1")
            for s in states for tail in expand(s[FIXED:], length)}


def verify(states, t, r, s):
    # Independent numbering. Cycle 0,...,k-1, chord 1--(k-2), five-point
    # path and leaves at k-2 and k-3. Represent all leaves, without symmetry.
    k = 2*t + 4
    n = k + 5 + r + s
    edges = [(i, i+1) for i in range(k-1)] + [(1, k-2), (1, k)]
    edges += [(i, i+1) for i in range(k, k+4)]
    leaves_b = set(range(k+5, k+5+r))
    leaves_z = set(range(k+5+r, n))
    edges += [(k-2, i) for i in leaves_b] + [(k-3, i) for i in leaves_z]
    marked = (0, k-1)
    whole = edges + [marked]
    paths_g = jumps(whole)
    order = [1, k-2, 0, k-1, k-3, None, None, None, None, *range(k, k+5), *range(2, k-3)]

    def encode(p):
        assert len(p & leaves_b) <= 1 and len(p & leaves_z) <= 1
        out = {i for i, v in enumerate(order) if v in p}
        if p & leaves_b:
            out.add(5)
        if p & leaves_z:
            out.add(7)
        return frozenset(out)

    covers = {p for p in map(frozenset, combinations(range(n), t+5))
              if all(a in p or b in p for a, b in whole)}
    assert len(covers) == 2 + (r == 1)
    assert {encode(p) for p in covers} <= concrete(starts(), 2*t-1)
    allowed = concrete(states, 2*t-1)
    todo = set(covers)
    seen = set()
    while todo:
        p = todo.pop()
        assert len(p) >= 2 and encode(p) in allowed
        seen.add(p)
        todo.update(successors(paths_g, p) - seen)
    print("check", t, r, s, len(covers), len(seen))

    # Check the maximum attainable terminal sizes in the original direction.
    if n <= 17:
        initial = [frozenset(range(n)) - {i} for i in range(n)]
        for graph, expected in [(edges, n-t-4), (whole, n-t-6)]:
            assert max(terminal_counts(jumps(graph), initial)) == expected
        print("forward", n, n-t-6, n-t-4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    closed = closure()
    for length, b, z in [(2, 1, 1), (2, 2, 2), (3, 1, 1), (4, 1, 1), (4, 3, 2)]:
        verify(closed, length, b, z)
