"""Exact occupation of a pendant path, including terminal states (Python 3.12)."""

from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("run without -O to enable the assertions")


def search(n, edges, near, r, initial):
    """Enumerate legal jumps only. Keep the best spare count for each path mask."""
    adj = [set() for _ in range(n + r + 1)]
    arm = [(n + i, n + i + 1) for i in range(r)]
    links = [(v, n) for v in range(n) if near >> v & 1]
    for x, y in edges + arm + links:
        adj[x].add(y)
        adj[y].add(x)
    reached, terminal = {}, {}
    seen = {initial}
    todo = [initial]
    while todo:
        p = todo.pop()
        path = p >> n
        spare = (p & ((1 << n) - 1)).bit_count()
        reached[path] = max(spare, reached.get(path, -1))
        stuck = True
        for y, neighbours in enumerate(adj):
            if not p >> y & 1:
                continue
            for x in neighbours:
                if not p >> x & 1:
                    continue
                for z in neighbours:
                    if p >> z & 1:
                        continue
                    stuck = False
                    q = p ^ (1 << x) ^ (1 << y) ^ (1 << z)
                    if q not in seen:
                        seen.add(q)
                        todo.append(q)
        if stuck:
            terminal[path] = max(spare, terminal.get(path, -1))
    return reached, terminal


def matching(edges, occupied):
    for k in range(occupied.bit_count() // 2, 0, -1):
        for chosen in combinations(edges, k):
            used = {v for e in chosen for v in e if occupied >> v & 1}
            if len(used) == 2 * k:
                return k
    return 0


def demands(r):
    fib = [0, 1]
    for _ in range(r):
        fib.append(fib[-1] + fib[-2])
    for t in range(1, 1 << (r + 1)):
        levels = [i for i in range(r + 1) if t >> i & 1]
        yield t, sum(fib[i + 1] for i in levels), sum(fib[i] for i in levels)


def check(n, edges, near, r, positions, counts, b=None):
    full = (1 << n) - 1
    cone = near == full
    clique = len(edges) == n * (n - 1) // 2
    if b is not None:
        assert b > 0 and near.bit_count() >= 2 * b
        sets = list(map(set, combinations(range(n), b)))
        assert all(any((u in x and v in y) or (u in y and v in x) for u, v in edges)
                   for x in sets for y in sets)
    counts["boards"] += 1
    targets = list(demands(r))
    for initial in positions:
        counts["starts"] += 1
        reached, terminal = search(n, edges, near, r, initial)
        occ = initial & full
        port = initial >> n
        assert port in (0, 1)
        a, total = (occ & near).bit_count(), occ.bit_count()
        pairs = matching(edges, occ)
        for t, raw, s in targets:
            counts["tests"] += 1
            p = raw - port
            d = total - 2 * p - s
            e = total + a - 3 * p - 2 * s
            best = reached.get(t, -1)
            last = terminal.get(t, -1)
            end = not (t & 1 or t & (t >> 1))
            witness = (n, edges, near, r, initial, t)
            if best >= 0:
                assert best <= min(d, e) and pairs >= p, witness
            if clique:
                assert best == max(-1, min(d, e)), witness
                if end:
                    assert last == min(1, best), witness
            if cone:
                assert best == (d if d >= 0 and pairs >= p else -1), witness
                if end:
                    assert (last >= 0) == (best >= 0), witness
            if b is not None and d >= 3 * b and e >= 4 * b:
                counts["sufficient"] += 1
                assert best >= min(d - 3 * b, e - 4 * b), witness
                if end and occ == full and port:
                    counts["terminal sufficient"] += 1
                    assert last >= 0, witness


def examples():
    # On x--c--2--3--4 with only the tip empty, reaching it leaves c, x.
    reached, terminal = search(1, [], 1, 3, 15)
    assert reached == {7: 1, 9: 1, 10: 0} and terminal == {10: 0}
    # With x and the tip empty, the only way to hit 4 leaves c occupied.
    reached, terminal = search(1, [], 1, 3, 14)
    assert {t for t in reached if t & 8} == {9} and 9 in terminal
    # A prescribed occupied port can prevent termination.
    reached, terminal = search(1, [], 1, 1, 3)
    assert 1 in reached and 1 not in terminal
    # The empty target would ask for the last peg to disappear.
    reached, _ = search(1, [], 1, 1, 2)
    assert 0 not in reached


if __name__ == "__main__":
    counts = Counter()
    for n in range(1, 5):
        possible = list(combinations(range(n), 2))
        full = (1 << n) - 1
        for g in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if g >> i & 1]
            for near in range(1, full + 1):
                if g + 1 == 1 << len(possible) or near == full:
                    for r in range(5):
                        check(n, edges, near, r, range(1 << (n + 1)), counts)
    assert counts == {"boards": 485, "starts": 13780, "tests": 157092}
    print("PortClique or Cone:", dict(counts))
    # Both margins vanish at a = 6, n = 9 for the simultaneous goal {2, 4}.
    counts = Counter()
    for n in (9, 10):
        edges = list(combinations(range(n), 2))
        for a in range(4, 8):
            check(n, edges, (1 << a) - 1, 3, [(1 << (n + 1)) - 1], counts)
    print("Two separated targets:", dict(counts))
    # A connected near clique and a separate edge, both touching the port.
    # The extra missing adjacency at the port keeps this example out of Cone.
    counts = Counter()
    n = 11
    edges = list(combinations(range(n - 2), 2)) + [(n - 2, n - 1)]
    check(n, edges, (1 << (n - 1)) - 1, 2, [(1 << (n + 1)) - 1], counts, b=3)
    assert counts["terminal sufficient"] == 1 and counts["sufficient"] == 2
    print("Supply:", dict(counts))
    examples()
    print("Boundary examples: OK")
