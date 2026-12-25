"""Local checks for the two-loss classification, independent of board density."""

from itertools import combinations, permutations, product

from check_inserted_upper import C, T


def all_edges(edges):
    edges = tuple(edges)
    for mask in range(1 << len(edges)):
        yield [e for i, e in enumerate(edges) if (mask >> i) & 1]


def jumps(parts, weights):
    adj = {x: set() for x in weights}
    for x, y in parts:
        adj[x].add(y)
        adj[y].add(x)
    for mid in adj:
        for src, dst in permutations(adj[mid], 2):
            assert weights[dst] <= weights[src] + weights[mid], (
                parts, src, mid, dst, weights
            )


def tail_weights():
    # p and y contact the outside. p is active, y may be passive.
    q = (1, 2, 3)
    count = third = 0
    for active, linked in product((False, True), repeat=2):
        low = [("a", "b"), ("b", "v"), ("v", "p")]
        if active:
            low.append(("v", "y"))
        if linked:
            low.append(("p", "y"))
        for external in all_edges(combinations(q, 2)):
            for left in all_edges(q):
                for right in all_edges(q):
                    if not left or not right:
                        continue
                    edges = (low + external + [("p", x) for x in left]
                             + [("y", x) for x in right])
                    # Cut at v and add a direct connection there.
                    w = dict(a=8, b=5, v=3, p=2, y=2 if active else 1)
                    w.update({x: 1 for x in q})
                    jumps(edges, w)
                    for x in q:
                        jumps(edges + [("v", x)], {**w, x: 2})
                    u = set(left) | (set(right) if active else set())
                    w = dict(a=13, b=8, v=5, p=3, y=3 if active else 2)
                    w.update({x: 1 + (x in u) for x in q})
                    jumps(edges, w)
                    count += 1
                    if len(u) == 1:
                        w = dict(a=21, b=13, v=8, p=5, y=5 if active else 3)
                        for x in q:
                            touches = (x in right or any(
                                x in edge and u.intersection(edge)
                                for edge in external))
                            w[x] = 3 if x in u else 1 + touches
                        jumps(edges, w)
                        third += 1
    print("two contacts", count, "third weight", third)


def middle_weights():
    count = 0
    for length in range(12, 33):
        path = [(i, i + 1) for i in range(1, length)]
        for i in range(5, length + 1):
            for rest in all_edges(range(i + 1, min(length, i + 2) + 1)):
                extra = [("y", s) for s in [i] + rest]
                w = {length - 1: 3, length: 2, "q": 1}
                for j in range(length - 2, 0, -1):
                    w[j] = w[j + 1] + w[j + 2]
                w["y"] = w[i + 1] if i < length else 1
                jumps(path + extra + [(length, "q")], w)
                jumps(path + extra + [(length, "q"), (length - 1, "q")],
                      {**w, "q": 2})
                count += 1
    print("middle weights", count)


def distance(edges):
    depth = {"q": 0}
    pending = set(depth)
    while pending:
        adj = set()
        for a, b in edges:
            for x, y in ((a, b), (b, a)):
                if x in pending and y not in depth:
                    depth[y] = 1 + depth[x]
                    adj.add(y)
        pending = adj
    return depth


def shorten():
    # Contract all high vertices. Keep the low head, path and exceptional y.
    length = 29
    n = 0
    for head in (C, T):
        node = lambda i: ("t", i) if i else 0
        low = head + [(node(i), node(i + 1)) for i in range(length)]
        p, v = node(length), node(length - 1)
        extras = []
        for i in range(13, 22):
            for rest in all_edges(range(i + 1, i + 3)):
                extras.append([("y", node(j)) for j in [i] + rest])
        for tail in all_edges([("y", v), ("y", p)]):
            extras.append(tail + [("y", "q")])
        for extra in extras:
            h = low + [(p, "q")] + extra
            total = len({x for edge in h for x in edge})
            for j in (length - 2, length - 3, length - 4):
                for cut in h:
                    d = distance([e for e in h if e != cut] + [(node(j), "q")])
                    if len(d) < total:
                        continue
                    # The fixed early path layers must contain just one point,
                    # with at least two excess vertices on the shallow side.
                    for k in range(4, 10):
                        depth = d[node(k)]
                        assert sum(x == depth for x in d.values()) == 1
                        assert sum(x < depth for x in d.values()) - depth >= 2
                    n += 1
    print("shortened paths", n)


def check_prices():
    a, b = 0, 1
    fib = [a, b]
    for _ in range(110):
        fib.append(sum(fib[-2:]))
    count = 0
    for wood in (True, False):
        f, s = (0, 2) if wood else (1, 0)
        for length in range(1, 101):
            f, s = f + s - (length % 2), f
            c, d = 2 * f + s, 3 * f + 2 * s
            if wood:
                assert c == fib[length] + 2 - (length % 2)
                assert d == fib[length + 1] + 3 - (length % 2)
            else:
                assert (c, d) == ((1, 2) if length % 2 else (2, 3))
            count += 1
    for j in range(11, 100):
        z = fib[j]
        assert 1495 * (z + 2 * (fib[j-4] - fib[j-5])) > 1000 * fib[j+1]
    print("even targets", count, "four-path inequalities", 89)


if __name__ == "__main__":
    tail_weights()
    middle_weights()
    shorten()
    check_prices()
