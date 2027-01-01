"""Three.md. Exact examples and an independent check of the two arm estimates."""
from functools import cache
from itertools import product

from check_leaf import bits, solve


def positions(n, edges):
    adj = {1 << i: 0 for i in range(n)}
    for a, b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b
        adj[1 << a] |= 1 << b
        adj[1 << b] |= 1 << a
    return adj


def example(n, edges, expected):
    adj = positions(n, edges)
    a, t, _, f, m, d = solve(adj, (1 << n) - 1, 1, True)
    assert (d, n - 4 * d) == expected
    print("example", n, a, t, f, m, d, n - 4 * d)


def scores(adj, board, root, white, pairs):
    # In the white score stop as soon as no pair is doubly occupied.
    # Also allow further moves. For the other score insist on independence.
    @cache
    def visit(s):
        actual = -1
        partial = -1 if any(s & p == p for p in pairs) else (s & white).bit_count()
        stable = True
        for b in bits(s):
            for a in bits(adj[b] & s):
                stable = False
                for c in bits(adj[b] & board & ~s):
                    g, w = visit(s ^ a ^ b ^ c)
                    actual, partial = max(actual, g), max(partial, w)
        if stable:
            actual = s.bit_count()
        return actual, partial

    f, u = visit(board ^ root)
    choices = [visit(board ^ root ^ w) for w in bits(adj[root] & board)]
    m, v = map(max, zip(*choices))
    assert min(f, u, m, v) >= 0
    return f, m, u, v


def variants(start, size):
    # A path of length 2*size or, for size two, a star with both edges subdivided.
    vertices = list(range(start, start + 2 * size + 1))
    black = vertices[1::2]
    white = vertices[::2]
    edges = list(zip(vertices, vertices[1:]))
    for root in white[:2 if size == 2 else 1]:
        pairs = [sum(1 << k for k in (b, b + (1 if b > root else -1))) for b in black]
        extra = [(w, b) for w in white for b in black if abs(w - b) > 1]
        if size == 2:
            extra.append(tuple(black))
        board = sum(1 << k for k in vertices)
        whites = sum(1 << k for k in white)
        for mask in range(1 << len(extra)):
            chosen = edges + [e for i, e in enumerate(extra) if (mask >> i) & 1]
            yield chosen, root, black, (board, 1 << root, whites, pairs)


def compare(a, b):
    n = 6 + 2 * (a + b)
    total = tested = exact = 0
    for ea, u, sa, pa in variants(4, a):
        for eb, v, sb, pb in variants(5 + 2 * a, b):
            base = [(0, 1), (1, 2), (2, 3), (3, u), (3, v)] + ea + eb
            adj = positions(n, base)
            f1, m1, d1, u1 = scores(adj, *pa)
            f2, m2, d2, u2 = scores(adj, *pb)
            assert d1 + u1 >= a + 1 and d2 + u2 >= b + 1
            outputs = (m1 + d2, f1 + u2, m2 + d1, f2 + u1)
            between = list(product(sa, sb))
            total += 1
            for mask in range(1 << len(between)):
                edges = base + [e for i, e in enumerate(between) if (mask >> i) & 1]
                adj = positions(n, edges)
                _, m, _, _ = scores(adj, (1 << n) - 1, 1, 0, [])
                assert m >= 1 + max(outputs)
                tested += 1
                exact += m == 1 + max(outputs)
    print("arms", a, b, total, tested, exact)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    small = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 1)]
    example(6, small + [(1, 5)], (1, 2))
    tree = [(0, 1)]
    for i in (2, 5, 8):
        tree.extend([(1, i), (i, i + 1), (i + 1, i + 2)])
    example(11, tree, (2, 3))
    double = [(0, 1), (1, 2), (1, 3), (3, 4)]
    for i in (5, 10):
        double.extend((a + i, b + i) for a, b in small)
        double.append((4, i))
    example(15, double, (3, 3))
    for sizes in ((1, 1), (1, 2), (2, 2)):
        compare(*sizes)
