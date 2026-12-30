"""Small checks of the consequences of the vertex-cut formula."""
from itertools import combinations


def components(adj, remaining):
    while remaining:
        part = remaining & -remaining
        frontier = part
        while frontier:
            v = frontier & -frontier
            frontier ^= v
            new = adj[v.bit_length() - 1] & remaining & ~part
            part |= new
            frontier |= new
        remaining ^= part
        yield part


def half(x):
    return (x + 1) // 2


def price(n, edges):
    assert 1 <= n <= 13
    adj = [0] * n
    for i, j in edges:
        assert 0 <= i < j < n
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    sets = range(1 << n)
    full = (1 << n) - 1
    alpha = [0] * (1 << n)
    for mask in range(1, 1 << n):
        i = mask.bit_length() - 1
        rest = mask ^ (1 << i)
        alpha[mask] = max(alpha[rest], 1 + alpha[rest & ~adj[i]])
    covers = [full ^ s for s in sets if alpha[s] == s.bit_count()]
    parts = [tuple(components(adj, full ^ x)) for x in sets]
    lower = max(sum(half(c.bit_count() - alpha[c]) for c in parts[x])
                - x.bit_count() for x in sets)
    rho = n
    for h in covers:
        if half(h.bit_count()) >= rho:
            continue
        d = 0
        for x in sets:
            d = max(d, sum(half((c & h).bit_count()) for c in parts[x])
                    - x.bit_count())
            if d >= rho:
                break
        rho = min(d, rho)
    assert lower <= rho
    if len(parts[0]) == 1:
        k = min((x.bit_count() for x in sets if len(parts[x]) > 1),
                default=n - 1)
        d = min(v.bit_count() for v in adj)
        bound = 4 * d + 5 if d % 2 else min(4 * d + 9, 5 * d + 1)
        small = d >= 1 and n < bound
        if alpha[full] <= 2 * k + 2 or small:
            assert rho == half(n - alpha[full])
    odd = sum(c.bit_count() % 2 for c in parts[0])
    tight = (odd <= 1 and
             all(alpha[c] <= 1 + c.bit_count() % 2 for c in parts[0]))
    assert (rho == n // 2) == tight
    return rho, lower, alpha[full]


def family(k, t, m, g):
    assert 0 <= t < k and g % 2 == 1 and g * m >= k
    edges = [(i, j) for i in range(k) for j in range(k, k + t)]
    n = k + t
    for _ in range(m):
        edges.extend(combinations(range(n, n + g + 1), 2))
        edges.extend((i, j) for i in range(k) for j in range(n, n + g))
        n += g + 1
    a = half(m * g + t)
    b = half(m * g + k)
    c = m * half(g) - k
    result = price(n, edges)
    assert result == (min(max(a, c + t), max(b, c)), max(a, c), k + m)
    print("family", k, t, m, g, *result)


def joined(n, edges):
    copies = edges + [(n + i, n + j) for i, j in edges]
    joined_edges = copies + [(i, j) for j in range(2 * n, 4 * n)
                              for i in range(j)]
    rho, _, _ = price(4 * n, joined_edges)
    return 2 * n - rho


def check():
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        count = 1 << len(pairs)
        for mask in range(count):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            _, _, alpha = price(n, edges)
            if n <= 3:
                assert joined(n, edges) == alpha
        print("graphs", n, count)
    for parameters in [(1, 0, 4, 1), (2, 1, 2, 3), (2, 1, 5, 1),
                       (3, 1, 4, 1), (2, 0, 2, 3)]:
        family(*parameters)
    edges = [(0, j) for j in range(1, 11)]
    edges += [(j, j + 1) for j in range(1, 11, 2)]
    result = price(11, edges)
    assert result == (4, 4, 5)
    print("triangles", *result)


if __name__ == "__main__":
    check()
