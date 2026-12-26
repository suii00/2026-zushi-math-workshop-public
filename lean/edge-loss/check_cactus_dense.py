"""Independent checks of the lower constructions and parameter ranges in CactusDense.md."""
from check_cactus_all_small import presentations
from check_unicyclic_small import solve_component


def maximum(n, a):
    assert 0 < a and 2*a < n <= 5*a
    if n-2*a == 1:
        return -1
    return min((n-2*a-1)//2, (n-a-int((n-a) % 8 == 0))//4)


def parameters(n, a):
    k = maximum(n, a)
    assert k > 0
    r = n-2*a
    p = min(k, r-2*k)
    s = k-p
    t = int(k % 2 == 0)
    extra = r-2*k-p
    chain = a-p-2*s-t
    assert p >= 1 and min(s, extra, chain) >= 0
    assert n == 5*p+6*s+2*t+extra+2*chain
    assert a == p+2*s+t+chain
    alpha = 3*p+4*s+t+extra+chain
    m = 3*k+t+chain
    assert m+alpha-n == k
    return k, p, extra, chain, alpha, m


def construct(n, a):
    """Use a chain of internal nodes; a triangle leaf if k is even."""
    k, p, extra, chain, alpha, m = parameters(n, a)
    edges = []
    nodes = 0
    indices = iter(range(n))

    def join(u, v):
        edges.append((u, v))

    def triangle(z):
        u, v = next(indices), next(indices)
        join(z, u)
        join(z, v)
        join(u, v)
        return v

    def block(count, parent):
        nonlocal nodes
        nodes += 1
        boundary = [next(indices) for _ in range(1+int(nodes > p))]
        y = next(indices)
        for x in boundary:
            join(x, y)
            if parent is not None:
                join(parent, x)
        if parent is None:
            for _ in range(extra):
                join(next(indices), y)
            for _ in range(chain):
                y = triangle(y)
        z = next(indices)
        for _ in range(2):
            v = next(indices)
            join(y, v)
            join(v, z)
        if count == 1:
            return
        if count % 2 == 0:
            triangle(z)
            block(count-1, z)
        else:
            block(1, z)
            block(count-2, z)

    block(k, None)
    assert next(indices, None) is None and len(edges) == n+a-1
    assert solve_component(n, edges)[:3] == (alpha, m, k)


def check():
    cases = built = 0
    for n in range(3, 501):
        for a in range((n+4)//5, (n-1)//2+1):
            k = maximum(n, a)
            cases += 1
            if n-2*a <= 2:
                assert k == n-2*a-2
            else:
                parameters(n, a)
                if n <= 15 or (n, a) == (17, 5):
                    construct(n, a)
                    built += 1
    print("parameters", cases, "constructed graphs solved", built)

    tested = 0
    for n in range(1, 10):
        best = {}
        for edges in presentations(n):
            a = len(edges)-n+1
            d = solve_component(n, edges)[2]
            assert 2*d < n-2*a
            assert 4*d <= n-a-int((n-a) % 8 == 0)
            best[a] = max(best.get(a, -n), d)
            tested += 1
        for a in range((n+4)//5, (n-1)//2+1):
            assert best[a] == maximum(n, a)
    print("rooted presentations", tested)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
