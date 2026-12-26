"""Independent arithmetic and small-board checks for CactusExact.md."""
from collections import Counter
from functools import cache

from check_cactus_all_small import presentations
from check_unicyclic_small import solve_component


def cap(n, a):
    h = min(n//5, (6*n+2*a-1)//31)
    return h-int(n % 10 == 0 and a > n//10 and (n < 50 or a < n//10+3))


def maximum(n, a):
    assert n > 5*a
    k = cap(n, a)
    return k-int(k > 0 and k % 2 == 0 and 3*n-2*a < 13*k+4)


def bound(n, a):
    k = min(n//5, (6*n+2*a-1)//31, (10*n+2*a-(5 if n % 2 == 0 else 1))//51)
    if n in (10, 20, 30, 40):
        k = min(k, n//5-1)
    if n > 1:
        v = 3*n-2*a
        k = min(k, v//13-int(v % 26 <= 3))
    return k


def witness(n, a, k):
    if k == 0:
        assert not a
        return "star"
    if 2*a < k:
        r = (k-2*a)//6+1
        q = 6*r+2*a-1-k
        t = n-5*k-r
        assert n == 31*r+10*a-5-5*q+t
        assert 0 <= t <= 5 and 0 <= q <= 4*r
        return "rank"
    if 5*k == n and k % 2 == 0:
        assert k >= 10 and k//2+3 <= a <= k-2
        return "four arms"
    if a > k:
        t = int(k % 2 == 0)
        chain, leaves = a-k-t, n-2*a-3*k
        assert min(chain, leaves) >= 0
        assert n == 5*k+2*t+2*chain+leaves
        return "chain"
    if k % 2:
        assert (k+1)//2 <= a <= k and n >= 5*k
        return "odd"
    if a < k:
        assert k//2 <= a <= k-1 and n >= 5*k+1
        return "eleven"
    assert a == k and n >= 5*k+2
    return "triangle"


def ten():
    """Classify all minimal words at y before the boundary is added."""
    edges = [(0, 1), (1, 2), (2, 3), (3, 0),
             (2, 4), (4, 5), (5, 6), (2, 7), (7, 8), (8, 9)]
    adj = [set() for _ in range(10)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    jumps = [(1 << i | 1 << j, 1 << k)
             for j in range(10) for i in adj[j] for k in adj[j] if i != k]

    @cache
    def words(s, budget):
        out = set()
        if not any(s >> i & s >> j & 1 for i, j in edges):
            out.add("")
        if s & 1 == 0:
            out.update("C"+w for w in words(s ^ 1, budget))
        if not budget:
            return out
        if s & 1:
            out.update("D"+w for w in words(s ^ 1, budget-1))
            for j in adj[0]:
                letter = "U" if s >> j & 1 else "L"
                out.update(letter+w for w in words(s ^ 1 ^ (1 << j), budget-1))
        for a, b in jumps:
            if s & (a | b) == a:
                out.update(words(s ^ a ^ b, budget-1))
        return out

    assert not words(1023, 4)
    opt = words(1023, 5)
    assert opt == {"U"}
    assert solve_component(10, edges)[:2] == (6, 5)
    print("ten vertex words", sorted(opt))
    full = [(0, 1)]+[(i+1, j+1) for i, j in edges]
    assert solve_component(11, full)[:3] == (7, 6, 2)


def swap_example():
    edges = [(0, 1), (3, 5), (3, 6), (8, 10),
             (1, 2), (2, 3), (3, 4), (4, 1),
             (6, 7), (7, 8), (8, 9), (9, 6)]
    adjacent = set(edges) | {(j, i) for i, j in edges}
    occupied = set(range(1, 11))  # after D at the root
    for a, b, c in [(2, 1, 0), (6, 3, 2), (8, 7, 6), (9, 6, 7)]:
        assert (a, b) in adjacent and (b, c) in adjacent
        assert {a, b} <= occupied and c not in occupied
        occupied -= {a, b}
        occupied.add(c)
    assert all(i not in occupied or j not in occupied for i, j in edges)
    assert solve_component(11, edges)[:3] == (7, 5, 1)


def check():
    cases = Counter()
    gaps = 0
    for n in range(1, 501):
        for a in range((n-1)//5+1):
            k = maximum(n, a)
            assert k == bound(n, a)
            cases[witness(n, a, k)] += 1
            gap = ((a >= 2 and a % 2 == 0 and n == 5*a+1)
                   or (a >= 9 and a % 2 == 1 and n == 5*(a+1)))
            assert k == cap(n, a)-gap
            gaps += gap
    print("parameters", sum(cases.values()), dict(cases), "gaps", gaps)
    count = 0
    for n in range(1, 10):
        best = {}
        for edges in presentations(n):
            a = len(edges)-n+1
            d = solve_component(n, edges)[2]
            if n > 1 and d % 2 == 0:
                assert 13*d+4 <= 3*n-2*a
            best[a] = max(best.get(a, -n), d)
            count += 1
        for a in range((n-1)//5+1):
            assert best[a] == maximum(n, a)
    print("rooted presentations", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    ten()
    swap_example()
    check()
