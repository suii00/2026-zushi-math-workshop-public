"""Independent small-state and construction checks for CactusRank.md and CactusParity.md."""
from collections import Counter

from check_cactus_all_small import presentations
from check_tree_extremal import seeds
from check_block_cost import check
from check_unicyclic_small import solve_component


def maximum_bound(n, a):
    return min(n//5, (6*n+2*a-1)//31)


def witness(n, a):
    """Return k,r,s,q,t. If a parity issue remains, use k one below the upper bound."""
    k = maximum_bound(n, a)
    if 5*k == n and k % 2 == 0:
        k -= 1
    if k == 0:
        return 0, 0, 0, 0, 0
    if 5*k == n:
        return k, 0, (k+1)//2, 0, 0
    s = min(a, (k-1)//2)
    r = (k-2*s)//6+1
    return k, r, s, 6*r+2*s-1-k, n-5*k-r


def parameters():
    counts = Counter()
    for n in range(1, 501):
        for a in range(n+1):
            k, r, s, q, t = witness(n, a)
            gap = maximum_bound(n, a)-k
            assert gap == int(n % 10 == 0 and a > n//10)
            counts[gap] += 1
            if k == 0:
                continue
            assert r+s >= 1 and 0 <= s <= a and 0 <= t <= 5
            assert 0 <= q <= min(4*r, 5)
            assert n == 31*r+10*s-5-5*q+t
            alpha = 19*r+6*s-3-3*q+t
            coefficient = 26*r+8*s-3-4*q+2*t
            assert k == alpha-(coefficient-1)//2 == 6*r+2*s-1-q
    print("parameter checks, exact and gap one", counts[0], counts[1])


def parity():
    """Compare the formula with the bounds and the two constructions."""
    counts = Counter()
    for n in range(1, 501):
        for a in range(n+1):
            cap = maximum_bound(n, a)
            candidate = cap-int(n % 10 == 0 and a > n//10 and (n < 50 or a < n//10+3))
            upper = min(cap, (10*n+2*a-(1 if n % 2 else 5))//51)
            if n in (10, 20, 30, 40):
                upper = min(upper, n//5-1)
            lower = witness(n, a)[0]
            if n % 10 == 0 and n >= 50:
                # Eight odd orders for the subtrees, measured in units of five.
                arms = [1]*7+[n//5-9]
                assert 10+5*sum(arms) == n
                if sum((j+1)//2 for j in arms) <= a:
                    lower = 2+sum(arms)
            assert lower == candidate == upper
            counts[cap-candidate] += 1
    print("parity checks, cap and cap minus one", counts[0], counts[1])


def small():
    count = tight = 0
    for n in range(1, 10):
        best = [-n]*(n+1)
        for edges in presentations(n):
            a = len(edges)-n+1
            d = solve_component(n, edges)[2]
            assert 31*d <= 6*n+2*a-1
            assert 51*d <= 10*n+2*a-(1 if n % 2 else 5)
            best[a] = max(best[a], d)
            tight += 31*d == 6*n+2*a-1
            count += 1
        for a in range(n+1):
            assert max(best[:a+1]) == maximum_bound(n, a)
    print("rooted presentations, equality in rank bound", count, tight)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    seeds()
    square = [(0, 1), (1, 2), (2, 3), (1, 4), (3, 4)]
    for kind in ("record", "game"):
        check("square", 5, square, 0, 0, None, 5, kind)
    parameters()
    small()
    parity()
