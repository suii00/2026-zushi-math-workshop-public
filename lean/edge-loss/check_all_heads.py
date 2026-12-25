"""Check canonical recovery, symmetry factors, and the exponent indices."""

from itertools import combinations, permutations, product
from math import log2, sqrt


def connect(adj, i, j):
    adj[i].add(j)
    adj[j].add(i)


def connected(adj):
    reach = {0}
    for _ in adj:
        reach.update(set().union(*(adj[i] for i in reach)))
    return len(reach) == len(adj)


def automorphisms(adj, rooted=False):
    # Refine by multiset of neighbor colors, then try all permutations
    # inside the surviving classes. No knowledge of the path is used.
    colors = [int(rooted and i == 0) for i in range(len(adj))]
    while True:
        types = [(colors[i], tuple(sorted(colors[j] for j in x)))
                 for i, x in enumerate(adj)]
        palette = {t: i for i, t in enumerate(sorted(set(types)))}
        new = [palette[t] for t in types]
        if new == colors:
            break
        colors = new
    groups = [[i for i, col in enumerate(colors) if col == c]
              for c in sorted(set(colors))]
    count = 0
    for rows in product(*(permutations(g) for g in groups)):
        p = {i: j for group, row in zip(groups, rows) for i, j in zip(group, row)}
        if all(p[j] in adj[p[i]] for i, x in enumerate(adj) for j in x):
            count += 1
    return count


def core():
    # Complement of the asymmetric tree with arms of lengths 1,2,5.
    adj = [set(range(9))-{i} for i in range(9)]
    for arm in [[0, 1], [0, 2, 3], [0, 4, 5, 6, 7, 8]]:
        for i, j in zip(arm, arm[1:]):
            adj[i].remove(j)
            adj[j].remove(i)
    assert min(map(len, adj)) == 5 and automorphisms(adj) == 1
    return adj


def heads():
    for k in range(1, 5):
        pairs = list(combinations(range(k), 2))
        for chosen in product(range(2), repeat=len(pairs)):
            adj = [set() for _ in range(k)]
            for take, (i, j) in zip(chosen, pairs):
                if take:
                    connect(adj, i, j)
            if connected(adj) and len(adj[0]) != 1:
                yield adj


def recover(adj):
    low = {i for i, nbr in enumerate(adj) if len(nbr) < 5}
    tip, = [i for i in low if adj[i]-low]
    high = adj[tip]-low
    path = [] if len(high) >= 2 else list(high)
    previous = None
    while True:
        if len(adj[tip]) != 2 and previous is not None:
            break
        path.append(tip)
        nxt, = (adj[tip] & low) - {previous}
        previous, tip = tip, nxt
    return tip, path[::-1], low - set(path)


def check_display():
    q = core()
    examples = sizes = 0
    for h in heads():
        k = len(h)
        order = automorphisms(h, rooted=True)
        sizes += 1
        for length, c in product((3, 4), (2, 3, 4, 5)):
            m = k+length
            g = [set(x) for x in h] + [set() for _ in range(length)]
            g += [{i+m for i in x} for x in q]
            path = list(range(k, m))
            for i, j in zip([0]+path, path):
                connect(g, i, j)
            for i in range(c):
                connect(g, m-1, m+i)
            assert recover(g) == (0, path, set(range(k)))
            assert automorphisms(g) == order
            examples += 1
    print("rooted heads", sizes, "recoveries and symmetry checks", examples)


def entropy(x):
    if x in (0, 1):
        return 0.
    return -x*log2(x)-(1-x)*log2(1-x)


def check_discrete():
    phi = (1+sqrt(5))/2
    z0 = log2(1.5)/log2(phi)
    assert 1/phi+1/5 < 1.5/phi
    for j in range(1025):
        t = j/1024
        h = entropy(min(.5, phi**t-1))
        assert h >= t-1e-12
        for offset in range(4):
            z = t+offset
            assert entropy(min(.5, phi**z-1))-z <= h-t+1e-12
        if t <= z0:
            assert (phi**t-1)*log2(3) < 1
    print("phase grid", 1025)
    f = [entropy(min(.5, phi**(j/1024)-1))-j/1024 for j in range(1025)]
    checks = 0
    for d in range(0, 1025, 8):
        values = [f[(j-d) % 1024]-f[j] for j in range(1025)]
        assert abs(min(values)+f[d]) < 1e-12
        assert abs(max(values)-f[1024-d]) < 1e-12
        checks += len(values)
    assert 10**2+10*7-7**2 == 11**2
    print("endpoint checks", checks)


def check_fibonacci():
    # theta = phi^(-3), phi^(-9), phi^(-15) for the lower-bound families.
    fib = [0, 1]
    while len(fib) < 91:
        fib.append(fib[-2]+fib[-1])
    checks = 0
    for k, m, eps in product((1, 2, 3), range(22, 81), range(2)):
        power = m-3-(6*k-3)
        a, b = 1, 0
        for _ in range(power):
            a, b = b, a+b
        v, u = a+eps, b+1-eps
        assert 3*u+2*v == fib[m-(6*k-3)]+3-eps
        assert 2*u+v == fib[m-(6*k-3)-1]+2-eps
        assert abs(a*a+a*b-b*b) == 1
        checks += 1
    print("two prices and the norm", checks)


if __name__ == "__main__":
    check_display()
    check_discrete()
    check_fibonacci()
