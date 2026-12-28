"""Finite tests for Budget.md. All counts and all weights here are integers."""
from collections import deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_cut_residual import graphs  # Only the list of unlabelled graphs.


def rules(n, edges, root):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    x = 1 << root
    yield 0, x, "C"
    yield x, 0, "D"
    for i in adj[root]:
        yield x | (1 << i), 0, "U"
        yield x, 1 << i, "L"
    for i, nb in enumerate(adj):
        for j in nb:
            for k in nb - {j}:
                yield 1 << i | 1 << j, 1 << k, "O"


def costs(n, edges, root):
    full = (1 << n)-1
    dist = [10**8]*(full+1)
    dist[full] = 0
    q = deque([full])
    moves = list(rules(n, edges, root))
    while q:
        p = q.popleft()
        for a, b, kind in moves:
            if p & (a | b) != a:
                continue
            h, v = p ^ a ^ b, dist[p]+(kind != "C")
            if v < dist[h]:
                dist[h] = v
                (q.appendleft if kind == "C" else q.append)(h)
    assert max(dist) < 10**8
    return dist


def audit(n, edges):
    forbidden = [(1 << i) | (1 << j) for i, j in edges]
    stable = [s for s in range(1 << n) if all((s & e) != e for e in forbidden)]
    alpha = max(s.bit_count() for s in stable)
    for root in range(n):
        dist = costs(n, edges, root)
        best = min(dist[p] for p in stable if 5*(alpha-p.bit_count()) <= n)
        assert best <= n*n
        yield best, min(dist[p] for p in stable if p.bit_count() == alpha)


def detour():
    """A projection need not be a shortest play to the current state."""
    x, r, a, aa, b, bb = [1 << j for j in range(6)]
    legal = set(rules(6, [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)], 1))
    p = (1 << 6)-1
    local = set(rules(2, [(0, 1)], 0))
    bill = [0, 0]
    for mask, target, kind in [(r, 0, "D"), (a | x, r, "O"),
                               (bb | b, x, "O"), (r | x, a, "O")]:
        assert (mask, target, kind) in legal and p & (mask | target) == mask
        for i, j in enumerate((2, 4)):
            out, into = (mask >> j) & 3, (target >> j) & 3
            if out or into:
                k, = [t for u, v, t in local if u == out and v == into]
                bill[i] += int(k != "C")
        p ^= mask | target
    assert p == a | aa
    dist = costs(2, [(0, 1)], 0)
    best = [dist[(p >> j) & 3] for j in (2, 4)]
    assert bill == [1, 1] and best == [0, 1]
    print("projected", bill, "shortest", best)


def project(arms, t):
    """Use distances to every arm state. Test every legal move, not only optimal paths."""
    fib = [0, 1]
    while len(fib) <= t+1:
        fib.append(fib[-1]+fib[-2])
    scale = fib[t+1]
    n = t+1
    edges = [(j, j+1) for j in range(t)]
    data = []
    for k, es, r in arms:
        data.append((n, k, costs(k, es, r)))
        edges += [(n+i, n+j) for i, j in es] + [(n+r, 0)]
        n += k

    def potential(p):
        w = sum(fib[t+1-j] for j in range(t+1) if p >> j & 1)
        for offset, k, dist in data:
            a = (p >> offset) & ((1 << k)-1)
            w += scale*(dist[a]-k+a.bit_count())
        return w

    moves = list(rules(n, edges, t))
    # eta and theta sum to 1/scale. Test both endpoints, hence the whole segment.
    bound = dict(O=0, C=1, D=-1, U=-2, L=0)
    count = 0
    vals = list(map(potential, range(1 << n)))
    for p, val in enumerate(vals):
        for a, b, kind in moves:
            if p & (a | b) != a:
                continue
            assert vals[p ^ a ^ b]-val <= bound[kind]
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    detour()
    number = 0
    total = 0
    maxima = {}
    for n, edges in graphs(7):
        number += 1
        for x, y in audit(n, edges):
            total += 1
            a, b = maxima.get(n, (0, 0))
            maxima[n] = max(x, a), max(y, b)
    print("graphs", number, "roots", total, "max costs", maxima)
    arm1 = (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 1)], 0)
    arm2 = (3, [(0, 1), (1, 2)], 1)
    arm3 = (3, [(0, 1), (1, 2), (2, 0)], 0)
    counts = [project(arms, t) for arms in [[arm1], [arm1, arm2], [arm2, arm3]]
              for t in range(1, 7)]
    print("spines", len(counts), "transitions", sum(counts))
