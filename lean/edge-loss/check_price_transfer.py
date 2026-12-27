"""Independent shortest paths and tests on actual tails for PriceTransfer.md."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from heapq import heappop, heappush
from itertools import permutations
from math import lcm

from arm_prices import Arm, dual
from check_move_to_leaf import numbers
from check_rank_three_small import graphs


def exact(n, edges, ports, p, q):
    """Dijkstra on the reweighted system. All distances are integers."""
    scale = lcm(p.denominator, q.denominator)
    a, b = int(scale*p), int(scale*q)
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    rules = [(1 << i | 1 << j, 1 << k, a+b)
             for j, row in enumerate(adj) for i, k in permutations(row, 2)]
    for i in ports:
        x = 1 << i
        rules.extend(((0, x, 0), (x, 0, 2*b)))
        for j in adj[i]:
            y = 1 << j
            rules.extend(((x+y, 0, 2*a), (x, y, 2*b)))
    start = (1 << n)-1
    dist, heap = {start: 0}, [(0, start)]
    best = None
    while heap:
        d, s = heappop(heap)
        if d != dist[s]:
            continue
        if all(s & (1 << i | 1 << j) != (1 << i | 1 << j) for i, j in edges):
            value = d+(scale-a-b)*(n-s.bit_count())
            if best is None or value < best:
                best = value
        for lhs, rhs, weight in rules:
            if s & (lhs+rhs) != lhs:
                continue
            t = s ^ (lhs+rhs)
            if t not in dist or dist[t] > d+weight:
                dist[t] = d+weight
                heappush(heap, (dist[t], t))
    return Q(best, scale)


def tail(p, q):
    assert p >= 0 and q >= 0 and p+q > 0
    z = p+q
    u = [2*q, z, z]
    while z != 1:
        z = max(Q(1), z/2) if z > 1 else min(Q(1), 2*z)
        u.extend([z, z])
    h = [1-a for a in u]
    assert h[0] == 1-2*q and h[1] == 1-p-q and h[-2:] == [0, 0]
    for a, b, c in zip(h, h[1:], h[2:]):
        assert a+b <= 1+c and b+c <= 1+a
    return h


def compare(n, edges, ports, p, q, value):
    h = tail(p, q)
    bound = sum(max(0, -a) for a in h)
    result = 0
    for s in range(1, 5):
        if n*s+len(h) > 11:
            break
        graph = list(zip(range(len(h)-1), range(1, len(h))))
        for i in range(s):
            t = len(h)+i*n
            graph.extend((t+a, t+b) for a, b in edges)
            graph.extend((t+a, 0) for a in ports)
        m = numbers(n*s+len(h), graph, len(h)-1)[1]
        assert m+bound >= s*value
        result += 1
    return result


def main():
    solve = cache(dual)
    count = Counter()
    longest = tested = 0
    mark = set()
    for n, edges in graphs(7):
        for ports in [(v,) for v in range(n)]+[tuple(range(n))]:
            rows = tuple(sorted(Arm(n, edges, ports).frontier()))
            val, p, q = solve(rows)
            assert val == exact(n, edges, ports, p, q)
            tau = min(c for c, _, _ in rows)
            assert val >= tau
            if len(ports) == 1:
                m = numbers(n, edges, ports[0])[1]
                assert m <= val
                count['gain'] += m < val
            count['all'] += 1
            if val > tau:
                count['strict'] += 1
                t = len(tail(p, q))-1
                longest = max(longest, t)
                assert t <= 4*n+8
                if (val, p, q) not in mark:
                    tested += compare(n, edges, ports, p, q, val)
                mark.add((val, p, q))
            if (val-tau)*5 == n:
                count['tight'] += 1
            assert (val-tau)*5 <= n
    for p, q in ((Q(3, 2), Q(0)), (Q(0), Q(2)), (Q(1, 4), Q(1, 4))):
        for n, edges in graphs(4):
            score = exact(n, edges, (0,), p, q)
            tested += compare(n, edges, (0,), p, q, score)
    print('arms', sorted(count.items()), 'longest', longest, 'tails', tested)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
