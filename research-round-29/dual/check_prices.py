"""第29巡の価格を全配置上の最短路で検算する。Python 3.12 標準ライブラリ。"""
from collections import deque
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys


def board(n, edges):
    adj = [0]*n
    for x, y in edges:
        assert x != y and not (adj[x] >> y & 1)
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return adj


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def optimal(adj, p, q, target):
    """手数表や腕の収支は使わない。根の番号は 0。"""
    n = len(adj)
    full = 2**n-1
    den = lcm(p.denominator, q.denominator)
    i, j = int(den*p), int(den*q)
    assert min(i, j) >= 0
    # A, B をそれぞれ i, j 倍した非負辺長で探索。
    # 通常手は「着地点が空、中点と出発点が占有」を調べる。
    dist = [None]*(1 << n)
    dist[full] = 0
    heap = [(0, full)]
    best = None

    def visit(t, value):
        if dist[t] is None or value < dist[t]:
            dist[t] = value
            heappush(heap, (value, t))

    while heap:
        value, s = heappop(heap)
        if dist[s] != value:
            continue
        if s & 1:
            visit(s ^ 1, value+2*j)
            for b in bits(adj[0]):
                visit(s ^ 1 ^ b, value+2*(i if s & b else j))
        else:
            visit(s ^ 1, value)
        independent = True
        for b in bits(s):
            neighbours = adj[b.bit_length()-1]
            if s & neighbours:
                independent = False
                for z in bits(neighbours & ~s):
                    for a in bits(neighbours & s):
                        visit(s ^ a ^ b ^ z, value+i+j)
        if independent:
            cost = value+(den-i-j)*(n-s.bit_count())
            if best is None or cost < best:
                best = cost
    assert None not in dist
    assert Q(best, den) == target
    return len(dist)


def comb(teeth):
    # 道の番号は m0, c1, m1, ..., cj, mj, c(j+1) の順。
    j = len(teeth)
    tip = 2*j+1
    edges = [(i, i+1) for i in range(tip)]
    leaves = [None]
    n = tip+1
    for i, count in enumerate(teeth, 1):
        leaves.append(n)
        for _ in range(count):
            edges.append((2*i-1, n))
            n += 1
    adj = board(n, edges)
    sweep = [(2*i, 2*i-1, 2*i-2) for i in range(1, j+1)]
    hard = ["U", "C", (3, 2, 1), "U"]
    hard.extend((2*i+1, 2*i, 2*i-1) for i in range(2, j+1))
    hard.extend((leaves[i], 2*i-1, 2*i) for i in range(2, j+1))
    plays = [["D"] + sweep, ["U", "C", "L"] + sweep, hard]
    for play, row in zip(plays, [(j+1, -1, 1), (j+1, 1, 1), (2*j+2, 1, -3)]):
        occupied = set(range(n))
        x = y = 0
        for move in play:
            if move == "D":
                occupied.remove(0)
                x -= 1
                y += 1
            elif move == "U":
                occupied.remove(0)
                occupied.remove(1)
                y -= 2
            elif move == "C":
                assert 0 not in occupied
                occupied.add(0)
                x += 1
                y += 1
            elif move == "L":
                occupied.remove(0)
                assert 1 not in occupied
                occupied.add(1)
                y += 2
            else:
                a, b, z = move
                assert adj[b] >> a & 1 and adj[b] >> z & 1 and z not in occupied
                occupied.remove(a)
                occupied.remove(b)
                occupied.add(z)
        assert (n-len(occupied), x, y) == row
        assert all(a not in occupied or b not in occupied for a, b in edges)
    return optimal(adj, Q(0), Q(j+1, 4), Q(5*(j+1), 4))


def fib(n):
    f, g = 0, 1
    for _ in range(n):
        f, g = g, f+g
    return f


def basis(rows, weights, v, p, q):
    """相補性で基底を補い、同じ行列式で主双対の分母を払えるか確かめる。"""
    columns = [((1, a-c, b-c), c, weights.get((c, a, b), 0)) for c, a, b in rows]
    for r in (1, 2):
        unused = -sum(col[r]*weight for col, _, weight in columns)
        assert unused >= 0
        columns.append(((0, int(r == 1), int(r == 2)), 0, unused))
    active = [col for col, cost, _ in columns if
              v*col[0]-p*col[1]-q*col[2] == cost]
    support = [col for col, _, weight in columns if weight > 0]
    assert all(col in active for col in support)
    for tail in combinations([col for col in active if col not in support], 3-len(support)):
        (a, b, c), (d, e, f), (g, h, i) = support + list(tail)
        det = abs(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))
        if det:
            assert det % lcm(v.denominator, p.denominator, q.denominator,
                             *(z.denominator for z in weights.values())) == 0
            return det
    raise AssertionError('no basis')


def small():
    """既存の主双対探索が返す分母と各欄を全ての小盤で点検する。"""
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'lean' / 'edge-loss'))
    from arm_prices import Arm, dual, primal
    tested = kept = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            adj = board(n, edges)
            depth = {0: 0}
            todo = deque([0])
            while todo:
                x = todo.popleft()
                for b in bits(adj[x]):
                    y = b.bit_length()-1
                    if y not in depth:
                        depth[y] = 1+depth[x]
                        todo.append(y)
            if len(depth) != n:
                continue
            k = sum(fib(h+2) for h in depth.values())
            bound = 2*k + 2*n
            assert k <= fib(n+3)-2
            all_rows = list(Arm(n, edges).frontier())
            rows = [(c, a, b) for c, a, b in all_rows
                    if not any(z == c and s <= a and t <= b and (s, t) != (a, b)
                               for z, s, t in all_rows)]
            assert len(rows) <= (n+1)*(bound+1)
            assert all(min(a, b) <= 2*k and a <= b+2*c and b <= 7*a+2
                       for c, a, b in rows)
            v, p, q = dual(rows)
            u, weights = primal(rows)
            assert v == u and p+q <= 2*(n-v)
            if n >= 3:
                assert max(p-q, 2*q) <= n-1-v
            optimal(adj, p, q, v)
            assert basis(rows, weights, v, p, q) <= 6*bound*(7*bound+2)
            tested += 1
            kept += len(rows)
    print('rooted labelled boards', tested, 'retained rows', kept)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assert を有効にしてください。')
    small()
    lengths = [t for j in (3, 4, 5) for t in product((1, 2), repeat=j)
               if 2*j+2+sum(t) <= 17]
    print('combs', len(lengths), 'states', sum(map(comb, lengths)))
    states = 0
    for k in range(2, 9):
        adj = board(2*k+1, [(t, t+1) for t in range(2*k)])
        h = 1+fib(2*k)
        states += optimal(adj, Q(3, 2*h), Q(1, 2*h), k+1-Q(1, h))
    print('odd paths', 7, 'states', states, 'last denominator', 2*h)
