"""Lower bound for the two four-cycles, with prescribed plays and an independent search."""
from collections import deque
from functools import cache
from itertools import permutations


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def graph(length=0, n=0, c=0, shortcut=False):
    adj = [set() for _ in range(11+length+n)]

    def edge(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for a in (1, 6):
        edge(a, 0)
        for i in range(1, 5):
            edge(a+i, a+i-1)
        edge(a+1, a+4)
    q = 11+length
    for i in range(11, q):
        edge(i, 0 if i == 11 else i-1)
    for i in range(q, q+n):
        if i < q+c:
            edge(q-1, i)
        for j in range(q, i):
            edge(i, j)
    if shortcut:
        edge(0, q+n-1)
    return adj


def moves(adj):
    return [(1 << u | 1 << v, 1 << w)
            for v, row in enumerate(adj) for u, w in permutations(row, 2)]


def certificate():
    adj = graph()
    jumps = moves(adj)
    full = 2**11-1
    before = {full ^ (1 << i) for i in range(11)}
    stack = list(before)
    while stack:
        s = stack.pop()
        for u, v in jumps:
            if s & u == u and not s & v:
                t = s ^ u ^ v
                if t not in before:
                    before.add(t)
                    stack.append(t)

    # States immediately after the first crossing.
    starts = [(full ^ 1 ^ (1 << i), 0) for i in adj[0]] + [(full ^ 1, 2)]
    for s in before:
        if s & 1:
            for i in adj[0]:
                if not s >> i & 1:
                    starts.append((s ^ 1 ^ (1 << i), 2))
        else:
            starts.append((s ^ 1, 3))

    def transitions(s, h):
        for u, v in jumps:
            if s & u == u and not s & v:
                yield s ^ u ^ v, h
        if not s & 1:
            yield s ^ 1, h+3
        else:
            yield s ^ 1, max(h, 2)
            for i in adj[0]:
                yield s ^ 1 ^ (1 << i), max(0, h-2) if s >> i & 1 else h+2

    bound = {}
    queue = deque()

    def relax(s, h):
        if s not in bound or bound[s] > h:
            bound[s] = h
            queue.append(s)

    for s, h in starts:
        relax(s, h)
    while queue:
        s = queue.popleft()
        for t, v in transitions(s, bound[s]):
            relax(t, v)

    # The following inequalities are sufficient without any optimality
    # guarantee about the procedure used to construct the table.
    assert len(bound) == 2**11
    for s, h in starts:
        assert bound[s] <= h
    minima = {}
    for s, h in bound.items():
        for t, v in transitions(s, h):
            assert bound[t] <= v
        if not any(s >> i & 1 and any(s >> j & 1 for j in row)
                   for i, row in enumerate(adj)):
            n = s.bit_count()
            minima[n] = min(minima.get(n, h), h)
    assert max(minima) == 6 and minima[5] == 3 and minima[6] == 9
    print('before:', len(before), 'after:', len(bound), 'lower bounds:', minima[5], minima[6])


def costs(length, target):
    if target == 4:
        return 1 + length % 2, 2 + length % 2
    f, g = fib(length+2), fib(length+3)
    return (fib(length+1)+1+length % 2 + 3*(target-5)*f,
            f+2+length % 2 + 3*(target-5)*g)


def replay(length, n, c, target, shortcut=False):
    adj = graph(length, n, c, shortcut)
    q = 11+length
    core, ports = set(range(q, q+n)), set(range(q, q+c))
    others = core-ports
    hole = 0 if target == 4 else 2
    live = set(range(len(adj)))-{hole}
    d, w = costs(length, 4 if shortcut else target)
    pairs, singles = 2*d-w, 2*w-3*d
    deficit = max(0, w-d-c)
    residue = n-d-deficit
    split = min(pairs, len(others)-int(residue == 1)) if others else 0
    used = [0, 0]

    def jump(a, b, z):
        assert a in adj[b] and z in adj[b] and a != z
        assert a in live and b in live and z not in live
        live.remove(a)
        live.remove(b)
        live.add(z)

    def port():
        if not live & ports:
            x, y = sorted(live & others)[:2]
            jump(x, y, min(ports))
        return min(live & ports)

    def fill(i):
        if i in live:
            return
        if i == q-1:
            mid = port()
            if shortcut:
                x = max((live & core)-{mid})
            else:
                group = others if used[0] < split else ports
                x = min((live & group)-{mid})
            jump(x, mid, i)
            used[0] += 1
        else:
            fill(i+1)
            if i == q-2:
                x = port()
                used[1] += 1
            else:
                fill(i+2)
                x = i+2
            jump(x, i+1, i)

    def crossing(dest, use_shortcut=False):
        if use_shortcut:
            u = q+n-1
            if u not in live:
                x, y = sorted(live & core, reverse=True)[:2]
                jump(x, y, u)
            if dest == 0:
                jump(max((live & core)-{u}), u, 0)
            else:
                jump(u, 0, dest)
        else:
            fill(11)
            if dest == 0:
                fill(12)
                jump(12, 11, 0)
            else:
                jump(11, 0, dest)

    if target == 4:
        for move in [(2, 1, 0), (6, 0, 1), (4, 3, 2), (2, 1, 0),
                     (8, 7, 6), (10, 9, 8)]:
            jump(*move)
        crossing(1)
    else:
        jump(4, 3, 2)
        jump(1, 2, 3)
        if target == 5:
            jump(6, 0, 1)
            jump(8, 7, 6)
            crossing(0)
            jump(0, 6, 7)
            jump(10, 7, 6)
        else:
            crossing(1, shortcut)
            jump(7, 6, 0)
            jump(9, 8, 7)
            crossing(6, shortcut)
            jump(6, 7, 8)
            crossing(0, shortcut)
            crossing(6)
    for i in range(11, q, 2):
        fill(i)
    assert used == [pairs, singles]
    assert len(live & core) == residue - (6 if shortcut else 0)
    target_hole = min(others-live) if others and len(live & core) > 1 else None
    while len(live & core) >= 2:
        x, y = sorted(live & core)[:2]
        z = target_hole if target_hole and len(live & core) == 2 else min(core-live-{target_hole})
        jump(x, y, z)
    assert all(adj[x].isdisjoint(live) for x in live)
    assert len(live) == target+(length+1)//2+1


def optimal(length, n, c):
    adj = graph(length, n, c)
    jumps = moves(adj)

    def canonical(s):
        for i, size in ((11+length, c), (11+length+c, n-c)):
            t = (s >> i) & ((1 << size)-1)
            s ^= (t ^ ((1 << t.bit_count())-1)) << i
        a, b = (s >> 1) & 31, (s >> 6) & 31
        if a > b:
            s ^= ((a ^ b) << 1) | ((a ^ b) << 6)
        return s

    @cache
    def solve(s):
        best = 0
        for u, v in jumps:
            if s & u == u and not s & v:
                best = max(best, solve(canonical(s ^ u ^ v)))
        return best or s.bit_count()

    full = (1 << len(adj))-1
    answer = max(solve(canonical(full ^ (1 << i))) for i in range(len(adj)))
    count = solve.cache_info().currsize
    solve.cache_clear()
    return answer, count


def main():
    certificate()
    trials = 0
    for length in range(2, 9):
        for target in range(4, 7):
            d, w = costs(length, target)
            for n in sorted({max(3, d+1), d+2, max(3, w), w+1}):
                for c in sorted({n} if length % 2 == 0 else {max(1, w+1-n), w-d, n-1}):
                    replay(length, n, c, target)
                    trials += 1
        for c in ([10] if length % 2 == 0 else [1, 9]):
            replay(length, 10, c, 6, shortcut=True)
            trials += 1
    print('prescribed plays:', trials)
    total = 0
    cases = [(2, 3, 3, 6), (2, 4, 4, 7), (3, 5, 4, 7), (3, 6, 2, 7), (3, 6, 3, 8)]
    for length, n, c, expected in cases:
        value, nodes = optimal(length, n, c)
        assert value == expected, (length, n, c, value, expected)
        total += nodes
    print('all-move search:', len(cases), 'boards,', total, 'positions')


if __name__ == '__main__':
    main()
