"""Replay exact delivery in the near-boundary fork, Python 3.12 standard library.

Small finite tests of the schedule, not a test of asymptotic concentration.
Core edges are implicit. Vertices 0,-1,-2,-3,-4 are d,a1,b1,a2,b2.
"""

from itertools import combinations, product

if not __debug__:
    raise RuntimeError("assertions required")


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def plan(n):
    # Trace the line alone, treating the supply as an oracle.
    ops = [(-3, 0, -1), (2, 1, 0), (-1, 0, 1)]
    line = set(range(1, n+1)) - {2}

    def fill(i):
        if i in line:
            return
        if i == n:
            ops.append("F")
        elif i == n-1:
            fill(n)
            ops.append("S")
            line.remove(n)
        else:
            fill(i+1)
            fill(i+2)
            ops.append((i+2, i+1, i))
            line.difference_update({i+1, i+2})
        line.add(i)

    fill(2)
    ops.append((2, 1, 0))
    line.difference_update({1, 2})
    for i in range(2, n+1, 2):
        fill(i)
    assert line == set(range(2, n+1, 2))
    return ops


def check(n, c, r, spare):
    p = n % 2
    assert (r > 0) == bool(p)
    w = c + 3
    m = fib(n+2) + 3 - p + w + r - c + spare
    q = range(n+1, n+1+m)
    near = range(q.start, q.start+c)
    u, v = near[:2]
    keep = set(near[:r]) | set(q[-(w-r):])
    far = range(near.stop, q.stop-(w-r))
    trunk = {(0, -1), (-1, -2), (0, -3), (-3, -4)}

    def edge(x, y):
        if x > y:
            return edge(y, x)
        if x == y:
            return False
        if y <= n:
            return (y, x) in trunk or (x >= 0 and y == x+1)
        if x <= n:
            return x == n and y in near
        if x in keep and y in keep:
            return False
        if x in near and y in far:
            return x > v or bool((y-far.start) & (1 << (x-u)))
        if x in far and y in far:
            return x % 5 == y % 5 or (x+y) % 5 != 1
        return True

    # I \\ A sees every non-I vertex. A different independent set
    # contains at most c near points and two far points by the 5 residues.
    assert len(keep) == w and w > c+2 and r == len(keep.intersection(near))
    assert all(edge(x, y) for x in keep.difference(near) for y in q if y not in keep)

    live = set(range(-4, q.stop)) - {-1}
    count = 0

    def jump(x, y, z):
        nonlocal count
        assert x in live and y in live and z not in live
        assert edge(x, y) and edge(y, z)
        live.remove(x)
        live.remove(y)
        live.add(z)
        count += 1

    def reserve(z, pool):
        x, y = [t for t in pool if edge(t, z)][:2]
        if not edge(x, y):
            x = next(t for t in pool if edge(t, z) and edge(t, y))
        pool.remove(x)
        pool.remove(y)
        return x, y, z

    ops = plan(n)
    req = [op for op in ops if isinstance(op, str)]
    f, s = req.count("F"), req.count("S")
    assert 2*f+s == fib(n+1)+2-p and 3*f+2*s == fib(n+2)+3-p
    assert len(req) > c
    stages = []
    pool = set(far)
    for a, op in zip(near, req):
        if op == "F":
            b = next(y for y in pool if edge(a, y))
            pool.remove(b)
            stages.append([(b, a, n)])
        else:
            stages.append([(a, n, n-1)])
    if len(pool) == len(far):
        recharge = reserve(u, pool)
        if req[c] == "F":
            b = next(y for y in pool if edge(u, y))
            pool.remove(b)
            stages.append([recharge, (b, u, n)])
        else:
            stages.append([recharge, (u, n, n-1)])
    for _ in range(spare):
        z = next(y for y in far if y not in pool)
        stages[-1].append(reserve(z, pool))
        pool.add(z)
    last = [reserve(z, pool) for z in near[:r]]
    req = req[len(stages):]
    assert len(pool) == 2*len(req)+req.count("F")
    g = [[], [], [], []]
    for x in sorted(pool):
        g[int(edge(x, u)) + 2*int(edge(x, v))].append(x)
    jobs = {u: [], v: []}
    for op in "FS":
        for i, t in enumerate(k for k, b in enumerate(req) if b == op):
            jobs[(u, v)[i % 2]].append(t)
    assignments = [None] * len(req)
    for a, group in zip((u, v), (g[1], g[2])):
        ids = sorted(jobs[a])
        j = sum(req[t] == "F" for t in ids)
        assert j <= len(group) <= j + len(ids)
        h = j+len(ids)-len(group)
        assert len(g[3]) >= h
        group.extend(g[3][:h])
        del g[3][:h]
        for t in ids:
            start = group.pop(0) if req[t] == "F" else None
            assignments[t] = [a, None, start]
        for t in ids:
            assignments[t][1] = group.pop()
    starts = g[0]+g[3]
    assert len(starts) == len(req)
    # A one-edge exchange suffices on the finite sample graphs.
    for i, (_, mid, _) in enumerate(assignments):
        if not edge(starts[i], mid):
            k = next(k for k, (_, y, _) in enumerate(assignments)
                     if edge(starts[k], mid) and edge(starts[i], y))
            starts[i], starts[k] = starts[k], starts[i]
    for src, (a, mid, b) in zip(starts, assignments, strict=True):
        stages.append([(src, mid, a), (b, a, n) if b is not None else (a, n, n-1)])
    steps = iter(stages)
    for op in ops:
        if isinstance(op, str):
            for move in next(steps):
                jump(*move)
        else:
            jump(*op)
    assert next(steps, None) is None
    for move in last:
        jump(*move)
    assert live == keep | {0, -2, -4} | set(range(2, n+1, 2))
    assert all(not edge(x, y) for x, y in combinations(live, 2))
    return count


if __name__ == "__main__":
    total = cases = 0
    for n, c, spare in product(range(12, 19), (2, 3, 5), (0, 1, 7)):
        for r in (range(1, c+1) if n % 2 else (0,)):
            total += check(n, c, r, spare)
            cases += 1
    print("cases:", cases, "jumps:", total)
