"""CombDelay.md. Direct whole-board lengths and an independent one-arm search."""
from collections import deque
from itertools import permutations, product

from check_fork_witness import penalties
from check_stem_limit import direct


def attach(edges, start, teeth):
    # The path starts at m_0.  Returns the first unused label.
    m = start
    for leaves in teeth:
        c = m+1
        edges.append((m, c))
        for i in range(leaves):
            edges.append((c, c+i+1))
        m = c+leaves+1
        edges.append((c, m))
    edges.append((m, m+1))
    return m+2


def single(teeth):
    # m_0 is bit 0, c_1 is bit 1. The exterior may arbitrarily remove or
    # add on m_0 and may play either jump over m_0. Only the latter jumps
    # and the internal moves cost one. Ignore the exterior's own legality.
    r = len(teeth)
    e = []
    n = attach(e, 0, teeth)
    adj = [set() for _ in range(n)]
    for a, b in e:
        adj[a].add(b)
        adj[b].add(a)
    moves = [(1 << a | 1 << b, 1 << c)
             for b in range(n) for a, c in permutations(adj[b], 2)]
    pairs = [1 << a | 1 << b for a, b in e]
    start = (1 << n)-1, 0, False, False
    q = deque([start])
    dist = {start: 0}
    cases = [0, 0]
    while q:
        key = q.popleft()
        s, flux, export, fill = key
        h = dist[key]
        if not any(p & s == p for p in pairs):
            if flux > 0:
                assert h >= 2*r+1
                cases[0] += 1
            if not fill and export and flux == 0:
                assert h >= 2*r+2
                cases[1] += 1

        def add(v, extra=1):
            cost = h+extra
            if cost <= 2*r+2 and cost < dist.get(v, 10000):
                dist[v] = cost
                if extra:
                    q.append(v)
                else:
                    q.appendleft(v)

        add((s ^ 1, flux, export, fill or not s & 1), 0)
        if s & 1:
            out = bool(s & 2)
            add((s ^ 3, flux+(1 if out else -1), export or out, fill))
        for take, put in moves:
            if s & (take | put) == take:
                add((s ^ take ^ put, flux, export, fill))
    assert cases[0] and (cases[1] or teeth[0] == 2)
    return [len(dist), *cases]


def whole(a, b, cap):
    e = [(0, 1)]
    j = attach(e, 1, a)
    e.append((0, j))
    n = attach(e, j, b)
    r, h = min(len(a), len(b)), len(a)+len(b)
    if n <= 17:
        alpha, prices = penalties(n, e, 0)
        assert alpha == n-h-3
        assert prices[:2] == [h+4, h+3]
    root = 0
    prev = 0
    checked = strict = 0
    for k in range(cap-n+1):
        t, m = direct(n+k, e, root)
        assert t == h+r+3+(k+1)//2
        assert m == h+3+k//2+min(r, k//2-1+2*(k%2))
        if k:
            strict += m < min(t, prev)
        checked += 1
        prev = t
        e.append((root, n+k))
        root = n+k
    return checked, strict


def main():
    for n in range(1, 6):
        fs = list(product((1, 2), repeat=n)) if n <= 4 else [(1,)*n]
        tests = [single(t) for t in fs]
        print("arm", n, len(fs), *map(sum, zip(*tests)))
    for cap in (18, 22):
        if cap == 18:
            arms = [v for n in range(1, 4) for v in product((1, 2), repeat=n)]
        else:
            arms = [(1,)*n for n in range(1, 5)]
        data = [whole(a, b, cap) for a in arms for b in arms if a <= b
                and 5+2*(len(a)+len(b))+sum(a)+sum(b) <= cap]
        print("boards", cap, len(data), *map(sum, zip(*data)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
