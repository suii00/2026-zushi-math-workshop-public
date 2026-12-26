"""Independent shortest-path checks of the prescribed and unrestricted costs."""
from collections import deque
from itertools import permutations


def solve(n, edges, root, target):
    adj = [[] for _ in range(n)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    moves = [((1 << u) | (1 << v), 1 << w)
             for v in range(n) for u, w in permutations(adj[v], 2)]
    r = 1 << root
    moves.append((r, 0))
    for y in adj[root]:
        moves.extend(((r | (1 << y), 0), (r, 1 << y)))
    full = (1 << n) - 1
    q = deque([(full, 0)])
    seen = set()
    free = None
    while q:
        s, d = q.popleft()
        if s in seen:
            continue
        seen.add(s)
        if free is None and not any(s >> x & s >> y & 1 for x, y in edges):
            free = d
        if not s & ~target:
            return d, free
        if not s & r:
            q.appendleft((s | r, d))
        for a, b in moves:
            if s & a == a and not s & b:
                q.append((s ^ a ^ b, d + 1))
    raise AssertionError('no terminal')


def check():
    # Odd indices are private leaves, with the central private leaf as root.
    for h in range(1, 8):
        edges = [(2*i, 2*i+1) for i in range(h)] + [(0, 2*i) for i in range(1, h)]
        I = sum(1 << (2*i+1) for i in range(h))
        values = solve(2*h, edges, 1, I)
        assert values == (h + (h-1)//3, h)
        print(h, *values)
    assert solve(4, [(0, 1), (0, 2), (2, 3)], 0, 6) == (3, 1)
    print('disconnected complement 3 1')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
