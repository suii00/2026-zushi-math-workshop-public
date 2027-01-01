"""全ての着手を再生する。小さい木では別に 0-1 最短路を解く。"""

from collections import deque
from itertools import combinations, product


def graph(n, edges):
    g = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        g[i].add(j)
        g[j].add(i)
    return g


def plan(g, k, root):
    active = set(range(1, k+1))
    white = set(range(k+1, len(g)))
    assert g[0] == active and all(g[w] <= active for w in white)
    pegs = set(range(len(g)))
    cost = 0

    def jump(i, j, h):
        nonlocal cost
        assert i in g[j] and h in g[j] and i != h
        assert i in pegs and j in pegs and h not in pegs
        pegs.remove(i)
        pegs.remove(j)
        pegs.add(h)
        cost += 1

    def start(other=None):
        nonlocal cost
        assert not cost
        pegs.remove(root)
        if other is not None:
            assert other in g[root]
            pegs.remove(other)
        cost += 1

    def check():
        assert all(not (g[i] & pegs) for i in pegs)
        d = cost-k
        assert 9*d <= len(g)+8 and 5*d <= len(g)

    if root == 0 or root in active:
        a = min(active) if root == 0 else root
        start(a if root == 0 else 0)
        active.remove(a)
    else:
        a = min(g[root])
        active.remove(a)
        if not active:
            start(a)
            return check()
        if len(g[root]) >= 2:
            b = min(g[root]-{a})
            start(a)
            jump(0, b, root)
            active.remove(b)
        elif len(active) >= 2 and any(g[i] & white for i in active):
            c = min(i for i in active if g[i] & white)
            b = min(active-{c})
            w = min(g[c] & white)
            start(a)
            jump(b, 0, a)
            jump(w, c, 0)
            jump(0, a, root)
            active -= {b, c}
        elif len(g) <= 4:
            start(a)
            jump(min(active), 0, a)
            return check()
        else:
            start()
            jump(0, a, root)

    def support(i):
        return g[i] & white & pegs

    while True:
        assert 0 not in pegs and active <= pegs
        for a, b in combinations(sorted(active), 2):
            both = support(a) & support(b)
            if both:
                v = min(both)
                jump(v, a, 0)
                jump(0, b, v)
                active -= {a, b}
                break
            if b in g[a]:
                jump(a, b, 0)
                if len(active) == 2:
                    return check()
                c = min(active-{a, b})
                jump(c, 0, a)
                active -= {b, c}
                break
        else:
            break

    big, small, bare = [], [], []
    for i in sorted(active):
        (bare, small, big)[min(2, len(support(i)))].append(i)

    while len(big) >= 3:
        a, b, c = big.pop(), big.pop(), big.pop()
        v = min(support(a))
        jump(v, a, 0)
        jump(b, 0, a)
        jump(min(support(c)), c, 0)
        jump(0, a, v)

    spare = None
    while small and len(big)+len(small)+len(bare) >= 2:
        a = small.pop()
        b = (big or small or bare).pop()
        v = min(support(a))
        jump(v, a, 0)
        jump(b, 0, a)
        spare = (a, v)

    if len(big) == 2 or (big and bare):
        a = big.pop()
        b = (big or bare).pop()
        v, w = sorted(support(a))[:2]
        jump(v, a, 0)
        jump(b, 0, a)
        jump(w, a, v)
    elif big or small:
        assert not bare
        b = (big or small).pop()
        jump(min(support(b)), b, 0)
        if spare:
            jump(0, *spare)
    check()


def boards():
    graphs = roots = 0
    for n in range(2, 8):
        for k in range(1, n):
            optional = [(i, j) for i in range(1, k+1) for j in range(i+1, n)]
            for mask in range(1 << len(optional)):
                edges = [(0, i) for i in range(1, k+1)]
                edges.extend(e for t, e in enumerate(optional) if mask >> t & 1)
                g = graph(n, edges)
                if not all(g):
                    continue
                graphs += 1
                for x in range(n):
                    plan(g, k, x)
                    roots += 1
    return graphs, roots


def shortest(g, root, initial):
    """initial is None for the full game, D or U for a fixed first move."""
    adj = [sum(1 << i for i in a) for a in g]
    moves = []
    for mid, a in enumerate(g):
        for i in a:
            for j in a-{i}:
                moves.append(((1 << i) | (1 << mid), 1 << j))
    full = (1 << len(g))-1
    r = 1 << root
    s = 1 << min(g[root])
    origin = {None: full, 'D': full ^ r, 'U': full ^ r ^ s}[initial]
    todo = deque([(origin, int(initial is not None))])
    seen = set()
    while todo:
        p, h = todo.popleft()
        if p in seen:
            continue
        seen.add(p)
        if all(not (a & p) for i, a in enumerate(adj) if p >> i & 1):
            return h
        if initial is None:
            if not p & r:
                todo.appendleft((p | r, h))
            else:
                todo.append((p ^ r, h+1))
                todo.append((p ^ r ^ s, h+1))  # U if s is occupied, L otherwise
        for a, b in moves:
            if p & (a | b) == a:
                todo.append((p ^ a ^ b, h+1))
    raise AssertionError("独立配置に到達しない")


def trees():
    cases = 0
    for k in range(1, 6):
        for sizes in product((2, 3), repeat=k):
            n = 1+k+sum(sizes)
            if n > 16:
                continue
            edges = [(0, i) for i in range(1, k+1)]
            w = k
            for i, length in enumerate(sizes, 1):
                for _ in range(length):
                    w += 1
                    edges.append((i, w))
            g = graph(n, edges)
            x = k+1
            for p in range(n):
                plan(g, k, p)
            got = [shortest(g, x, first)-k for first in (None, 'D', 'U')]
            assert got == [(k+1)//3, 1+k//3, (k+1)//3], (sizes, got)
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    print("trees", trees())
    print("boards", *boards())
