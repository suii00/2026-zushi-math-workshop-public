"""Direct one-hole search for BalancedOwner.md, independent of the arm DP."""

from collections import deque
from functools import cache
from itertools import combinations


def board(kind, k, count):
    if kind == "fan":
        # k internally disjoint paths of length 3 between 0 and 1.
        n = 2 + 2 * k
        edges = [(a, b) for j in range(k) for a, b in
                 [(0, 2 + 2*j), (2 + 2*j, 3 + 2*j), (3 + 2*j, 1)]]
        ports = [0] + list(range(3, n, 2))
        alpha = k + 1
    elif kind == "clique":
        n = 2 * k
        edges = list(combinations(range(n), 2))
        ports = [0]
        alpha = 1
    else:
        n = 2 * k
        edges = [(i, (i+1) % n) for i in range(n)]
        ports = list(range(0, n, 2))
        alpha = k
    holes = []
    for j in range(count):
        u = n + 3 * j
        edges.extend(combinations(range(u, u+3), 2))
        edges.append((u, ports[j % len(ports)]))
        holes.append(u)
    return n + 3*count, edges, holes, alpha + count


def direct(kind, k, count):
    n, edges, holes, alpha = board(kind, k, count)
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    @cache
    def matching(vertices):
        if not vertices:
            return 0
        x = min(vertices)
        return max([matching(vertices - {x})] +
                   [1 + matching(vertices - {x, y}) for y in adj[x] & vertices])

    all_points = frozenset(range(n))
    goals = []

    def extend(chosen, free):
        if len(chosen) + len(free) < alpha:
            return
        if not free:
            goals.append(chosen)
            return
        x = min(free)
        extend(chosen | {x}, free - {x} - adj[x])
        extend(chosen, free - {x})

    extend(frozenset(), all_points)
    assert goals and max(map(len, goals)) == alpha
    nu = matching(all_points)
    p = max(matching(all_points - i) for i in goals)
    assert p == n - alpha - nu

    # Search by increasing number of jumps. The first state with no
    # legal jump therefore has the maximum terminal number of pegs.
    moves = [(1 << a | 1 << b, 1 << c) for b in range(n)
             for a in adj[b] for c in adj[b] - {a}]

    def play(hole):
        start = (1 << n) - 1 - (1 << hole)
        used = {start}
        todo = deque([start])
        while todo:
            state = todo.popleft()
            done = True
            for remove, target in moves:
                if state & (remove | target) != remove:
                    continue
                done = False
                after = state ^ remove ^ target
                if after not in used:
                    used.add(after)
                    todo.append(after)
            if done:
                assert all(not (state & (1 << a) and state & (1 << b)) for a, b in edges)
                return state.bit_count()
        raise RuntimeError("no terminal position")

    values = [play(x) for x in holes]
    assert min(values) * 2 >= alpha
    print(kind, k, count, n, alpha, nu, p, values)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for shape in ("clique", "cycle", "fan"):
        for size in ({"clique": [1, 2, 3], "cycle": [2, 3], "fan": [3, 4]})[shape]:
            for arms in (2, 3):
                direct(shape, size, arms)
