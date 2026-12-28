"""Direct moves on the enlarged graph versus the two formulae on its base."""

from functools import cache
from heapq import heappop, heappush
from itertools import combinations


def connected(n, edges):
    seen = {0}
    while True:
        old = len(seen)
        for u, v in edges:
            if u in seen or v in seen:
                seen.update((u, v))
        if len(seen) == old:
            return old == n


def boards(n):
    possible = list(combinations(range(n), 2))
    for mask in range(1 << len(possible)):
        edges = tuple(pair for i, pair in enumerate(possible) if mask >> i & 1)
        if connected(n, edges):
            yield edges


def moves(n, edges, root):
    # Each entry consists of an occupied mask, an empty mask and an operation.
    neigh = [[] for _ in range(n)]
    for u, v in edges:
        neigh[u].append(v)
        neigh[v].append(u)
    r = 1 << root
    yield 0, r, "C"
    yield r, 0, "D"
    for u in neigh[root]:
        yield r | (1 << u), 0, "U"
        yield r, 1 << u, "L"
    for v in range(n):
        for u in neigh[v]:
            for w in neigh[v]:
                if w != u:
                    yield (1 << u) | (1 << v), 1 << w, "O"


def solve(n, edges, root, mode, k=0):
    # Plain modes use the original rules only. In both projected modes
    # the bit mask uses just the base graph, without the added leaves.
    actions = list(moves(n, edges, root))
    pairs = [(1 << u) | (1 << v) for u, v in edges]
    start = ((1 << n) - 1, 0)
    todo = [(0, start)]
    dist = {start: 0}
    best = 10**6
    while todo:
        cost, state = heappop(todo)
        if cost >= best:
            break
        if cost != dist[state]:
            continue
        pegs, aux = state
        if not any(pegs & pair == pair for pair in pairs):
            extra = 0
            if pegs >> root & 1:
                if mode == "parity":
                    extra = int(aux == 0)
                if mode == "holes":
                    extra = int(aux < 2 * k + 1)
            best = min(best, cost + extra)
        for src, dst, op in actions:
            if pegs & (src | dst) != src:
                continue
            new = aux
            fee = int(op != "C")
            if mode == "A":
                fee = int(op == "O") + 2 * int(op == "U")
            elif mode == "parity":
                # Bit 0 records the parity of D; bit 1 records whether
                # there was an opportunity to deviate from alternation.
                if op == "D":
                    new ^= 1
                if (op == "U" and aux % 2 == 1) or (op == "L" and aux % 2 == 0):
                    new |= 2
            elif mode == "holes":
                fee = 1
                if op == "U":
                    fee += int(aux == 0)
                    new = max(0, aux - 2 + aux % 2)
                elif op == "D":
                    new = min(2 * k + 1, aux + 1)
                elif op == "L":
                    new = min(2 * k + 1, aux + 2)
                elif op == "C":
                    new |= 1
            else:
                assert mode == "m"
            target = (pegs ^ src ^ dst, new)
            if cost + fee < dist.get(target, best):
                dist[target] = cost + fee
                heappush(todo, (cost + fee, target))
    assert best < 10**6
    return best


@cache
def direct(n, edges, root, mode):
    return solve(n, edges, root, mode)


def check_base(n, edges):
    m = direct(n, edges, 0, "m")
    a = solve(n, edges, 0, "parity")
    assert a in (m, m + 1)
    values = []
    for k in range(5):
        expanded = edges + tuple((0, n + i) for i in range(k + 1))
        real = solve(n + k + 1, expanded, n, "m")
        assert real == solve(n, edges, 0, "holes", k)
        assert all(real <= old + 1 for old in values)
        values.append(real)
        if k == 1:
            assert a == solve(n + 2, expanded, n, "A")
    return m, a, values


def check_extra(n, edges):
    # All ordered paths x-y-z, allowing an edge xz.
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    count = 0
    for y in range(n):
        for x in adj[y]:
            for z in adj[y] - {x}:
                base = [i for i in range(n) if i not in (x, z)]
                sub = tuple((base.index(i), base.index(j)) for i, j in edges
                            if i in base and j in base)
                if connected(n - 2, sub):
                    m = direct(n - 2, sub, base.index(y), "m")
                    assert direct(n, edges, x, "A") <= m + 1
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    six = ((0, 1), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4))
    assert direct(6, six, 0, "A") == 2
    assert direct(4, ((0, 2), (0, 3), (1, 2)), 0, "m") == 1
    total = gap = paths = 0
    for size in range(1, 6):
        for graph in boards(size):
            value, price, sequence = check_base(size, graph)
            total += 1
            gap += price > value
            paths += check_extra(size, graph)
    print("bases", total, "m", 5 * total, "A", total, "A+1", gap, "paths", paths)
    example_a = ((0, 1), (0, 3), (1, 3), (1, 4), (2, 3), (2, 4))
    example_m = ((0, 2), (1, 2), (1, 3))
    assert check_base(5, example_a)[:2] == (2, 3)
    assert check_base(4, example_m)[2][:2] == [2, 3]
    print("examples A and m both 2 -> 3")
