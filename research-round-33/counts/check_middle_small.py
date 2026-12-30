"""二色間の辺と黒点間の辺を作り、元の根操作での最小費用を求める。"""
from itertools import combinations, combinations_with_replacement


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def cases(n):
    k = n // 2
    w = n - k
    white = [1 << i for i in range(w)]
    black = [1 << i for i in range(w, n)]
    choices = white + [u | v for u, v in combinations(white, 2)]
    for group in combinations_with_replacement(choices, k):
        adj = {v: 0 for v in white + black}
        for b, neighbors in zip(black, group):
            adj[b] = neighbors
            for u in bits(neighbors):
                adj[u] |= b
        reached, rest = 0, 1
        while rest:
            u = rest & -rest
            reached |= u
            rest = (rest | adj[u]) & ~reached
        if len(adj) == reached.bit_count():
            yield adj, black


def operations(adj):
    full = sum(adj)
    jump = [[] for _ in range(full + 1)]
    independent = [True] * (full + 1)
    for state in range(full + 1):
        for u in bits(state):
            for v in bits(adj[u] & state):
                independent[state] = False
                for w in bits(adj[v] & ~state):
                    jump[state].append(state ^ u ^ v ^ w)
    return jump, independent


def exact(adj, root, moves, charge=0, direction=0):
    # 費用を二倍する。charge に含まれる各駒を独立終点で一だけ加算。
    jump, independent = moves
    full = sum(adj)
    inf = 4 * len(adj) + 2
    dist = [inf] * (full + 1)
    todo = [[] for _ in range(inf)]
    best = inf

    def add(p, cost):
        if cost < best and cost < dist[p]:
            dist[p] = cost
            todo[cost].append(p)

    add(full, 0)
    for h, pending in enumerate(todo):
        if h >= best:
            break
        while pending:
            p = pending.pop()
            if h != dist[p]:
                continue
            if independent[p]:
                best = min(best, h + (p & charge).bit_count())
            for q in jump[p]:
                add(q, h + 2)
            if p & root:
                add(p ^ root, h + 2 - 2 * direction)
                for v in bits(adj[root]):
                    add(p ^ root ^ v, h + 2 + (2 if p & v else -2) * direction)
            else:
                add(p | root, h)
    assert best < inf
    return best


def check(n):
    boards = roots = 0
    least = weighted = first = second = 1000
    for adj, black in cases(n):
        k = len(black)
        base = operations(adj)
        for root in adj:
            value = exact(adj, root, base, sum(black))
            weighted = min(weighted, 2 * n - 5 * (value - 2 * k))
        extra = list(combinations(black, 2))
        for mask in range(1 << len(extra)):
            graph = adj.copy()
            for j, (u, v) in enumerate(extra):
                if mask >> j & 1:
                    graph[u] |= v
                    graph[v] |= u
            moves = operations(graph)
            boards += 1
            for root in graph:
                h2 = exact(graph, root, moves)
                assert h2 % 2 == 0
                least = min(least, n - 5 * (h2 // 2 - k))
                for d in (-1, 1):
                    cost = exact(graph, root, moves, direction=d)
                    assert cost % 2 == 0
                    bound = n - 5 * (cost // 2 - k)
                    if d == 1:
                        first = min(first, bound)
                    else:
                        second = min(second, bound)
                roots += 1
    assert least >= 0 and weighted >= 0
    assert min(first, second) >= 1
    print(n, boards, roots, weighted, least, first, second)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for order in range(2, 9):
        check(order)
