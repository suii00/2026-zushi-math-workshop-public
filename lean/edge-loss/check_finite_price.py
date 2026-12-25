"""Independent finite-interval check by shortest paths on occupancy masks."""

from collections import deque
from itertools import permutations


def plus(u, v):
    return u[0] + v[0], u[1] + v[1]


def scale(u, count):
    a, b = u
    for _ in range(count):
        a, b = b, a + b
    return a, b


def le(u, v):
    # u <= v for pairs a+b*phi
    a, b = v[0] - u[0], v[1] - u[1]
    x = 2*a+b
    if b >= 0:
        return x >= 0 or 5*b*b >= x*x
    return x >= 0 and 5*b*b <= x*x


def prices(k, edges, h):
    """Root 0. Path positions 1..h correspond to bits k..k+h-1."""
    graph = [set() for _ in range(k + h)]
    for i, j in edges + [(0, k)] + [(r-1, r) for r in range(k+1, k+h)]:
        graph[i].add(j)
        graph[j].add(i)
    jumps = []
    for middle, adj in enumerate(graph):
        for a, c in permutations(adj, 2):
            taken = (1 << a) | (1 << middle)
            jumps.append((taken | (1 << c), taken, "", (0, 0)))
    x = 1 << (k+h-1)
    y = x >> 1 if h > 1 else 1
    jumps += [(x, 0, "F", (0, 1)), (x, x, "E", (0, 1)),
              (x+y, x, "S", (1, 0)), (x+y, x+y, "R", (1, 0))]
    # None: full start or accepted prefix. Otherwise remember 0 or 1 letters.
    occupied = (1 << (k+h)) - 1
    dist = {(occupied, None): (0, 0)}
    for hole in range(k+h):
        dist[occupied ^ (1 << hole), ""] = (0, 0)
    todo = deque(dist)
    pending = set(dist)
    while todo:
        state = todo.popleft()
        pending.remove(state)
        bits, first = state
        for affected, need, letter, price in jumps:
            if bits & affected != need:
                continue
            nxt = first
            if first is not None and letter:
                nxt = first + letter
                if nxt in ("FS", "SF", "FF", "FE"):
                    nxt = None
                elif nxt not in ("F", "S"):
                    continue
            v = (bits ^ affected, nxt)
            cost = plus(dist[state], price)
            if v in dist and le(dist[v], cost):
                continue
            dist[v] = cost
            if v not in pending:
                todo.append(v)
                pending.add(v)
    return {mask: cost for (mask, prefix), cost in dist.items()
            if prefix is None and not any(mask & (1 << i) and mask & (1 << j)
                for i, adj in enumerate(graph) for j in adj if i < j)}


def check(mask_prices, k):
    upper = lower = 0
    for m, current in mask_prices.items():
        for mask, am in current.items():
            for h in range(1, m):
                ah = mask_prices[h][mask & ((1 << (k+h)) - 1)]
                if m == h+1:
                    assert le(am, plus(scale(ah, 1), (0, 1)))
                    upper += 1
                if m > h+2:
                    # (5) before the limit, multiplied by phi^m
                    left = scale(ah, m)
                    right = plus(scale(am, h), scale(plus(am, am), 1))
                    right = plus(right, scale((2*h+4*k+18, 0), m))
                    assert le(left, right)
                    lower += 1
    return upper, lower


def main():
    for name, k, edges in [
            ("one", 1, []),
            ("triangle", 3, [(0, 1), (0, 2), (1, 2)]),
            ("fork", 5, [(0, 1), (1, 2), (0, 3), (3, 4)])]:
        table = {h: prices(k, edges, h) for h in range(1, 11)}
        up, down = check(table, k)
        print(name, "upper", up, "lower", down)
        if name == "fork":
            for h in range(2, 11):
                mask = 1+4+16+sum(1 << (k+i-1) for i in range(2, h+1, 2))
                gamma = (1, 0) if h % 2 else (0, 1)
                assert table[h][mask] == plus(scale((1, 0), h-1), gamma)
            print("fork prices", [table[h][1+4+16+sum(
                1 << (k+i-1) for i in range(2, h+1, 2))] for h in range(2, 11)])


if __name__ == "__main__":
    main()
