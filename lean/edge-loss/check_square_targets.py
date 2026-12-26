"""Direct 0-1 shortest paths to subsets of every independent target."""

from collections import deque
from itertools import permutations


def check(leaf, square):
    n = 5 if leaf else 15
    graph = [set() for _ in range(n)]

    def add(i, j):
        graph[i].add(j)
        graph[j].add(i)

    for x in range(0, n, 5):
        if x:
            add(4, x)
        for i, j in ((0, 1), (1, 2), (1, 3), (3, 4)):
            add(x+i, x+j)
        if x or square:
            add(x+2, x+4)
    edges = [(1 << i) | (1 << j) for i in range(n) for j in graph[i] if i < j]
    steps = [(0, 1, 0), (1, 0, 1), (3, 0, 1), (1, 2, 1)]
    steps += [((1 << i) | (1 << j), 1 << k, 1) for j in range(n)
              for i, k in permutations(graph[j], 2)]
    full = (1 << n) - 1
    dist = [n * 2] * (full + 1)
    dist[full] = 0
    queue = deque([full])
    while queue:
        mask = queue.popleft()
        for take, put, price in steps:
            if mask & take != take or mask & put:
                continue
            nxt = mask ^ take ^ put
            if dist[mask] + price < dist[nxt]:
                dist[nxt] = dist[mask] + price
                (queue.append if price else queue.appendleft)(nxt)
    # Replace each distance by the minimum over all its subsets.
    for i in range(n):
        bit = 1 << i
        for mask in range(full + 1):
            if mask & bit:
                dist[mask] = min(dist[mask], dist[mask ^ bit])
    targets = 0
    for mask in range(full + 1):
        if all(mask & e != e for e in edges):
            size = mask.bit_count()
            assert dist[mask] + size + (size < 3 * (n // 5)) <= 6 * (n // 5)
            targets += 1
    print("n", n, "edges", len(edges), "targets", targets)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check(True, True)
    check(False, False)
    check(False, True)
