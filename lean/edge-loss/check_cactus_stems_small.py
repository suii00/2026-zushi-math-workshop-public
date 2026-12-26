"""Direct verification of the bridge path extension of CactusApex."""

from collections import Counter

from check_cactus_apex_small import boards, direct, square_stem
from check_unicyclic_small import solve_component


def positions(n, edges):
    # DFS from p=0. A tree edge (i,j) is a bridge exactly when
    # the subtree of j has no back edge reaching i or above.
    graph = [[] for _ in range(n)]
    for i, j in edges:
        graph[i].append(j)
        graph[j].append(i)
    entered = [-1]*n
    clock = 0
    bridges = [[] for _ in range(n)]

    def dfs(i, parent):
        nonlocal clock
        entered[i] = low = clock
        clock += 1
        for j in graph[i]:
            if entered[j] < 0:
                u = dfs(j, i)
                if u > entered[i]:
                    bridges[i].append(j)
                low = min(low, u)
            elif j != parent:
                low = min(low, entered[j])
        return low

    dfs(0, -1)
    assert clock == n
    queue = [(0, 0)]
    for i, distance in queue:
        if distance:
            yield i, distance
        queue.extend((j, distance+1) for j in bridges[i])


def check():
    counts, equality = Counter(), Counter()
    for n in range(2, 11):
        for edges in boards(n-1):
            for x, distance in positions(n, edges):
                p = list(range(n))
                p[0], p[x] = x, 0
                remapped = [tuple(sorted((p[i], p[j]))) for i, j in edges]
                alpha, m, _ = direct(n, remapped)
                if n <= 8:
                    assert (alpha, m) == solve_component(n, edges, x)[:2]
                d = m+alpha-n
                assert 5*d <= n
                assert (5*d == n) == square_stem(n, remapped)
                counts[distance] += 1
                equality[distance] += 5*d == n
    print("by distance", sorted(counts.items()))
    print("total", sum(counts.values()), "equality", sum(equality.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    check()
