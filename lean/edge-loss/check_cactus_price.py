"""Independent small checks of the local and partition lemmas in CactusPrice.md."""

from check_cactus_all_small import presentations
from itertools import permutations
from check_small_fans import masks, tables


def local(n, edges):
    at, _, pair = tables(n)
    independent = (1 << (1 << n))-1
    graph = [set() for _ in range(n)]
    for a, b in edges:
        independent &= ~pair[a, b]
        graph[a].add(b)
        graph[b].add(a)
    jumps = [(at[i] & at[j] & ~at[k], (1 << k)-(1 << i)-(1 << j))
             for j, ns in enumerate(graph) for i, k in permutations(ns, 2)]
    reachable = 1 << ((1 << n)-1)
    for step in range(7):
        if step:
            old = reachable
            reachable |= ((old & at[0]) >> 1) | ((old & ~at[0]) << 1)
            for v in graph[0]:
                reachable |= (old & at[0] & at[v]) >> (1+(1 << v))
                reachable |= (old & at[0] & ~at[v]) << ((1 << v)-1)
        while True:
            old = reachable
            for start, delta in jumps:
                s = reachable & start
                reachable |= s << delta if delta > 0 else s >> -delta
            if old == reachable:
                break
    return independent, reachable


def partition(n, edges, chosen):
    # In this DFS presentation vertices are numbered in preorder.
    # The parent is the last earlier neighbour. Other such edges close cycles.
    parent = [-1] * n
    for a, b in edges:
        assert a < b
        parent[b] = max(parent[b], a)
    tree = parent.copy()
    for a, b in edges:
        if a == parent[b]:
            continue
        # Reverse the path up to, but not including, the edge to be deleted.
        path = [b]
        while path[-1] != a:
            path.append(parent[path[-1]])
        stop = int(a in chosen)
        tree[b] = a
        for j in range(1, len(path)-1-stop):
            tree[path[j]] = path[j-1]

    order = [0]
    for v in order:
        # The first neighbour on the old arc precedes the last.
        order.extend(u for u in range(n) if tree[u] == v)
    assert len(set(order)) == n
    for h in range(1, n+1):
        fixed_empty = set(order[:h]) - chosen
        root = [-1] * n
        for j, v in enumerate(order):
            root[v] = v if j < h else root[tree[v]]
        assert set(root) == set(order[:h])
        for a, b in edges:
            if root[a] != root[b]:
                assert a in fixed_empty or b in fixed_empty


def verify():
    count = sets = cuts = 0
    for n in range(1, 10):
        at, size, _ = tables(n)
        for edges in presentations(n):
            count += 1
            # At most six external operations, hence W <= 6 phi.
            independent, reachable = local(n, edges)
            for allowed in [independent, independent & ~at[0]]:
                best = max(j for j, s in enumerate(size) if s & allowed)
                got = max(j for j, s in enumerate(size) if s & allowed & reachable)
                beta = len(edges)-n+1
                assert 5*(best-got) <= n-1
                assert 31*(best-got) <= 6*(n-1)+2*beta
            for mask in masks(independent):
                partition(n, edges, set(masks(mask)))
                sets += 1
                cuts += n
    print("cacti, independent sets, prefixes", count, sets, cuts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    verify()
