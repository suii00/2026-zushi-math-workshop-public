"""問題13。白黒間が森で各黒点に白い隣点が二つ以上の盤を、十点以下で直接調べる。"""

from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-33" / "counts"))
from check_middle_small import bits, operations, exact


def components(graph):
    count = 0
    unseen = sum(graph)
    while unseen:
        count += 1
        todo = unseen & -unseen
        while todo:
            u = todo & -todo
            unseen ^= u
            todo = (todo | graph[u]) & unseen
    return count


def cases(n):
    for k in range(1, (n - 1) // 2 + 1):
        black = [1 << i for i in range(k)]
        white = [1 << i for i in range(k, n)]
        possible = range(1, 1 << k)
        reorder = [
            [sum(p[i] for i in range(k) if x & (1 << i)) for x in range(1 << k)]
            for p in permutations(black)
        ]
        extra = list(combinations(black, 2))
        for group in combinations_with_replacement(possible, n - k):
            m = sum(x.bit_count() for x in group)
            if not 2 * k <= m < n:
                continue
            if any(sum(bool(x & u) for x in group) < 2 for u in black):
                continue
            if any(tuple(sorted(f[x] for x in group)) < group for f in reorder):
                continue
            base = {u: 0 for u in black}
            for v, neighbors in zip(white, group, strict=True):
                base[v] = neighbors
                for u in bits(neighbors):
                    base[u] |= v
            if m + components(base) != n:
                continue
            for mask in range(1 << len(extra)):
                graph = base.copy()
                for j, (u, v) in enumerate(extra):
                    if mask & (1 << j):
                        graph[u] |= v
                        graph[v] |= u
                if components(graph) == 1:
                    yield graph, black, m > 2 * k


def witness(n, k, root, edges):
    graph = {1 << i: 0 for i in range(n)}
    for u, v in edges:
        graph[1 << u] |= 1 << v
        graph[1 << v] |= 1 << u
    assert len(edges) == n - 1 and components(graph) == 1
    assert all(0 <= u < k <= v < n for u, v in edges)
    assert all(graph[1 << i].bit_count() >= 2 for i in range(k))
    cost = exact(graph, 1 << root, operations(graph))
    assert cost == 2 * (k + 1)
    assert n - 5 == 1 + int(root < k)
    print("tight", n, k, root, cost // 2)


def check(n):
    boards = branches = roots = 0
    least = [1000, 1000]
    for graph, black, branch in cases(n):
        boards += 1
        branches += int(branch)
        moves = operations(graph)
        for root in graph:
            cost = exact(graph, root, moves)
            assert cost % 2 == 0
            margin = n - 5 * (cost // 2 - len(black))
            j = int(root in black)
            assert margin >= 1 + j
            least[j] = min(least[j], margin)
            roots += 1
    assert 0 < boards <= roots == n * boards
    print(n, boards, branches, roots, *least, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for n in range(3, 11):
        check(n)

    witness(6, 2, 2, [(0, 2), (0, 3), (0, 5), (1, 4), (1, 5)])
    witness(7, 3, 2, [(0, 3), (0, 5), (1, 4), (1, 6), (2, 5), (2, 6)])
