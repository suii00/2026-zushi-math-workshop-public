"""二〜六点の全ラベル付き連結盤。根を0とする。"""

from collections import Counter
from heapq import heappush, heappop
from itertools import combinations, permutations


def solved(n, edges):
    root = 1
    full = (1 << n) - 1
    neighbours = {1 << j: [] for j in range(n)}
    for x, y in edges:
        neighbours[x].append(y)
        neighbours[y].append(x)
    component = {root}
    for _ in range(n - 1):
        component |= {y for x in component for y in neighbours[x]}
    if len(component) < n:
        return None
    # 取り去る集合、埋める集合の対。終点間の隣接は問わない。
    jumps = [(x | y, z) for y in neighbours
             for x, z in permutations(neighbours[y], 2)]
    moves = jumps + [(root, 0)] + [
        pair for y in neighbours[root] for pair in ((root | y, 0), (root, y))]
    ends = {s for s in range(full + 1)
            if all((s & (x | y)) != (x | y) for x, y in edges)}
    tau = n - max(map(int.bit_count, ends))

    def minimum(restricted):
        # ダイクストラ法。費用零の C のほかは全て一手。
        heap, visited = [(0, full)], set()
        while heap:
            cost, s = heappop(heap)
            if s in visited:
                continue
            visited.add(s)
            if s in ends:
                return cost
            if not restricted and not s & root:
                heappush(heap, (cost, s | root))
            for take, put in jumps if restricted and cost else moves:
                if (take & s) == take and not (put & s):
                    heappush(heap, (cost + 1, (s ^ take) | put))
        raise AssertionError("no legal terminal position")

    m, constrained = minimum(False), minimum(True)
    assert m <= constrained and 5 * (constrained - tau) <= n
    return m - tau, constrained - m


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    for n in range(2, 7):
        all_edges = list(combinations([1 << i for i in range(n)], 2))
        counts = Counter()
        for mask in range(1 << len(all_edges)):
            edges = [e for i, e in enumerate(all_edges) if mask >> i & 1]
            if len(edges) < n - 1:
                continue
            result = solved(n, edges)
            if result is not None:
                counts[result] += 1
        print(n, counts.total(), sorted(counts.items()))


if __name__ == "__main__":
    main()
