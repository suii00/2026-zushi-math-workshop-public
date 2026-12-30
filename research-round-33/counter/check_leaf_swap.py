"""問題13　独立終点を固定したときの葉根での交換を駒配置から検査する。"""

from collections import defaultdict
from heapq import heappop, heappush
from itertools import chain, permutations, product

INFINITY = 10**6


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def independent(graph, pegs):
    return not any(graph[b.bit_length() - 1] & pegs for b in bits(pegs))


def solve(graph, root):
    """最短費用と、その全手順のいずれかで使う操作の印の和集合を返す。"""
    p = 1 << root
    neighbours = graph[root]
    assert neighbours.bit_count() == 1
    full = (1 << len(graph)) - 1
    cost, flags = [INFINITY] * (full + 1), [0] * (full + 1)
    cost[full] = 0
    queue = [(0, full)]

    def put(end, price, marks):
        if price < cost[end]:
            cost[end], flags[end] = price, marks
        elif price == cost[end] and marks & ~flags[end]:
            flags[end] |= marks
        else:
            return
        heappush(queue, (price, end))

    while queue:
        d, pegs = heappop(queue)
        if d != cost[pegs]:
            continue
        mark = flags[pegs]
        if pegs & p:
            put(pegs ^ p, d + 1, mark | 1)  # D
            if pegs & neighbours:
                put(pegs ^ p ^ neighbours, d + 2, mark)  # U
            else:
                put(pegs ^ p ^ neighbours, d + 1, mark | 1)  # L
        else:
            put(pegs | p, d, mark | 2)  # C
        for centre in bits(pegs):
            near = graph[centre.bit_length() - 1]
            for source in bits(near & pegs):
                for destination in bits(near & ~pegs):
                    put(pegs ^ centre ^ source ^ destination, d + 2, mark)
    return cost, flags


def extend(graph, neighbours):
    last = 1 << len(graph)
    return tuple(row | (last if neighbours & (1 << i) else 0)
                 for i, row in enumerate(graph)) + (neighbours,)


def canonical(graph):
    # 同型で移り合う頂点は隣点の次数の多重集合が等しい。
    groups = defaultdict(list)
    for i, row in enumerate(graph):
        degrees = sorted(graph[b.bit_length() - 1].bit_count() for b in bits(row))
        groups[tuple(degrees)].append(i)

    def relabel(order):
        return tuple(sum(1 << j for j, v in enumerate(order) if graph[u] & (1 << v))
                     for u in order)

    orders = product(*(permutations(groups[k]) for k in sorted(groups)))
    return min(relabel(tuple(chain.from_iterable(order))) for order in orders)


def smaller():
    graphs = {(0,)}
    for size, count in enumerate((1, 1, 2, 6, 21, 112, 853), start=1):
        if size > 1:
            graphs = {canonical(extend(g, subset)) for g in graphs
                      for subset in range(1, 1 << (size - 1))}
        assert len(graphs) == count
        root = 1 << size
        for g in graphs:
            for contact in range(size):
                graph = extend(g, 1 << contact)
                cost, flags = solve(graph, size)
                for end in range(root, 2 * root):
                    if flags[end] == 2 and independent(graph, end):
                        assert cost[end ^ root] <= cost[end]
        print("smaller", size + 1, count, size * count)


def family(extra):
    graph = [0] * 9
    for i, j in ((0, 1), (0, 2), (0, 8), (1, 3), (1, 5),
                 (2, 4), (3, 6), (5, 6), (6, 7)):
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    graph = tuple(graph)
    for _ in range(extra):
        graph = extend(graph, 1 << 6)
    end = ((1 << len(graph)) - 1) ^ 255
    assert independent(graph, end)
    cost, flags = solve(graph, 8)
    result = cost[end], flags[end], cost[end ^ (1 << 8)]
    assert result == (16, 2, 17)
    free = min(d for pegs, d in enumerate(cost) if independent(graph, pegs))
    print("extra", extra, *result, "free", free)


if __name__ == "__main__":
    smaller()
    family(0)
    family(8)
