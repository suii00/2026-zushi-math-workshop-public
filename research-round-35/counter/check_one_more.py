"""OneMore.md. Force one additional black vertex to end empty, by exact shortest paths."""

from check_branches_small import bits, cases, operations, exact


def check(n):
    boards = marked = 0
    least = [100, 100, 100]
    for graph, black, _ in cases(n):
        white = sum(graph) ^ sum(black)
        high = sum(v for v in black if (graph[v] & white).bit_count() >= 3)
        if high == sum(black):
            continue
        boards += 1
        jumps, independent = operations(graph)
        for v in bits(sum(black) ^ high):
            marked += 1
            targets = [ok and not (s & (high | v)) for s, ok in enumerate(independent)]
            for p in graph:
                cost = exact(graph, p, (jumps, targets))
                assert cost % 2 == 0
                gap = n - 5 * (cost // 2 - len(black))
                kind = 2 if p == v else int(p in black)
                assert gap >= 2 * int(p in black)
                least[kind] = min(least[kind], gap)
    assert boards and marked
    print(n, boards, marked, marked * n, *("-" if x == 100 else x for x in least))


def path(n, root, extra, add_cycle=False):
    graph = {1 << i: 0 for i in range(n)}
    for i in range(n - 1):
        graph[1 << i] |= 1 << (i + 1)
        graph[1 << (i + 1)] |= 1 << i
    if add_cycle:
        assert n == 5 and extra == 1
        graph[2] |= 16
        graph[16] |= 2
    jumps, ind = operations(graph)
    vacant = [ok and not (p >> extra & 1) for p, ok in enumerate(ind)]
    values = [exact(graph, 1 << root, (jumps, target)) for target in (ind, vacant)]
    assert all(x % 2 == 0 for x in values)
    print("path", n, root, extra, int(add_cycle), *(x // 2 for x in values))
    return values


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for size in [3, 5, 6, 7, 8, 9, 10]:
        check(size)
    assert path(5, 0, 1) == [4, 6]
    assert path(5, 0, 1, add_cycle=True) == [6, 6]
    assert path(7, 3, 1) == path(7, 3, 3) == [8, 8]
