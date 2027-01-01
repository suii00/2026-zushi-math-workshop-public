"""問題13。木で三つ以上の白い隣点を持つ黒点を終点で空にする。"""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations

from check_branches_small import bits, cases, exact, operations


def expansion(group, k):
    # 各白点での黒い隣点の集合から、全ての空でない黒部分集合を試す。
    limit = 1 << k
    high = sum(v for v in bits(limit - 1) if sum(bool(v & s) for s in group) >= 3)
    return all(sum(bool(x & s) for s in group) >= 1 + x.bit_count() + (x & high).bit_count()
               for x in range(1, limit))


@cache
def renumberings(k):
    return [[sum(p[i] for i in range(k) if x & (1 << i)) for x in range(1 << k)]
            for p in permutations([1 << i for i in range(k)])]


def canonical(group, k):
    return k, min(tuple(sorted(f[x] for x in group)) for f in renumberings(k))


def direct(n):
    profiles = set()
    for k in range(1, (n - 1) // 2 + 1):
        for group in combinations_with_replacement(range(1, 1 << k), n - k):
            if expansion(group, k):
                profiles.add(canonical(group, k))
    return profiles


def check_board(graph, black, high):
    n, k = len(graph), len(black)
    jumps, independent = operations(graph)
    moves = jumps, [ok and not (p & high) for p, ok in enumerate(independent)]
    least = [1000, 1000]
    for root in graph:
        cost = exact(graph, root, moves)
        assert cost % 2 == 0
        margin = n - 5 * (cost // 2 - k)
        j = int(root in black)
        assert margin >= 1 + j
        least[j] = min(least[j], margin)
    return least


def check(n):
    boards = extra = 0
    profiles = set()
    least = [1000, 1000]
    for base, black, _ in cases(n):
        white = sum(base) ^ sum(black)
        high = sum(v for v in black if (base[v] & white).bit_count() >= 3)
        edges = [(v, w) for v in bits(high) for w in bits(white & ~base[v])]
        for mask in range(1 << len(edges)):
            graph = base.copy()
            for i, (v, w) in enumerate(edges):
                if mask & (1 << i):
                    graph[v] |= w
                    graph[w] |= v
            boards += 1
            extra += int(mask != 0)
            profiles.add(canonical([graph[w] for w in bits(white)], len(black)))
            a, b = check_board(graph, black, high)
            least = [min(a, least[0]), min(b, least[1])]
    assert profiles == direct(n)
    print(n, len(profiles), boards, extra, n * boards, *least, flush=True)


def example():
    # 黒 k_1,...,k_4, j に 0,...,4、白 a_0,...,a_4, x, y に 5,...,11 を割り当てる。
    graph = {1 << i: 0 for i in range(12)}
    edges = [(i, i + s) for i in range(4) for s in (5, 6)]
    edges += [(4, 5), (4, 10), (4, 11), (4, 6)]
    edges += list(combinations(range(4), 2))
    for i, j in edges:
        graph[1 << i] |= 1 << j
        graph[1 << j] |= 1 << i
    black = [1 << i for i in range(5)]
    assert expansion([graph[1 << i] for i in range(5, 12)], 5)
    print("example", *check_board(graph, black, 1 << 4))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for order in range(3, 10):
        check(order)
    example()
