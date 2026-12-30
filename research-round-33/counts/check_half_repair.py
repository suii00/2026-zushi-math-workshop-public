"""途中配置の半数を保証する補修法。元の跳躍による全探索との照合。"""
from functools import cache
from itertools import combinations, permutations, product


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def subsets(mask):
    w = mask
    while w:
        yield w
        w = (w - 1) & mask


def board(n, edges):
    adj = {1 << v: 0 for v in range(n)}
    for i, j in edges:
        a, b = 1 << i, 1 << j
        assert a != b and not adj[a] & b
        adj[a] |= b
        adj[b] |= a
    return adj


def connected(adj):
    group = 1
    while True:
        larger = group
        for b in bits(group):
            larger |= adj[b]
        if larger == group:
            return len(adj) == group.bit_count()
        group = larger


def oracle(adj):
    @cache
    def f(pegs):
        best = -1
        for v in bits(pegs):
            for u in bits(adj[v] & pegs):
                for w in bits(adj[v] & ~pegs):
                    best = max(best, f(pegs ^ u ^ v ^ w))
        if best < 0:
            assert all(not adj[v] & pegs for v in bits(pegs))
            return pegs.bit_count()
        return best
    return f


def pseudoforest(adj, black, white):
    # 擬森は全誘導部分で辺の本数が点数以下。白黒間の辺のみを数える。
    for group in subsets(black | white):
        e = sum((adj[v] & group & white).bit_count() for v in bits(group & black))
        if e > group.bit_count():
            return False
    return True


def inspect(adj, I, pegs, f):
    B, W = pegs & ~I, pegs & I
    assert B and B.bit_count() <= 3
    optimum = f(pegs)
    edges = [(u, v) for u, v in combinations(bits(B), 2) if adj[u] & v]
    no_conflict = all(not W & adj[b] for b in bits(B))
    degrees = [(adj[b] & I).bit_count() for b in bits(B)]
    hits, first, second = 0, 0, 0
    for owner in permutations(bits(I & ~W), B.bit_count()):
        phi = dict(zip(bits(B), owner))
        if not all(adj[b] & i for b, i in phi.items()):
            continue
        # 三点以下なので極大マッチングは空または任意の一辺で尽きる。
        for M in ([[(u, v)] for u, v in edges] if edges else [[]]):
            R = B ^ sum(u | v for u, v in M)
            reach = 0
            for r in bits(R):
                if adj[r] & W:
                    reach |= r
            for _ in range(len(adj)):
                for r in bits(R & ~reach):
                    if any(adj[r] & phi[b] for b in bits(reach)):
                        reach |= r
            if all((adj[r] & I).bit_count() <= 2 for r in bits(R)):
                assert 2 * optimum >= 2 * W.bit_count() + B.bit_count() - reach.bit_count()
            for choice in product(*M):
                group = reach | sum(choice)
                for _ in range(len(adj)):
                    for r in bits(R & ~group):
                        if any(adj[r] & phi[b] for b in bits(group)):
                            group |= r
                bound = W.bit_count() + len(M) + (R & ~group).bit_count()
                assert optimum >= bound
                hits += 1
    if no_conflict:
        if hits and max(degrees) <= 2:
            first = 1
        if min(degrees) >= 2 and pseudoforest(adj, B, I):
            assert hits
            second = 1
        if first or second:
            assert 2 * optimum >= 2 * W.bit_count() + B.bit_count()
    return hits, first, second


def all_small(n):
    counts = [0] * 4
    full = (1 << n) - 1
    for size in range(1, n):
        I = (1 << size) - 1
        possible = [(i, j) for j in range(size, n) for i in range(j)]
        for mask in range(1 << len(possible)):
            adj = board(n, (e for j, e in enumerate(possible) if (mask >> j) & 1))
            if not connected(adj):
                continue
            counts[0] += 1
            f = oracle(adj)
            for B in subsets(full ^ I):
                if B.bit_count() > size:
                    continue
                for W in (0, *subsets(I)):
                    if (B | W).bit_count() > size:
                        continue
                    for j, k in enumerate(inspect(adj, I, B | W, f), 1):
                        counts[j] += k
    print(n, *counts)


def example(s):
    edges = []
    for i in range(s):
        u, v, w, a, b, h = range(6 * i, 6 * i + 6)
        edges += [(u, v), (u, a), (u, b), (v, a), (v, b), (w, a), (w, b), (w, h)]
        if i:
            z = 6 * s + 2 * (i - 1)
            edges += [(h - 6, z), (z, h), (z, z + 1)]
    adj = board(8 * s - 2, edges)
    pegs = sum(7 << (6 * i) for i in range(s))
    assert connected(adj) and oracle(adj)(pegs) == s


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for order in range(2, 7):
        all_small(order)
    for copies in range(1, 5):
        example(copies)
    print("high degree", 4)
