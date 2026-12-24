"""辺削除の小例、偶数閉路、下界の構成と重みを独立に検算する。

Python 3.12 の標準ライブラリのみを使う。有限検査は一般証明と区別する。
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def oriented_jumps(edges):
    neighbors = {}
    for u, v in edges:
        neighbors.setdefault(u, set()).add(v)
        neighbors.setdefault(v, set()).add(u)
    return [
        (x, y, z)
        for y, adjacent in neighbors.items()
        for x, z in permutations(adjacent, 2)
    ]


def connected(n, edges):
    seen = {0}
    for _ in range(n):
        for x, y in edges:
            if x in seen or y in seen:
                seen.update((x, y))
    return len(seen) == n


def solitaire(n, edges):
    """一つの初期穴を全成分で共有し、合法手のない局面を終局とする。"""
    jumps = oriented_jumps(edges)

    @cache
    def search(pegs):
        scores = (
            search((pegs - {x, y}) | {z})
            for x, y, z in jumps
            if x in pegs and y in pegs and z not in pegs
        )
        return max(scores, default=len(pegs))

    return max(search(frozenset(range(n)) - {v}) for v in range(n))


def check_small_graphs():
    """削除前は連結とし、橋を含む全辺を検査する。"""
    drops = Counter()
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for bits in product((0, 1), repeat=len(pairs)):
            edges = {p for p, bit in zip(pairs, bits) if bit}
            if not connected(n, edges):
                continue
            before = solitaire(n, edges)
            for edge in edges:
                rest = edges - {edge}
                after = solitaire(n, rest)
                if after < before:
                    drops[n, len(edges), before, after, connected(n, rest)] += 1
    assert drops == {(4, 5, 2, 1, True): 6}
    print("n <= 4: 6 labeled drops, all K4 minus one edge, 2 -> 1")


def check_cycle(m):
    n = 2 * m
    pegs = set(range(1, n))

    def jump(x, y, z):
        assert len({x, y, z}) == 3
        assert (x - y) % n in {1, n - 1} and (y - z) % n in {1, n - 1}
        assert {x, y} <= pegs and z not in pegs
        pegs.difference_update((x, y))
        pegs.add(z)

    for i in range(1, m):
        jump(2 * i, 2 * i - 1, 2 * i - 2)
    for i in range(m - 1):
        jump((2 * i - 1) % n, 2 * i, 2 * i + 1)
    assert len(pegs) == 1


# a + bφ を整数対で表す。2(a + bφ) = (2a + b) + b√5 で符号を判定する。
def positive(pair):
    a, b = pair
    p = 2 * a + b
    if b == 0:
        return p > 0
    if b > 0:
        return p >= 0 or p * p < 5 * b * b
    return p > 0 and p * p > 5 * b * b


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def subtract(x, y):
    return x[0] - y[0], x[1] - y[1]


def divide_by_phi(x):
    return x[1] - x[0], x[0]


def check_gadget(m, length, core_order):
    a, b, d = 0, 1, 2
    branches = [(3 + 3 * i, 4 + 3 * i, 5 + 3 * i) for i in range(2 * m)]
    path = [d] + list(range(6 * m + 3, 6 * m + 3 + length))
    c = path[-1]
    core = list(range(c, c + core_order))
    edges = [(a, d), (b, d)] + list(zip(path, path[1:]))
    edges.extend(combinations(core, 2))
    for i, (u, v, w) in enumerate(branches):
        edges.extend([(u, a if i < m else b), (v, u), (w, u)])

    # 辺 ab があるときの手順。核には完全グラフを使う。
    vertices = set(range(c + core_order))
    pegs = vertices - {b}
    original = edges + [(a, b)]
    legal_paths = set(oriented_jumps(original))

    def jump(x, y, z):
        assert (x, y, z) in legal_paths
        assert {x, y} <= pegs and z not in pegs
        pegs.difference_update((x, y))
        pegs.add(z)

    for i in range(m):
        jump(branches[i][0], a, b)
        jump(branches[m + i][0], b, a)
    jump(d, a, b)
    jump(path[2], path[1], d)
    jump(b, d, a)
    for k in range(4, length + 1, 2):
        jump(path[k], path[k - 1], path[k - 2])
    leaves = {v for branch in branches for v in branch[1:]}
    assert pegs == {a} | leaves | set(path[2:length:2]) | set(core[1:])
    while len(pegs & set(core)) > 1:
        x, y = sorted(pegs & set(core))[:2]
        jump(x, y, min(set(core) - pegs))
    assert not any(x in pegs and y in pegs for x, y in original)
    assert len(pegs) == 4 * m + length // 2 + 1

    # 辺 ab の削除後。核との共有点 c は一度だけ加算する。
    weights = {a: (2, 0), b: (2, 0), d: (1, 0)}
    value = (1, 0)
    for u in path[1:]:
        weights[u] = value
        value = divide_by_phi(value)
    for u in core:
        weights[u] = weights[c]

    def weight(occupied):
        value = (2, 0)
        for u in occupied:
            value = add(value, weights.get(u, (0, 0)))
        for u, x, y in branches:
            holes = 2 - len({x, y} & occupied)
            root = int(u in occupied)
            branch = 1 - root if holes == 0 else -holes - 1 + root
            value = add(value, (branch, 0))
        return value

    # 短い道も手順と局所変化の検査に含める。初期上界は長さ条件を満たす例のみ。
    if length >= 16:
        for hole in vertices:
            assert positive(subtract((11, 0), weight(vertices - {hole})))

    # 各跳躍で変わる非線形項に関わる残りの頂点は全ての占有状態を調べる。
    jumps = oriented_jumps(edges)
    total = 0
    for x, y, z in jumps:
        affected = set()
        for branch in branches:
            if {x, y, z}.intersection(branch):
                affected.update(branch)
        rest = sorted(affected - {x, y, z})
        for bits in product((0, 1), repeat=len(rest)):
            fixed = {v for v, bit in zip(rest, bits) if bit}
            delta = subtract(weight({z} | fixed), weight({x, y} | fixed))
            assert not positive(delta), (x, y, z, fixed, delta)
            total += 1
    print(f"R={length}: {len(jumps)} oriented jumps, {total} local checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check_small_graphs()
    for half in range(2, 501):
        check_cycle(half)
    print("even cycles 4..1000: OK")
    for length in (4, 6, 8, 10, 16, 40, 120):
        check_gadget(6, length, 8)
