"""一辺でつないだ二盤の全配置で、原規則と二つの部分列の同期を照合する。"""

from itertools import combinations, permutations, product


def moves(vertices, edges, root, occupied):
    """各語と一手後の占有集合。内部跳躍だけ空語。"""
    for a, b, c in permutations(vertices, 3):
        if {a, b} in edges and {b, c} in edges:
            if {a, b} <= occupied and c not in occupied:
                yield "", (occupied - {a, b}) | {c}
    if root not in occupied:
        yield "C", occupied | {root}
    else:
        yield "D", occupied - {root}
        for v in vertices:
            if {root, v} in edges:
                if v in occupied:
                    yield "U", occupied - {root, v}
                else:
                    yield "L", (occupied - {root}) | {v}


def combine(left_moves, right_moves, left, right):
    """左の根に右の根を隣接させ、左の根を新しい根とする。"""
    for word, after in left_moves:
        yield word, after | right
    for word, after in right_moves:
        if not word:
            yield "", left | after
    for (a, x), (b, y) in product(left_moves, right_moves):
        if a + b in ("UC", "CU", "LD", "DL"):
            yield "", x | y
        if a + b == "DD":
            yield "U", x | y
        if a + b == "DC":
            yield "L", x | y


def subsets(seq):
    for size in range(len(seq) + 1):
        for sub in combinations(seq, size):
            yield frozenset(sub)


def connected(vertices):
    """頂点集合を固定した全連結グラフ。"""
    for chosen in subsets(list(combinations(vertices, 2))):
        edges = {frozenset(edge) for edge in chosen}
        seen = {min(vertices)}
        for _ in vertices:
            for edge in edges:
                if edge & seen:
                    seen |= edge
        if seen == vertices:
            yield edges


def check():
    cuts = positions = steps = 0
    for n in range(2, 7):
        for k in range(1, n):
            left = frozenset(range(k))
            right = frozenset(range(k, n))
            for a, b in product(connected(left), connected(right)):
                cuts += 1
                whole = a | b | {frozenset({0, k})}
                for occ in subsets(left | right):
                    positions += 1
                    direct = set(moves(left | right, whole, 0, occ))
                    x, y = left & occ, right & occ
                    actual = set(combine(list(moves(left, a, 0, x)),
                                         list(moves(right, b, k, y)), x, y))
                    assert direct == actual, (a, b, x, y, direct ^ actual)
                    steps += len(direct)
    print(f"cuts={cuts} positions={positions} steps={steps}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assert を有効にすること")
    check()
