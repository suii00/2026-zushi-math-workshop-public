"""問題13　ブロックグラフの和集合と、その外での二欄の和を通常手から照合。"""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def points(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def verify(n, pairs):
    board = (1 << n) - 1
    bits = tuple(points(board))
    edges = {a | b for a, b in pairs}

    @cache
    def around(part):
        out = 0
        for a, b in pairs:
            if a & part:
                out |= b
            if b & part:
                out |= a
        return out

    def component(part):
        group = part & -part
        while pending := around(group) & part & ~group:
            group |= pending
        return group

    if component(board) != board:
        return None

    @cache
    def blocks(part):
        if part.bit_count() <= 2:
            return True
        side = component(part)
        if side != part:
            return blocks(side) and blocks(part ^ side)
        for p in points(part):
            side = component(part ^ p)
            if side != part ^ p:
                return blocks(side | p) and blocks(part ^ side)
        return all((a | b) in edges for a, b in combinations(points(part), 2))

    independent = [p for p in range(board + 1) if not p & around(p)]
    alpha = max(p.bit_count() for p in independent)
    bonus = None
    for a in independent:
        b = around(a)
        h = a.bit_count() - 2 * b.bit_count()
        if h < 0 or not blocks(board ^ a ^ b):
            continue
        if all((around(s) & a).bit_count() >= s.bit_count()
               for s in range(1, b + 1) if s & ~b == 0):
            bonus = max(h, bonus or 0)

    moves = [(a | b, c) for a, b, c in permutations(bits, 3)
             if (a | b) in edges and (b | c) in edges]

    @cache
    def terminals(p):
        if not p & around(p):
            return {p}
        out = set()
        for sources, dest in moves:
            if sources & p == sources and not dest & p:
                out.update(terminals(p ^ sources ^ dest))
        assert out
        return out

    union_gap = same_gap = sum_gap = None
    if bonus is not None:
        sum_gap = n * 2
        for x, y in pairs:
            for a, b in combinations_with_replacement((x, y, x | y), 2):
                target = alpha - int(a == b)
                left, right = terminals(board ^ a), terminals(board ^ b)
                if blocks(board):
                    largest = max((p | q).bit_count() for p in left for q in right)
                    assert largest >= target
                    if a == b:
                        same_gap = min(same_gap if same_gap is not None else n, largest - target)
                    else:
                        union_gap = min(union_gap if union_gap is not None else n, largest - target)
                total = max(map(int.bit_count, left)) + max(map(int.bit_count, right))
                assert total >= target + bonus
                sum_gap = min(sum_gap, total - target - bonus)
    return bonus, union_gap, same_gap, sum_gap


def labelled(n):
    edges = tuple(combinations(points((1 << n) - 1), 2))
    connected = blocks = equal = same = positive = improved = 0
    for mask in range(1 << len(edges)):
        result = verify(n, [p for i, p in enumerate(edges) if mask & (1 << i)])
        if result is None:
            continue
        connected += 1
        bonus, union_gap, same_gap, sum_gap = result
        blocks += union_gap is not None
        equal += union_gap == 0
        same += same_gap == 0
        positive += (bonus or 0) > 0
        improved += (bonus or 0) > 0 and sum_gap == 0
    print("labelled", n, connected, blocks, equal, same, positive, improved)


if __name__ == "__main__":
    for size in range(2, 7):
        labelled(size)
    # 三葉・四葉の星の中心を完全グラフの二点だけにつなぐ。
    for leaves in (3, 4):
        for size in (3, 4, 5):
            n = 1 + leaves + size
            pairs = [(1, 1 << i) for i in range(1, leaves + 3)]
            pairs.extend(combinations((1 << j for j in range(1 + leaves, n)), 2))
            print("clique", leaves, size, *verify(n, pairs))
