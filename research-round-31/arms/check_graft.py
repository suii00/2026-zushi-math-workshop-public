"""一出力の補給置換と独立性を仮定しない D,C 相殺の有限検査。"""

from functools import cache
from itertools import combinations, permutations

P = 1
C = (0, P)
D = (P, 0)


def arbitrary(n):
    for inp in range(1 << n):
        yield (inp, 0)
        for i in range(n):
            if not inp & (1 << i):
                yield (inp, 1 << i)


@cache
def run(start, moves):
    """多重集合をちょうど使い切る並べ替えを全ての初手から探す。"""
    if not moves:
        return start
    for k, (inp, out) in enumerate(moves):
        if inp & start == inp and not out & start:
            t = run(start ^ inp ^ out, moves[:k] + moves[k + 1:])
            if t is not None:
                return t
    return None


def words(moves, length, starts):
    """出発点、終点、操作の多重集合を重複なしに取り出す。"""
    layer = {(s, s, ()) for s in starts}
    yield from layer
    for _ in range(length):
        layer = {(s, t ^ i ^ o, tuple(sorted(w + ((i, o),))))
                 for s, t, w in layer for i, o in moves
                 if i & t == i and not o & t}
        yield from layer


def graft(n, length):
    run.cache_clear()
    first = list(words(list(arbitrary(n)), length, range(0, 1 << n, 2)))
    to_root = [(a, u) for a, t, u in first if t == P]
    cases = 0
    for s, t, w in first:
        if C not in w:
            continue
        for a, u in to_root:
            if a & s:
                continue
            moves = list(w + u)
            moves.remove(C)
            assert run(s | a, tuple(sorted(moves))) == t
            cases += 1
    print("graft", n, length, cases)


def joined(n, length):
    run.cache_clear()
    all_words = list(words(list(arbitrary(n)), length, range(0, 1 << n, 2)))
    xs = [(x, u) for x, t, u in all_words if t == P]
    ys = [(y, w) for y, t, w in all_words if t == 2]
    cases = 0
    for x, u in xs:
        for y, w in ys:
            if not x & y:
                assert run(x | y, tuple(sorted(u + w))) == P | 2
                cases += 1
    print("join", n, length, cases)


def solitaire(n, length):
    points = tuple(1 << i for i in range(n))
    edges = tuple(combinations(points, 2))
    cases = 0
    for graph in range(1 << len(edges)):
        run.cache_clear()
        e = {i | j for k, (i, j) in enumerate(edges) if graph >> k & 1}
        moves = [C, D]
        for r in points[1:]:
            if P | r in e:
                moves.extend([(P | r, 0), (P, r)])
        for x, y, z in permutations(points, 3):
            if x | y in e and y | z in e:
                moves.append((x | y, z))
        full = (1 << n) - 1
        for _, t, w in words(moves, length, [full]):
            if not (t & P and C in w and D in w):
                continue
            if not any(i > P and o == 0 for i, o in w):
                continue
            rest = list(w)
            rest.remove(C)
            rest.remove(D)
            assert run(full, tuple(rest)) == t
            cases += 1
    print("cancel", n, length, cases)


if __name__ == "__main__":
    for size, bound in [(2, 4), (3, 3), (4, 2)]:
        graft(size, bound)
        joined(size, bound)
    for size, bound in [(3, 8), (4, 7), (5, 5)]:
        solitaire(size, bound)
    assert run(3, ((2, P), (P, 2))) is None
    assert run(6, ((2, P), (4, P), (P, 6))) is None
    print("obstructions 2")
