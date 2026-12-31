"""Check the 7/3-balanced join algorithm on intervals of distinct letters."""
from collections import Counter
from random import Random

from check_thirds import balance, prefix, verify


class Piece:
    def __init__(self, start, length, children=()):
        self.start = start
        self.n = length
        self.children = children


def combine(a, b, reverse):
    if reverse:
        a, b = b, a
    assert a.start + a.n == b.start
    assert 3 * max(a.n, b.n) <= 7 * min(a.n, b.n)
    return Piece(a.start, a.n + b.n, (a, b))


def divide(start, n, kind, rng):
    if n == 1:
        return Piece(start, n)
    p = (3 * n + 9) // 10
    q = n - p
    h = (n // 2, p, q, rng.randint(p, q), rng.choice((p, q)))[kind] if rng else n // 2
    a = divide(start, h, kind, rng)
    b = divide(start + h, n - h, kind, rng)
    return combine(a, b, False)


def children(t, reverse):
    return t.children[::-1] if reverse else t.children


def local(a, b, reverse, proof, counts):
    if a.n < b.n:
        a, b, reverse = b, a, not reverse
    if 3 * a.n <= 7 * b.n:
        return combine(a, b, reverse)
    assert 2 * a.n <= 5 * b.n
    if a.n + b.n <= 432:
        counts["short"] += 1
        return divide(min(a.start, b.start), a.n + b.n, 0, None)
    frontier = [a, b]
    while proof[0] != ".":
        v = proof[0]
        if isinstance(v, int):
            item = frontier[v]
            assert item.children
            frontier[v:v + 1] = children(item, reverse)
            proof = proof[1]
        else:
            p = prefix(t.n for t in frontier)
            proof = proof[1] if balance(p, *v) >= 0 else proof[2]

    def use(t):
        if isinstance(t, int):
            return frontier[t]
        return combine(use(t[0]), use(t[1]), reverse)

    counts["certificate"] += 1
    return use(proof[1])


def join(x, y, proof, counts):
    reverse = x.n > y.n
    if reverse:
        x, y = y, x
    path = []
    while 3 * y.n > 7 * x.n:
        y, z = children(y, reverse)
        path.append(z)
    top = combine(x, y, reverse)
    while path:
        c = path.pop()
        a, b = children(top, reverse)
        if 3 * top.n <= 7 * c.n:
            top = combine(top, c, reverse)
            counts[1] += 1
        elif 3 * (b.n + c.n) <= 7 * a.n:
            top = combine(a, combine(b, c, reverse), reverse)
            counts[2] += 1
        else:
            u, v = children(b, reverse)
            first = local(a, u, reverse, proof, counts)
            second = local(v, c, reverse, proof, counts)
            top = combine(first, second, reverse)
            counts[3] += 1
    return top


def main():
    rng = Random(73014)
    proof = verify()
    counts = Counter()

    def case(x, y, i, j, direct=False):
        a = divide(0, x, i, rng)
        b = divide(x, y, j, rng)
        if direct:
            result = local(a, b, False, proof, counts)
        else:
            result = join(a, b, proof, counts)
        assert result.start == 0 and result.n == x + y
        counts[0] += 1

    for x in range(1, 69):
        for y in range(1, 69):
            case(x, y, x % 5, y % 5)
    for p in (1, 2, 3, 4):
        for q in (1, 2, 3, 4):
            for x in (4, 40, 201, 421):
                for y in (7*x//3 + 1, 5*x//2):
                    case(y, x, p, q, True)
                    case(x, y, q, p, True)
            for x, y in ((31, 248), (248, 31), (1, 1987), (1987, 1)):
                case(x, y, p, q)
    for i in range(5):
        for j in (1, 2):
            a = divide(0, 735, i, rng)
            b = divide(735, 1000, j, rng)
            c = divide(1735, 735, i, rng)
            before = counts["certificate"]
            t = join(a, combine(b, c, False), proof, counts)
            assert t.start == 0 and t.n == 2470 and counts["certificate"] == before + 1
            counts[0] += 1
    print("cases, stages", *(counts[i] for i in range(4)))
    print("short, certificate", counts["short"], counts["certificate"])
    assert all(counts[i] > 0 for i in (1, 2, 3, "short", "certificate"))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
