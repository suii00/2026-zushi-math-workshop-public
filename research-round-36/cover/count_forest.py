"""順序付き生成式の別計数と、開いた各式の黒黒辺の選び方の数。"""

from collections import Counter
from itertools import islice
from math import comb, prod
from pathlib import Path
import sys


# Exponents of number of vertices, outside pairs and finished trees.
def mul(a, b):
    result = Counter()
    for (n, p, r), v in a.items():
        for (m, q, s), w in b.items():
            if n+m <= 25 and p+q <= 9 and r+s <= 3:
                result[n+m, p+q, r+s] += v*w
    return result


def stars(a):
    tmp = result = Counter({(1, 0, 0): 1})
    while tmp:
        tmp = mul(tmp, a)
        result += tmp
    return result


def count():
    pair = Counter({(0, 1, 0): 1})
    finish = Counter({(0, 0, 1): 1})
    s = h = y = z = Counter()
    for _ in range(28):
        f = mul(finish, h+z)
        new_s = mul(pair, mul(stars(s+s+f), stars(s)))
        q = stars(s+f+y)
        new_h = q - stars(s+f)
        new_y = mul(stars(s+mul(finish, h)), q)
        new_z = mul(y, q)
        if (s, h, y, z) == (new_s, new_h, new_y, new_z):
            return s+s+f
        s, h, y, z = new_s, new_h, new_y, new_z
    raise AssertionError("級数が安定しない")


def choices(word, n, h, trees):
    """内部辺のみを使い、グループごとの黒点数から選択数を復元。"""
    assert len(word) == 3*n-2
    black, white = Counter(), Counter()
    stack = []
    group = -1
    pairs = 0
    for pos, c in enumerate(word):
        if c in "0123":
            assert stack
            pairs += c == "1"
        elif c == ")":
            stack.pop()
        else:
            assert c in "bwjx"
            if pos and word[pos-1] == "2":
                i = stack[-1]
                assert i >= 0 and c in "jx"
            elif c in "jx":
                group += 1
                i = group
            else:
                i = -1
            if c in "jx":
                (black if c == "j" else white)[i] += 1
            stack.append(i)
    assert len(stack) == 1 and pairs == h
    assert group+1 == len(black) == len(white) == trees
    assert all(black[i] == white[i]+1 for i in black)
    assert sum(black.values())+sum(white.values())+2*pairs == n
    return prod(comb(x, 2) for x in black.values())


def check(generation, replay):
    data = generation.read_text().splitlines()
    got = iter(replay.read_text().splitlines())
    n, total = map(int, next(got).split())
    assert n in (20, 24, 25) and 0 < total <= 100000
    trees, target, last = {20: (2, 5, 7), 24: (2, 6, 9), 25: (3, 6, 8)}[n]
    expressions = count()
    assert len(data) == total+last and len(set(data[:total])) == total
    size, num, threshold, products, history = map(int, data[total].split()[1:])
    assert data[total].startswith("forest ") and products > history > 0
    assert (size, num, threshold) == (n, trees, target)
    boards, plans, sums = Counter(), Counter(), Counter()
    for line in islice(data, total):
        p, word = line.split()
        h = int(p)
        assert 2 <= h <= last
        boards[h] += choices(word, n, h, trees)
        plans[h] += 1
    for h in range(2, last+1):
        p, roots, ways, low, unresolved, opened = map(int, data[total+h-1].split())
        j, checks, chords, visits = map(int, next(got).split())
        assert h == j == p and expressions[n, h, trees] == ways
        assert 0 <= low <= roots <= ways and roots > 0
        assert 0 <= opened <= unresolved <= ways
        assert opened == plans[h] == checks <= chords == boards[h] <= visits
        sums.update(ways=ways, low=low, opened=opened, chords=chords, visits=visits)
    assert next(got) == "verified" and not list(got)
    print(n, *(sums[k] for k in ("ways", "low", "opened", "chords", "visits")))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("python3.12 -B count_forest.py generation.txt replay.txt")
    check(Path(sys.argv[1]), Path(sys.argv[2]))
