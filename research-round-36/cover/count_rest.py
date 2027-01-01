"""通常の組数と残部の点数を変数にして、根別の式数を数え直す。"""

from collections import Counter
import sys


def multiply(f, g):
    z = Counter()
    for (i, j), a in f.items():
        for (k, l), b in g.items():
            if i+k <= 6 and j+l <= 15 and 2*(i+k)+j+l <= 23:
                z[i+k, j+l] += a*b
    return z


def lists(children):
    power = result = Counter({(0, 0): 1})
    while power:
        power = multiply(power, children)
        result += power
    return result


def count():
    pair, vertex = Counter({(1, 0): 1}), Counter({(0, 1): 1})
    s = q = Counter()
    for _ in range(26):
        h = q - multiply(vertex, lists(s))
        new_s = multiply(pair, multiply(lists(s), lists(s+s+h)))
        new_q = multiply(vertex, lists(s+q))
        if (s, q) == (new_s, new_q):
            return s, h
        s, q = new_s, new_q
    raise AssertionError("級数が安定しない")


def main():
    s, h = count()
    lines = iter(sys.stdin)
    assert next(lines).split()[0] == "profiles"
    for size in (4, 8, 12, 16, 20, 23):
        row = next(lines).split()
        assert row[:3] == ["size", str(size), "outputs"] and int(row[3]) > 0
    total = 0
    for p, r, target in ((4, 15, 4), (4, 14, 4), (5, 12, 4),
                         (6, 10, 4), (5, 13, 5), (6, 11, 5)):
        data = list(map(int, next(lines).split()))
        assert len(data) == 12 and data[:3] == [p, r, target]
        for i, expected in zip((3, 6, 9), (s[p, r], s[p, r], h[p, r])):
            roots, minimum, expressions = data[i:i+3]
            assert 0 < roots <= expressions == expected and minimum >= target
            total += expressions
        print(p, r, s[p, r], h[p, r])
    assert next(lines).strip() == "verified" and not list(lines)
    print("total", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assert を有効にすること")
    main()
