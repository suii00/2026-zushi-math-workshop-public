"""Compare direct search output with the structural families of HoleTightTree.md."""
from collections import Counter
from math import comb
import sys


def node(*children):
    return "(" + "".join(sorted(children)) + ")"


def rooted(leaves, *trees):
    return node(*([node()] * leaves), *trees)


def chain(counts):
    t = rooted(counts[1], rooted(counts[0]))
    for leaves in counts[2:]:
        t = rooted(leaves, node(t))
    return t


def predict(n):
    if n >= 3:
        yield 1, node(rooted(n - 2))
    for u in range(1, n - 3):
        yield 2, rooted(u, rooted(n - 2 - u))
    for u in range(2, (n - 3) // 2 + 1):
        yield 2, node(rooted(u), rooted(n - 3 - u))
    for q in range(3, n // 2 + 1):
        def subsets(left, chosen):
            j = len(chosen) + 1
            if j == q:
                if left >= 2:
                    yield chain(chosen + [left])
                return
            minimum = 2 if j <= 2 or chosen[-1] == 1 else 1
            if q == 3 and j == 2:
                yield from subsets(left, chosen + [0])
            for m in range(minimum, left + 1):
                yield from subsets(left - m, chosen + [m])
        for t in subsets(n - (2 * q - 2), []):
            yield q, t


def verify(stream):
    actual = set()
    ranks = Counter()
    n = 2
    total = 0
    for line in stream:
        kind, order, count, word = line.split()
        assert int(order) == n
        if kind == "tree":
            row = (int(count), word)
            assert row not in actual
            actual.add(row)
            ranks[row[0]] += 1
        else:
            assert kind == "summary" and len(actual) == int(word)
            expected = set(predict(n))
            assert actual == expected, (n, actual - expected, expected - actual)
            for q in range(4, n // 2 + 1):
                count_q = sum(comb(q - 2 - j, j) * comb(n - 3 * q + 1, q - j - 1)
                              for j in range(q - 1) if 2 * j <= q - 2 and n >= 3 * q - 1)
                assert sum(k == q for k, _ in actual) == count_q
            total += int(count)
            n += 1
            actual.clear()
    assert n == 19 and not actual
    print("trees", total, "equal", sum(ranks.values()), "by cover", dict(sorted(ranks.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify(sys.stdin)
