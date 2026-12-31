"""At most three contacts on seven vertices, including the entry."""

from collections import Counter
from itertools import combinations

from check_seven import bits, perfect, play_from, six, subsets

P = 64
ALL = 127


def connected(g, u):
    assert u & P
    reached = P
    while True:
        before = reached
        for v in bits(before):
            reached |= g[v] & u
        if reached == before:
            return reached == u


def classify(g):
    play = play_from(g)
    first, second = set(), set()
    for u in range(P + 1, ALL):  # At least one unvisited vertex stays occupied.
        if not connected(g, u):
            continue
        failures = [x for x in subsets(u) if play(ALL ^ x) < 2]
        groups = [c for c in subsets(u) if c & P and 3 <= c.bit_count() <= 4]
        for q in bits(g[P] & u):
            # First edge P-q is marked. A good score is needed when q is occupied.
            if connected(g, u ^ q) and not any(x & P and not x & q for x in failures):
                first.update(groups)
            # The marked edge w-v is disjoint from P-q.
            rest = u ^ P ^ q
            for w in bits(rest):
                for v in bits(g[w] & rest):
                    if not connected(g, u ^ v):
                        continue
                    if not any(x & (P | q) and x & w and not x & v for x in failures):
                        second.update(groups)
    play.cache_clear()
    return first, second


def main():
    assert __debug__
    counts = Counter()
    boards = 0
    for g in six():
        for links in range(64):
            h = {v: m | (P if v & links else 0) for v, m in g.items()}
            h[P] = links
            if not all(perfect(h, ALL ^ v) for v in h):
                continue
            if all(m.bit_count() == 6 for m in h.values()):
                continue
            boards += 1
            first, second = classify(h)
            for size in (3, 4):
                for others in combinations(bits(63), size - 1):
                    contact = P | sum(others)
                    kind = 1 if contact in first else 2 if contact in second else 3
                    assert size == 4 or kind <= 2
                    counts[size, kind] += 1
    print("boards", boards)
    for size in (3, 4):
        print("contacts", size, *(counts[size, k] for k in (1, 2, 3)))
    example = dict(zip(bits(ALL), [126, 17, 9, 5, 3, 65, 33]))
    assert all(perfect(example, ALL ^ v) for v in example)
    a, b = classify(example)
    assert 114 not in a | b


if __name__ == "__main__":
    main()
