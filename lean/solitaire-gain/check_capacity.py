"""Exact schedules with prescribed source-free removals and tight inventory bounds."""
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import prod


def schedule(bound, word, order):
    """Backward recursion. Negative entries consume, the optional +1 gives a unit."""
    deletions = {i for i, row in enumerate(word) if 1 not in row}
    assert set(order) == deletions
    full = (1 << len(word))-1

    @cache
    def visit(s, todo):
        if todo == 0:
            return True
        first = next((i for i in order if todo >> i & 1), None)
        for i, row in enumerate(word):
            if not todo >> i & 1 or i in deletions and i != first:
                continue
            t = tuple(a+b for a, b in zip(s, row))
            if all(0 <= x <= m for x, m in zip(t, bound)) and visit(t, todo ^ (1 << i)):
                return True
        return False

    return lambda s: visit(s, full)


def closed(word, d):
    active = {j for j in range(d) if any(r[j] for r in word)}
    out = []
    for k in range(1, len(active)+1):
        for t in combinations_of(active, k):
            if any(u <= t for u in out):
                continue
            if all(not any(r[j] < 0 for j in t) or any(r[j] == 1 for j in t)
                   for r in word):
                out.append(t)
    return out


def combinations_of(active, k):
    from itertools import combinations
    for t in combinations(active, k):
        yield set(t)


def check(b, limit):
    d = len(b)
    rows = sorted(r for r in product(*(range(-m, 2) for m in b))
                  if min(r) < 0 and r.count(1) <= 1)
    states = list(product(*(range(m+1) for m in b)))
    cases = starts = orders = 0
    for k in range(limit+1):
        for base in combinations_with_replacement(rows, k):
            need = [-sum(r[j] for r in base) for j in range(d)]
            if min(need) < 0 or k+sum(need) > limit:
                continue
            word = base+tuple(tuple(int(i == j) for i in range(d))
                              for j in range(d) for _ in range(need[j]))
            cases += 1
            tight = tuple(max([1]+[-r[j] for r in word]) for j in range(d))
            parts = closed(word, d)
            good = {s for s in states if all(any(s[j] for j in t)
                    and any(s[j] < b[j] for j in t) for t in parts)}
            groups = set().union(*parts)
            expected = prod(b[j]+1 for j in range(d) if j not in groups)
            expected *= prod(prod(b[j]+1 for j in group)-2 for group in parts)
            assert len(good) == expected
            starts += len(good)
            for order in permutations(i for i, r in enumerate(word) if 1 not in r):
                hit = schedule(b, word, order)
                assert {s for s in states if hit(s)} == good
                small = schedule(tight, word, order)
                # Shift to a box of minimum side lengths containing s.
                for s in good:
                    choices = [range(max(0, x-m+r), min(x, r)+1)
                               for x, m, r in zip(s, b, tight)]
                    assert any(small(p) for p in product(*choices))
                orders += 1
    print("capacity", b, limit, "words", cases, "starts", starts, "orders", orders)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    check((2, 3), 8)
    check((1, 2, 2), 5)
    check((1, 1, 1), 6)
