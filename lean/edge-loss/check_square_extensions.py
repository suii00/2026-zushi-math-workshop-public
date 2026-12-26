"""Check restricted terminals on trees of five-vertex blocks, no unary nodes."""

from collections import deque
from functools import cache
from itertools import product

WORDS = "D U DC DD DL DU UC UD UL UCC UCD UCL UCU UCUC UCLU DUC DUCD".split()
PREFIX = set(WORDS) | {""}
BLOCKS = """
01 -----2-2------1-1
01 ---101-11-----0-0
11 -1--0010--0----0-
01 -1-0-0-00-00-----
01 -2--01-1--10--0-0
11 -2--01-1--10--010
10 00----0--0--00---
11 01--0-1--00-00---
01 01-0-010--0-1----
11 010--000-00-11-0-
11 010--010--0----0-
11 10-0--0--0-000---
"""
OTHER_GROUPS = """
01 -------2----2-2-2
11 -0-0-0000-0000-0-
01 -2-1---2--2-22121
11 -2-1--2---112121-
01 -2-2------2------
11 -2-2--2---2222-2-
11 000--000000-00000
11 12---212212-21121
11 12-2-212--2-22121
11 2--2--222-2-2--22
01 2--2-222--2-2---2
11 2-2--222222-22-22
01 21-1--2210212-211
11 22-2-222--2--2222
11 22-22-22--2-22222
"""


def tables(text):
    for line in text.strip().splitlines():
        flags, scores = line.split()
        assert len(flags) == 2 and set(flags) <= set("01")
        assert len(scores) == len(WORDS) and set(scores) <= set("-012")
        values = {w: int(v) for w, v in zip(WORDS, scores) if v != "-"}
        yield int(flags[0]), int(flags[1]), values


def covered(family, root, strict, values):
    return any(r == root and s == strict and
               all(values.get(w, -1) >= v for w, v in cert.items())
               for r, s, cert in family)


@cache
def shuffles(a, b):
    if not a or not b:
        return {a + b}
    words = {a[0] + t for t in shuffles(a[1:], b)}
    words.update(b[0] + t for t in shuffles(a, b[1:]))
    if (a[0], b[0]) in (("C", "D"), ("D", "C")):
        words.update("L" + t for t in shuffles(a[1:], b[1:]))
    return words


@cache
def shorten(w):
    words = {w} if w in WORDS else set()
    for i in range(len(w) - 1):
        if w[i:i+2] not in ("UL", "LU"):
            continue
        need_full = w[i] == "L"
        before = i > 0 and (w[i-1] == "U") == need_full
        after = i+2 < len(w) and (w[i+2] != "U") == need_full
        if before or after:
            words.update(shorten(w[:i] + w[i+2:]))
    return words


@cache
def merge_words(a, b):
    return set().union(*(shorten(w) for w in shuffles(a, b)))


def check_groups(blocks, groups):
    for (r, _, x), (s, _, y) in product(groups, blocks):
        available = {}
        for a, b in product(x, y):
            for w in merge_words(a, b):
                available[w] = max(available.get(w, -1), x[a] + y[b])
        assert covered(groups, r | s, 1, available)


def edges(square):
    base = [(0, 1), (1, 2), (1, 3), (3, 4)]
    return base + ([(2, 4)] if square else [])


def transitions(square, leaf):
    # Require occupied bits, require holes, cost charged to this block,
    # then additions to the outer word and the two group words.
    directed = edges(square) + [(v, u) for u, v in edges(square)]
    for i, j in directed:
        for a, k in directed:
            if a == j and k != i:
                yield (1 << i) | (1 << j), 1 << k, 1, "", "", ""
    yield 1, 0, 1, "D", "", ""
    yield 0, 1, 0, "C", "", ""
    yield 3, 0, 1, "U", "", ""
    yield 1, 2, 1, "L", "", ""
    if leaf:
        return
    for flip in (False, True):
        def step(take, fill, cost, left, right=""):
            if flip:
                left, right = right, left
            return take, fill, cost, "", left, right

        yield step(0, 16, 0, "U")
        yield step(16, 0, 0, "L")
        yield step(16, 0, 0, "D", "C")
        for i, j in directed:
            if j == 4:
                yield step(16, 1 << i, 0, "D")
                yield step(16 | (1 << i), 0, 1, "C")


def rules(square, leaf):
    moves = list(transitions(square, leaf))
    start = (31, "", "", "")
    queue = deque([start])
    costs = {start: 0}
    while queue:
        state = queue.popleft()
        m, w, a, b = state
        for take, fill, price, e, f, g in moves:
            if m & take != take or m & fill:
                continue
            if w+e not in PREFIX or a+f not in PREFIX or b+g not in PREFIX:
                continue
            new = (m ^ take ^ fill, w+e, a+f, b+g)
            price += costs[state]
            if new not in costs or costs[new] > price:
                costs[new] = price
                queue.append(new)
    targets = {t: [] for t in range(32)
               if all(not (t >> u & t >> v & 1) for u, v in edges(square))}
    for (m, w, a, b), price in costs.items():
        if not w or (not leaf and not (a and b)):
            continue
        for t in targets:
            if m & t == m:
                targets[t].append((w, a, b, 6 - t.bit_count() - price))
    return targets


def check_blocks(blocks, groups, square, leaf):
    count = 0
    empty = [(0, 0, {"": 0})]
    left, right = (empty, empty) if leaf else (groups, blocks)
    for t, cases in rules(square, leaf).items():
        for (r, p, x), (s, q, y) in product(left, right):
            if t & 16 and (r or s):
                continue
            count += 1
            available = {}
            for w, a, b, gain in cases:
                if a in x and b in y:
                    available[w] = max(available.get(w, -1), x[a] + y[b] + gain)
            strict = p or q or t.bit_count() < 3
            assert covered(blocks, t & 1, strict, available)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    one = list(tables(BLOCKS))
    all_groups = one + list(tables(OTHER_GROUPS))
    for _, flag, row in one:
        assert max(row.values()) >= flag
    check_groups(one, all_groups)
    print("blocks", len(one), "groups", len(all_groups),
          "merges", len(one) * len(all_groups))
    print("leaves", check_blocks(one, all_groups, True, True))
    for diagonal in (False, True):
        print("square", diagonal, "checks", check_blocks(one, all_groups, diagonal, False))
