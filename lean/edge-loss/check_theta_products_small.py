"""Concrete play and a separate search for balanced groups in ThetaProducts.md."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import sys

from check_rank_three_small import WORDS, PAIRS, exact, graphs
from check_two_theta_small import join, load, noncactus


GROUPS = (
    ("D", "UC"),
    ("DL", "UCU"),
    ("DD", "UCUC"),
    ("U", "DL", "UC"),
    ("U", "DC", "UCD"),
    ("D", "D", "UCUC"),
    ("D", "U", "U", "UC", "DLC"),
)


def possible(words):
    """Can these words be exhausted with a vacant centre at both ends?"""
    @cache
    def finish(left):
        if not any(left):
            return True
        for a, word in enumerate(left):
            if not word.startswith("U"):
                continue
            full = list(left)
            full[a] = word[1:]
            for b, drop in enumerate(full):
                rest = full.copy()
                rest[b] = drop[1:]
                if drop.startswith("L") and finish(tuple(rest)):
                    return True
                if drop.startswith("D"):
                    for c, fill in enumerate(full):
                        if b != c and fill.startswith("C"):
                            moved = rest.copy()
                            moved[c] = fill[1:]
                            if finish(tuple(moved)):
                                return True
        return False

    return finish(words)


def patterns():
    for size in range(1, 6):
        for words in combinations_with_replacement(WORDS[1:], size):
            letters = "".join(words)
            if (letters.count("C") == letters.count("D")
                    and letters.count("U") == letters.count("L")+letters.count("C")
                    and possible(words)):
                yield words


# A lower bound for a sum may replace any two individual terms by the
# corresponding saved pair. A vacant-root term is valid without a restriction.
@cache
def scores(words):
    if not words:
        return {()}
    a = WORDS.index(words[0])
    terms = {(2*a,)+tail for tail in scores(words[1:])}
    for j, w in enumerate(words[1:], 1):
        b = WORDS.index(w)
        for k, (u, v) in enumerate(PAIRS, 2*len(WORDS)):
            if sorted((a, b)) == sorted((u//2, v//2)):
                terms.update((k,)+tail for tail in scores(words[1:j]+words[j+1:]))
    return terms


def works(row, words):
    return any(sum(row[i] for i in indices) >= 0 for indices in scores(words))


def cover_search(rows):
    """Minimum sum of group sizes minus one, for these rows and at most five words."""
    assert all(possible(words) for words in GROUPS)
    values = [r[1:] for r in rows if r[1] == -1000]
    assert all(any(works(row, words) for words in GROUPS) for row in values)
    covers = []
    for words in patterns():
        mask = sum(1 << j for j, row in enumerate(values) if works(row, words))
        if mask:
            covers.append((len(words)-1, mask))
    short = 0
    keep = []
    for fee, mask in sorted(covers, key=lambda v: (v[0], -v[1].bit_count())):
        if fee < 4:
            short |= mask
        if not any(mask & ~s == 0 for _, s in keep):
            keep.append((fee, mask))
    need = sorted({sum(1 << i for i, (_, mask) in enumerate(keep) if (mask >> j) & 1)
                   for j in range(len(values))}, key=int.bit_count)
    assert need and need[0]
    need = [s for i, s in enumerate(need) if not any(x & ~s == 0 for x in need[:i])]

    best = sum(len(w)-1 for w in GROUPS)

    def search(left, fee):
        nonlocal best
        if not left:
            best = min(best, fee)
            return
        options = left[0]
        while options:
            chosen = options & -options
            options -= chosen
            cost = fee + keep[chosen.bit_length()-1][0]
            if cost < best:
                search([s for s in left if not s & chosen], cost)

    search(need, 0)
    print("active schedules", len(covers), "undominated", len(keep), "constraints", len(need))
    print("shortfalls through four", len(values)-short.bit_count(), "minimum remainder", best)
    assert best == 13


def examples():
    point = 1, [], 0
    edge = 2, [(0, 1)], 0
    triangle = 3, [(0, 1), (1, 2), (2, 0)], 0
    diamond = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    blocks = [(4, diamond, i) for i in (0, 2)]
    for x, y, z in product(blocks, repeat=3):
        yield "chain", join(x, join(y, z))
        yield "middle", join(join(y, x), z)
        yield "fork", join(join(join(point, x), y), z)
    for x, y in product(blocks, repeat=2):
        for core in (point, edge, triangle):
            yield "outer", join(point, join(join(core, x), y))
            yield "inner", join(x, join(core, join(edge, y)))


def check(lines):
    values = list(lines)
    test = load(iter(values))
    rows = [tuple(map(int, line.split())) for line in values[1:]]
    assert len(rows) == int(values[0])
    cover_search(rows)
    count = Counter()

    def verify(t, fields, kind, degree):
        test(t, fields)
        assert any(works(fields, row) for row in GROUPS)
        if not t or degree >= 2:
            assert any(fields[2*i] > 5*(w.count("C")+w.count("L")-w.count("U"))
                       for i, w in enumerate(WORDS))
        count[kind] += 1

    for n, edges in graphs(7):
        rank = len(edges)-n+1
        if rank > 2:
            continue
        kind = "theta" if noncactus(n, edges) else "cactus"
        for x, (t, fields) in enumerate(exact(n, edges)):
            verify(t, fields, kind, sum(x in e for e in edges))
    for kind, (n, edges, x) in examples():
        order = list(range(n))
        order[0], order[x] = x, 0
        relabeled = [(order[a], order[b]) for a, b in edges]
        verify(*next(exact(n, relabeled)), kind, sum(x in e for e in edges))
    print("examples", sorted(count.items()), "total", count.total(), "fields", 40*count.total())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(sys.stdin)
