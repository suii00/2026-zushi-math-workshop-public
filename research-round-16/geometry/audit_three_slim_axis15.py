"""Check the contact reduction for a one-old four-new axis with three slim triples."""
from collections import Counter
from itertools import combinations, product

from audit_low_usefulness import LINES, RICH, meet
from sixteen_two_slim15 import SLIM, rare_crossings, rich_through


def members(mask):
    return set(i for i in range(4) if mask & (1 << i))


def intersection_patterns():
    subsets = [members(m) for m in range(16) if len(members(m)) >= 2]
    for n in range(1, 7):
        for points in combinations(subsets, n):
            if any(len(a & b) >= 2 for a, b in combinations(points, 2)):
                continue
            single = tuple(r-sum(j in p for p in points) for j, r in enumerate((3, 3, 3, 4)))
            union = len(points)+sum(single)
            if min(single) >= 0 and union <= 8:
                yield points, single, union


def main():
    rare = rare_crossings()
    incidences = {}
    for a, b in combinations(SLIM, 2):
        p = meet(LINES[a], LINES[b])
        if p:
            assert len(rich_through(p)) <= 1
            assert not rich_through(p) or (a not in rare and b not in rare)
            incidences.setdefault(p, set()).update((a, b))
    assert all(len(axes & rare.keys()) < 2 for axes in incidences.values() if len(axes) >= 3)
    counts = Counter()
    for points, single, union in intersection_patterns():
        counts['incidence patterns', union] += 1
        for rare_bits in range(8):
            rare_lines = members(rare_bits)
            slim_sets = [p - {3} for p in points]
            if any(len(s) == 3 and len(s & rare_lines) >= 2 for s in slim_sets):
                continue
            for rich in product((0, 1), repeat=len(points)):
                if any(d and len(s) >= 2 and s & rare_lines for s, d in zip(slim_sets, rich)):
                    continue
                # At a Q/slim contact Q could have degree two in the general
                # catalogue. When all three slim lines are ordinary this is impossible.
                bonus = sum(single[i] > 0 for i in rare_lines)
                cap = 2*(8-union)+sum(single)+sum(rich)+bonus
                if cap >= 8:
                    counts['passing degree patterns', union] += 1
                    known = [k for k, (p, s, d) in enumerate(zip(points, slim_sets, rich))
                             if 3 in p and (len(s) >= 2 or d)]
                    assert len(known) >= 2
                    assert any(rich[k] for k in known)
                if not rare_lines and not any(len(s) == 3 or (len(s) >= 2 and d)
                                              for s, d in zip(slim_sets, rich)):
                    # For the separate initial triple filter Q may have up to
                    # two rich-rich contacts, which must use Q-only slots.
                    assert cap+min(2, single[3]) < 8
    print('distinct slim intersections and triple-or-higher crossings',
          len(incidences), sum(len(v) >= 3 for v in incidences.values()))
    print(sorted(counts.items(), key=str))


if __name__ == '__main__':
    main()
