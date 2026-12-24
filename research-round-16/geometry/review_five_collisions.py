"""Check axes through the old pivot and a coincidence of two transverse arms."""
from collections import Counter
from itertools import combinations

from seven_five_collinear15 import (DELETIONS, LINES, OLD, OLD_SET, cross, meet, pencils,
                                    pivot_profile, population, side)


def critical_axes(pivot, outsiders, lines):
    hits = {meet(a, b) for a, b in combinations(lines, 2)}
    return {cross(pivot, hit) for hit in hits if hit is not None and hit not in outsiders}


def on_one_ray(points, pivot):
    coordinate = next(i for i in (0, 1)
                      if any(p[i]*pivot[2] != pivot[i]*p[2] for p in points))
    distances = [p[coordinate]*pivot[2] - pivot[coordinate]*p[2] for p in points]
    return min(distances) > 0 or max(distances) < 0


def worst_case_bound(fixed, free):
    # Even letting all free points contribute in the same direction gives this bound.
    lines = {cross(p, q) for p, q in combinations(fixed, 2)}
    return min(abs(sum(side(line, p) for p in fixed)) for line in lines) + free


def main():
    origin, arms = pencils()
    choices = [(other, tuple(arms[origin] | through)) for other, through in arms.items()
               if len(arms[origin] | through) == 5]
    counts = Counter()
    for deleted in DELETIONS:
        hard, supports, _ = pivot_profile(deleted)
        if population(hard) != 11:
            continue
        old = tuple(p for i, p in enumerate(OLD) if i not in deleted)
        for other, chosen in choices:
            left = hard
            for i in chosen:
                left &= ~supports.get(i, 0)
            if population(left) != 1:
                continue
            pivot = OLD[left.bit_length()-1]
            lines = tuple(LINES[i] for i in chosen)
            if any(not side(line, pivot) for line in lines):
                continue
            counts['pencils'] += 1
            outsiders = (origin, other)
            for axis in critical_axes(pivot, outsiders, lines):
                counts['critical axes'] += 1
                if any(not side(axis,p) for p in (OLD_SET-{pivot}) | set(outsiders)):
                    continue
                points = {meet(axis, line) for line in lines}
                if None in points:
                    continue
                counts['eligible axes'] += 1
                if not on_one_ray(points, pivot):
                    continue
                counts['same ray'] += 1
                fixed = old + outsiders + tuple(points)
                free = 5-len(points)
                assert 1 <= free <= 2
                bound = worst_case_bound(fixed, free)
                assert bound <= 2, (deleted, pivot, other, axis, points, bound)
                counts['fixed witness'] += 1
    print(dict(counts))
    assert counts == {'pencils':84, 'critical axes':336, 'eligible axes':336,
                      'same ray':288, 'fixed witness':288}


if __name__ == "__main__":
    main()
