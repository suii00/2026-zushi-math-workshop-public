"""Integer verification of the low-useful-triple geometry obstruction."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "research-round-6/geometry/OldLines15.lean"
OLD = tuple(tuple(map(int, p)) for p in
            re.findall(r"⟨(-?\d+),(-?\d+),(\d+)⟩", SOURCE.read_text()))
OLD_SET = frozenset(OLD)
DELETIONS = tuple(combinations(range(21), 3))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    coords = (b*f - c*e, c*d - a*f, a*e - b*d)
    scale = gcd(*coords)
    if not scale:
        return None
    if next(c for c in reversed(coords) if c) < 0:
        scale = -scale
    return tuple(c // scale for c in coords)


@cache
def meet(l, m):
    p = cross(l, m)
    if p and p[2] and p not in OLD_SET:
        return p


def side(line, p):
    value = sum(x*y for x, y in zip(line, p))
    return (value > 0) - (value < 0)


LINES = tuple(sorted({cross(p, q) for p, q in combinations(OLD, 2)}))
ON = tuple(tuple(j for j, p in enumerate(OLD) if side(l, p) == 0) for l in LINES)
RICH = tuple(i for i, on in enumerate(ON) if len(on) >= 3)


@cache
def signs(p):
    return tuple(side(l, p) for l in LINES)


OLD_SIGNS = tuple(map(signs, OLD))
BASE = tuple(map(sum, zip(*OLD_SIGNS)))


def population(mask):
    return bin(mask).count("1")


def bits(indices):
    return sum(1 << i for i in indices)


@cache
def possible(n, score, new):
    # Put the new collinear points in every possible split about the pivot.
    # The old points are in lexicographic order, which follows one ray order.
    return tuple(rank for rank in range(n) if any(
        abs(2*(rank+a) - (n+new-1)) > abs(score + 2*b - (6-new)) >= 3
        for a in range(new+1) for b in range(7-new)
    ))


def geometry_profile(deleted):
    keep = ((1 << 21) - 1) ^ bits(deleted)
    potentials = [[], [], [], []]
    active = []
    for i, base in enumerate(BASE):
        order = [j for j in ON[i] if keep & (1 << j)]
        if len(order) <= 1:
            continue
        score = base - sum(OLD_SIGNS[j][i] for j in deleted)
        active.append((i, score))
        for r in range(4):
            cover = bits(order[k] for k in possible(len(order), score, r))
            if cover:
                potentials[r].append((i, cover))
    hard = keep
    for i, cover in potentials[0] + potentials[1]:
        hard &= ~cover
    pairs = {i: cover & hard for i, cover in potentials[2] if cover & hard}
    triples = {i: cover & hard for i, cover in potentials[3] if cover & hard}
    assert all(i in RICH and population(c) <= 2 for i, c in pairs.items())
    assert all(population(c) <= 2 for c in triples.values())
    return hard, pairs, triples, active


@cache
def intersection_patterns(indices, required):
    incidences = {}
    for i, j in combinations(range(len(indices)), 2):
        if (p := meet(LINES[indices[i]], LINES[indices[j]])):
            incidences[p] = incidences.get(p, 0) | (1 << i) | (1 << j)
    # Any unchosen intersection is unavailable to a free point of multiplicity 1.
    # Sort by identifier rather than by degree and bound the extra incidences
    # using the largest remaining degrees, independently of the traversal order.
    points = tuple(sorted(incidences))
    spins = [incidences[p] for p in points]
    extra_bound = [
        tuple(sum(sorted((population(m)-1 for m in spins[i:]), reverse=True)[:n])
              for n in range(7))
        for i in range(len(spins)+1)
    ]
    out = []

    def cover(start, chosen, demand):
        free = 6 - len(chosen)
        missing = sum(demand)
        if missing <= free:
            out.append((chosen, demand))
        if free == 0 or missing > free + extra_bound[start][free]:
            return
        zero = bits(j for j, d in enumerate(demand) if not d)
        for i in range(start, len(points)):
            mask = spins[i]
            if not mask & zero:
                debit = tuple(d - bool(mask & (1 << j)) for j, d in enumerate(demand))
                cover(i+1, chosen+(points[i],), debit)

    cover(0, (), required)
    return tuple(out)


@cache
def fixed_signs(points):
    return tuple(map(sum, zip(*(signs(p) for p in points))))


@cache
def moving_patterns(i):
    # A one-dimensional sign arrangement on the supporting line.
    a, b, c = LINES[i]
    px, py = (Fraction(-c, a), Fraction(0)) if a else (Fraction(0), Fraction(-c, b))
    cuts = sorted({
        -(u*px+v*py+w) / (u*b - v*a)
        for u, v, w in LINES if u*b != v*a
    })
    sample = [cuts[0]-1, *cuts, cuts[-1]+1]
    sample.extend((u+v)/2 for u, v in zip(cuts, cuts[1:]))
    out = []
    for t in sample:
        x, y = px+b*t, py-a*t
        z = lcm(x.denominator, y.denominator)
        out.append(signs((int(x*z), int(y*z), z)))
    return tuple(out)


def passes_old(points, moving, active):
    shifts = fixed_signs(points)
    scores = [(i, score + shifts[i]) for i, score in active]
    if moving is None:
        return all(abs(score) >= 3 for _, score in scores)
    if any(abs(score) <= 1 for _, score in scores):
        return False
    return any(all(abs(score+vector[i]) >= 3 for i, score in scores)
               for vector in moving_patterns(moving))


def min_balance(points):
    return min(abs(sum(side(l, p) for p in points))
               for l in {cross(p, q) for p, q in combinations(points, 2)})


def low_usefulness():
    supports, placements, survivors = Counter(), Counter(), Counter()
    for dead in DELETIONS:
        hard, pair, triple, active = geometry_profile(dead)
        count = population(hard)
        assert count >= 12
        if count > 14:
            continue
        for n in (5, 6):
            if n == 5 and count != 12:
                continue
            indices = [i for i, m in pair.items() if n == 6 or population(m) == 2]
            for chosen in combinations(indices, n):
                left = hard
                for i in chosen:
                    left &= ~pair[i]
                if population(left) > 2:
                    continue
                completing = tuple(i for i, m in triple.items()
                                   if i not in chosen and left & ~m == 0)
                if n == 6:
                    extensions = ((),) if not left or completing else ()
                    demand = (2,) * 6
                else:
                    extensions = tuple((i,) for i in completing) if population(left) == 2 else ()
                    demand = (2,) * 5 + (3,)
                for extra in extensions:
                    supports[count, n] += 1
                    lines = chosen + extra
                    for points, need in intersection_patterns(lines, demand):
                        free = 6-len(points)
                        placements[count, n] += 1
                        assert free <= int(n == 6) and sum(need) == free
                        moving = lines[need.index(1)] if free else None
                        if passes_old(points, moving, active):
                            full = tuple(p for i, p in enumerate(OLD) if i not in dead) + points
                            balance = min_balance(full) + free
                            assert balance <= 2
                            survivors[count, n, free, balance] += 1
    assert supports == {(12, 5): 3765, (12, 6): 55403, (14, 6): 306}
    assert placements == {(12, 5): 477, (12, 6): 71341, (14, 6): 384}
    assert survivors == {(12, 6, 0, 0): 7, (12, 6, 1, 2): 48}
    print("independent integer support counts", sorted(supports.items()))
    print("independent intersection patterns", sorted(placements.items()))
    print("remaining by (hard, pairs, free, witness upper bound)", sorted(survivors.items()))


if __name__ == "__main__":
    low_usefulness()
