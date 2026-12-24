"""Exact fixed-line sign constraints for several intersections with one moving line."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def raw_cross(p, q):
    x, y, z = p
    a, b, c = q
    return y*c-z*b, z*a-x*c, x*b-y*a


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def sign(x):
    return (x > 0) - (x < 0)


def representatives(cuts):
    ordered = sorted(cuts)
    if not ordered:
        return (Fraction(0),)
    return (*ordered, ordered[0]-1, ordered[-1]+1,
            *((a+b)/2 for a, b in zip(ordered, ordered[1:])))


def row_mask(total, jumps, full, minimum):
    mask, start = 0, 0
    for event, jump in sorted(jumps.items()):
        if abs(total) >= minimum:
            mask |= (1 << event) - (1 << start)
        if abs(total+jump) >= minimum:
            mask |= 1 << event
        total += 2*jump
        start = event+1
    if abs(total) >= minimum:
        mask |= full - ((1 << start)-1)
    return mask


def direction_mask(t, denominators, rows, graphs, minimum):
    signs = [sign(a*t+b) for a, b in denominators]
    if not all(signs):
        return False
    evaluations = {g: g[0]*t+g[1] for g in graphs}
    cells = {y: 2*i+1 for i, y in enumerate(sorted(set(evaluations.values())))}
    full = (1 << (2*len(cells)+1)) - 1
    possible = full
    for score, terms in rows:
        total, jumps = score, defaultdict(int)
        for (a, b, g), direction in zip(terms, signs):
            if g is None:
                total += direction*sign(a*t+b)
            else:
                jump = direction*a
                start = cells[evaluations[g]]
                jumps[start] += jump
                total -= jump
        possible &= row_mask(total, jumps, full, minimum)
        if not possible:
            return False
    return True


def chart_possible(carriers, profile, constant, parameter, offset, minimum):
    vectors = tuple((raw_cross(line, parameter), raw_cross(line, constant), raw_cross(line, offset))
                    for line in carriers)
    assert all(c[2] == 0 for _, _, c in vectors)
    denominators = tuple((a[2], b[2]) for a, b, _ in vectors)
    if any(not a and not b for a, b in denominators):
        return False, 0
    cuts = {Fraction(-b, a) for a, b in denominators if a}
    rows, graphs = [], set()
    for line, score in profile:
        if abs(score) >= minimum+len(carriers):
            continue
        terms = []
        for a, b, c in vectors:
            x, y, w = (dot(line, t) for t in (a, b, c))
            if w:
                graph = Fraction(-x, w), Fraction(-y, w)
                graphs.add(graph)
                terms.append((sign(w), 0, graph))
            else:
                if x:
                    cuts.add(Fraction(-y, x))
                terms.append((x, y, None))
        rows.append((score, terms))
    for (a, b), (c, d) in combinations(sorted(graphs), 2):
        if a != c:
            cuts.add((d-b)/(a-c))
    samples = representatives(cuts)
    return any(direction_mask(t, denominators, rows, graphs, minimum) for t in samples), len(samples)


def can_meet_fixed_lines(carriers, profile, minimum):
    """Allow all points on the carriers and test all dual chart cells exactly."""
    regular, cuts = chart_possible(carriers, profile, (0,-1,0), (1,0,0), (0,0,1), minimum)
    if regular:
        return True, cuts
    vertical, checked = chart_possible(carriers, profile, (1,0,0), (0,0,0), (0,0,-1), minimum)
    return vertical, cuts+checked


def can_meet_fixed_lines_in_pencil(anchor, carriers, profile, minimum):
    """Restrict the exact fixed-line test to lines through a finite anchor."""
    x, y, z = anchor
    regular, _ = chart_possible(carriers, profile, (0,-z,y), (z,0,-x), (0,0,0), minimum)
    if regular:
        return True
    vertical, _ = chart_possible(carriers, profile, (z,0,-x), (0,0,0), (0,0,0), minimum)
    return vertical
