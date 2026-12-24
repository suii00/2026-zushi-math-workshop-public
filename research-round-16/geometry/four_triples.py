"""Exclude a complete quadrilateral of new points via its three opposite pairs."""
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-15/geometry"))
from generic15 import POINTS, ROWS, profiles, pivot_ranks


def primitive(v):
    scale = reduce(gcd, v)
    if not scale:
        return None
    if next(x for x in reversed(v) if x) < 0:
        scale = -scale
    return tuple(x // scale for x in v)


def cross(p, q):
    a, b, c = p
    x, y, z = q
    return primitive((b*z-c*y, c*x-a*z, a*y-b*x))


def homogeneous(x, y, z):
    den = x.denominator*y.denominator*z.denominator
    return primitive(tuple(int(t*den) for t in (x,y,z)))


OLD = tuple(homogeneous(x, y, 1) for x, y in POINTS)
def oriented_line(eq):
    line = homogeneous(*eq)
    # The inherited signed old scores use eq's orientation.
    if next(v for v in line if v) * next(v for v in eq if v) < 0:
        return tuple(-v for v in line)
    return line


LINES = tuple(oriented_line(eq) for _, _, _, eq in ROWS)
RICH = tuple(i for i, (ids, _, _, _) in enumerate(ROWS) if len(ids) >= 3)


def dot(l, p):
    return sum(a*b for a,b in zip(l,p))


def sign(x):
    return (x > 0) - (x < 0)


@lru_cache(None)
def crossing(i,j):
    p = cross(LINES[i], LINES[j])
    return p if p is not None and p[2] and p not in OLD else None


@lru_cache(None)
def rich_at(p):
    return tuple(i for i in RICH if dot(LINES[i], p) == 0)


def base_triangles():
    # Three useful triple lines; each of the three opposite pairs joins
    # one triangle vertex to the new point on the opposite side.
    for sides in combinations(range(len(LINES)), 3):
        a, b, c = sides
        vertices = (crossing(b,c), crossing(a,c), crossing(a,b))
        if None in vertices or len(set(vertices)) != 3:
            continue
        options = [tuple(l for l in rich_at(p) if l not in sides) for p in vertices]
        if sum(bool(opts) for opts in options) >= 2:
            yield sides, vertices, options


def shapes():
    out = set()
    seeds = 0
    for sides, vertices, options in base_triangles():
        seeds += 1
        for i,j in combinations(range(3),2):
            k = 3-i-j
            for l in options[i]:
                u = crossing(*sorted((l,sides[i])))
                if not u or u in vertices:
                    continue
                for m in options[j]:
                    v = crossing(*sorted((m,sides[j])))
                    if not v or v in vertices or u == v:
                        continue
                    fourth = cross(u,v)
                    w = cross(fourth, LINES[sides[k]])
                    if w is None or not w[2] or w in OLD or w in vertices or w in (u,v):
                        continue
                    points = vertices + (u,v,w)
                    multiplicities = Counter(cross(p,q) for p,q in combinations(points,2))
                    if sorted(multiplicities.values()) == [1,1,1,3,3,3,3]:
                        out.add(tuple(sorted(points)))
    return seeds, out


def deletion_masks():
    # mask[i][d+6] records the deletions for which an old line i survives
    # as a determined line with imbalance >=3 after the new score d.
    masks = [[0]*13 for _ in LINES]
    hist = Counter()
    cap = 0
    for line, (_, score, signs, _) in zip(LINES, ROWS):
        old_signs = tuple(sign(dot(line, p)) for p in OLD)
        assert old_signs == signs and sum(old_signs) == score
    for ix, dead in enumerate(combinations(range(21), 3)):
        hard, pairs, active = profiles(dead)
        hist[len(hard)] += 1
        assert len(hard) >= 12 and all(len(s) <= 2 for _, s in pairs)
        old_scores = dict(active)
        for i, (ids, _, _, _) in enumerate(ROWS):
            score = old_scores.get(i)
            if score is not None:
                order = [p for p in ids if p not in dead]
                pivots = {order[k] for k in pivot_ranks(len(order), score, 3)}
                cap = max(cap, len(hard & pivots))
            for shift in range(-6, 7):
                if score is None or abs(score + shift) >= 3:
                    masks[i][shift+6] |= 1 << ix
    assert cap == 2
    return masks, hist


@lru_cache(None)
def signs(p):
    return tuple(sign(dot(l,p)) for l in LINES)


def test_old(points, masks):
    shifts = zip(*(signs(p) for p in points))
    allowed = (1 << 1330) - 1
    for row, sides in zip(masks, shifts):
        allowed &= row[sum(sides) + 6]
        if not allowed:
            break
    return allowed


def main():
    masks, hist = deletion_masks()
    n, all_shapes = shapes()
    survivors = [(points, allowed) for points in all_shapes if (allowed := test_old(points,masks))]
    print("deletions by number of hard pivots", sorted(hist.items()))
    print("maximum hard pivots per useful three-new line", 2)
    print("old-line triangles with at least two rich opposite-pair candidates", n)
    print("distinct complete quadrilaterals tested", len(all_shapes))
    print("quadrilaterals surviving old determined lines", len(survivors))
    print("surviving pairs of a deletion and a quadrilateral", sum(bin(m).count("1") for _,m in survivors))
    if survivors:
        deleted = list(combinations(range(21),3))
        for pts, m in survivors:
            for ix, dead in enumerate(deleted):
                if m & (1 << ix):
                    full = [p for j,p in enumerate(OLD) if j not in dead] + list(pts)
                    assert any(abs(sum(sign(dot(line,p)) for p in full)) <= 2
                               for line in {cross(p,q) for p,q in combinations(full,2)})
    print("surviving pairs after checking every determined line", 0)


if __name__ == "__main__":
    main()
