"""Exclude three actual new triple lines with at most two useful ones."""
from collections import Counter
from functools import cache
from itertools import combinations

from four_triples import LINES, OLD, RICH, cross, crossing, dot, rich_at


def fresh(point):
    return point is not None and point[2] != 0 and point not in OLD


@cache
def old_at(point):
    return tuple(i for i, line in enumerate(LINES) if dot(line, point) == 0)


def rich_vertices():
    vertices = {p for i, j in combinations(RICH, 2) if (p := crossing(i, j)) is not None}
    assert Counter(len(rich_at(point)) for point in vertices) == {2: 75, 3: 1}
    return vertices


def spare_old(point, forbidden):
    return tuple(i for i in old_at(point) if i not in forbidden)


def exact_shape(vertices, extras, diagonals):
    points = vertices + extras
    if not all(fresh(p) for p in points) or len(set(points)) != 6:
        return None
    if any(dot(LINES[i], vertices[j]) for j, i in diagonals.items()):
        return None
    multiplicities = Counter(cross(p, q) for p, q in combinations(points, 2))
    if sorted(multiplicities.values()) == [1, 1, 1, 1, 1, 1, 3, 3, 3]:
        return tuple(sorted(points))


def two_edges(on_rich, rich_points, counts):
    """E0 joins E1 and E2 by selected rich edges, with D1 and D2 selected."""
    for e0 in sorted(rich_points):
        for g1, g2 in combinations(rich_at(e0), 2):
            for e1 in on_rich[g1] - {e0}:
                for e2 in on_rich[g2] - {e0}:
                    extras = (e0, e1, e2)
                    for d1 in set(rich_at(e1)) - {g1}:
                        for d2 in set(rich_at(e2)) - {g2, d1}:
                            diagonal = {1: d1, 2: d2}
                            forbidden = {g1, g2, d1, d2}
                            for i, j in combinations(range(3), 2):
                                missing = 3 - i - j
                                v = next(idx for idx in diagonal if idx != missing)
                                for ti in spare_old(extras[i], forbidden):
                                    for tj in spare_old(extras[j], forbidden | {ti}):
                                        counts["two rich E edges and two old sides"] += 1
                                        sides = {i: LINES[ti], j: LINES[tj]}
                                        point = cross(sides[3 - v - missing], LINES[diagonal[v]])
                                        if not fresh(point) or point in extras:
                                            continue
                                        sides[missing] = cross(extras[missing], point)
                                        vertices = tuple(cross(sides[(k+1) % 3], sides[(k+2) % 3])
                                                         for k in range(3))
                                        if (shape := exact_shape(vertices, extras, diagonal)):
                                            yield shape


def one_edge(on_rich, counts):
    """E1 and E2 join by the only selected rich E edge, and all D are selected."""
    for g in RICH:
        for e1, e2 in combinations(sorted(on_rich[g]), 2):
            for d1 in set(rich_at(e1)) - {g}:
                for d2 in set(rich_at(e2)) - {g, d1}:
                    forbidden = {g, d1, d2}
                    # When T0 and one leaf side are selected, use each labeling
                    # with the selected leaf as T1. If both leaf sides are
                    # selected, the duplicate order need not be included.
                    for left, right, dl, dr in ((e1, e2, d1, d2), (e2, e1, d2, d1)):
                        for tl in spare_old(left, forbidden):
                            vr = crossing(tl, dr)
                            if vr is None or vr in (left, right):
                                continue
                            counts["one rich E edge, old leaf side and fresh opposite vertex"] += 1
                            for t0 in spare_old(vr, forbidden | {tl}):
                                counts["one rich E edge, old leaf and central sides"] += 1
                                vl = crossing(t0, dl)
                                if vl is None or vl in (left, right):
                                    continue
                                tr = cross(vl, right)
                                if tr is None:
                                    continue
                                v0 = cross(LINES[tl], tr)
                                yield from finish_one_edge(v0, vl, vr, LINES[t0],
                                                           left, right, dl, dr, forbidden)
                    for t1 in spare_old(e1, forbidden):
                        for t2 in spare_old(e2, forbidden | {t1}):
                            counts["one rich E edge and two old leaf sides"] += 1
                            v0, v1, v2 = crossing(t1, t2), crossing(t2, d1), crossing(t1, d2)
                            if None in (v0, v1, v2) or v1 == v2:
                                continue
                            yield from finish_one_edge(v0, v1, v2, cross(v1, v2),
                                                       e1, e2, d1, d2, forbidden)


def finish_one_edge(v0, v1, v2, t0, e1, e2, d1, d2, forbidden):
    if not fresh(v0):
        return
    for d0 in set(rich_at(v0)) - forbidden:
        e0 = cross(t0, LINES[d0])
        if (shape := exact_shape((v0, v1, v2), (e0, e1, e2), {0: d0, 1: d1, 2: d2})):
            yield shape


def main():
    rich_points = rich_vertices()
    on_rich = {i: {p for p in rich_points if not dot(LINES[i], p)} for i in RICH}
    counts = Counter()
    first = set(two_edges(on_rich, rich_points, counts))
    second = set(one_edge(on_rich, counts))
    for branch in (
        "two rich E edges and two old sides",
        "one rich E edge and two old leaf sides",
        "one rich E edge, old leaf side and fresh opposite vertex",
        "one rich E edge, old leaf and central sides",
    ):
        print(branch, counts[branch])
    print("exact shapes by selected rich E edges (two, one)", len(first), len(second))
    assert not first and not second


if __name__ == "__main__":
    main()
