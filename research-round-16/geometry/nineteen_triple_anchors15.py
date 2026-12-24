"""Three-point anchors when five additions include selected collinear triples (Python 3.10+)."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH
from collinear_nineteen15 import deletion_orbits, pivot_profile, smallest_off
from four_triples import cross, dot
from nineteen_anchor_inputs15 import indices, write
from twenty_general15 import incidence

VERTICES = tuple(range(5))
PAIRS = tuple(combinations(VERTICES, 2))
TRIPLE_PAIRS = tuple(combinations(range(3), 2))
TRIPLES = ((0, 1, 2), (0, 3, 4))
RICH_IDS = frozenset(RICH)
THIN_IDS = frozenset(range(len(LINES))) - RICH_IDS
ORIGINAL = frozenset(LINES)


def pair(u, v):
    return (u, v) if u < v else (v, u)


def union(masks):
    result = 0
    for value in masks:
        result |= value
    return result


def neighbors(groups):
    buckets = defaultdict(int)
    for i, group in enumerate(groups):
        for line in group:
            buckets[line] |= 1 << i
    return tuple(
        union(buckets[k] for k in group) & ~(1 << i) for i, group in enumerate(groups)
    )


class Catalogue:
    def __init__(self):
        self.points, self.rich, self.thin = incidence()
        self.full = (1 << len(self.points)) - 1
        self.rich_neighbors = neighbors(self.rich)
        self.thin_neighbors = neighbors(self.thin)
        # A selected sparse triple contains exactly one retained original point.
        pencils = [
            [l for o in OLD if (l := cross(p, o)) not in ORIGINAL] for p in self.points
        ]
        self.sparse_neighbors = neighbors(pencils)

    @lru_cache(None)
    def domain(self, r, d):
        return sum(
            1 << i
            for i in range(len(self.points))
            if len(self.rich[i]) == r and len(self.thin[i]) >= d
        )

    def allowed(self, u, mode):
        if mode == "R":
            return self.rich_neighbors[u]
        if mode == "T":
            return self.thin_neighbors[u]
        if mode == "S":
            return self.sparse_neighbors[u]
        return self.full ^ (self.thin_neighbors[u] | (1 << u))

    def matches(self, pattern):
        a, b, c, modes, _ = pattern
        pools = tuple(self.domain(*t) for t in (a, b, c))
        edges = dict(zip(TRIPLE_PAIRS, modes))

        def mode(i, j):
            return edges[pair(i, j)]

        def cost(order):
            i, j, _ = order
            return (
                pools[i].bit_count()
                * pools[j].bit_count()
                // (50 if mode(i, j) != "N" else 1),
                pools[i].bit_count(),
            )

        i, j, k = min(permutations(range(3)), key=cost)
        for u in indices(pools[i]):
            js = pools[j] & self.allowed(u, mode(i, j))
            ks = pools[k] & self.allowed(u, mode(i, k))
            if not js or not ks:
                continue
            for v in indices(js):
                last = ks & self.allowed(v, mode(j, k))
                if last:
                    yield u, v, last

    @lru_cache(None)
    def cost(self, pattern):
        count = 0
        for _, _, last in self.matches(pattern):
            count += last.bit_count()
            if count > 200000:
                return 200001
        return count


def check_triple_capacity(all_original=False):
    bounds = Counter()
    for dead in [()] if all_original else deletion_orbits():
        hard, _ = pivot_profile(dead)
        for l, ids in enumerate(ON):
            order = [v for v in ids if v not in dead]
            s = len(order) + 3
            score = BASE[l] - sum(OLD_SIGNS[v][l] for v in dead)
            eligible = {
                j for j in range(s) if abs(2 * j + 1 - s) > smallest_off(score, 3)
            }
            for new in combinations(range(s), 3):
                old_slots = (j for j in range(s) if j not in new)
                count = len(eligible.intersection(new)) + sum(
                    j in eligible and bool(hard & (1 << i))
                    for i, j in zip(order, old_slots)
                )
                bounds[len(ids)] = max(bounds[len(ids)], count)
    assert bounds == {2: 2, 3: 4, 5: 4 if all_original else 5}
    print(
        "maximal hard and new targets on a three-new original secant",
        sorted(bounds.items()),
    )


def profiles(catalogue):
    for number in (1, 2):
        triples = TRIPLES[:number]
        edges = tuple(e for e in PAIRS if not any(set(e) <= set(t) for t in triples))
        for roles in product(("R", "S", "T"), repeat=number):
            if roles != tuple(sorted(roles)):
                continue
            group = [
                pm
                for pm in permutations(VERTICES)
                if sorted(
                    (c, tuple(sorted(pm[v] for v in t))) for c, t in zip(roles, triples)
                )
                == sorted(zip(roles, triples))
            ]
            for word in range(1 << len(edges)):
                thin = tuple(e for j, e in enumerate(edges) if word & (1 << j))
                images = [
                    tuple(sorted(pair(pm[u], pm[v]) for u, v in thin)) for pm in group
                ]
                if min(images) != thin:
                    continue
                automorphisms = [pm for pm, img in zip(group, images) if img == thin]
                degree = tuple(
                    sum(v in e for e in thin)
                    + sum(v in t and c == "T" for c, t in zip(roles, triples))
                    for v in VERTICES
                )
                required = tuple(
                    sum(v in t and c == "R" for c, t in zip(roles, triples))
                    for v in VERTICES
                )
                sparse = tuple(
                    sum(v in t and c == "S" for c, t in zip(roles, triples))
                    for v in VERTICES
                )
                for rich in product(*(range(n, 4) for n in required)):
                    if (
                        rich.count(3) > 1
                        or sum(
                            r >= 2 or (r == 1 and d >= 2) for r, d in zip(rich, degree)
                        )
                        > 2
                    ):
                        continue
                    if any(tuple(rich[v] for v in pm) < rich for pm in automorphisms):
                        continue
                    if any(
                        r + d + s < 1 or (r + d >= 2 and not catalogue.domain(r, d))
                        for r, d, s in zip(rich, degree, sparse)
                    ):
                        continue
                    discount = roles.count("R")
                    if 3 in rich:
                        o = rich.index(3)
                        if not sparse[o] and not required[o]:
                            discount += 1
                    lines = len(thin) + roles.count("T") + roles.count("S")
                    if 2 * (sum(rich) + lines) - discount >= 18:
                        yield roles, thin, degree, rich


def signature(case, vertices):
    roles, edges, degree, rich = case
    triples = TRIPLES[: len(roles)]

    def mode(u, v):
        for t, c in zip(triples, roles):
            if u in t and v in t:
                return c
        return "T" if pair(u, v) in edges else "N"

    def ordered(order):
        modes = tuple(mode(order[i], order[j]) for i, j in TRIPLE_PAIRS)
        return tuple((rich[v], degree[v]) for v in order) + (
            modes,
            tuple(sorted(vertices)) in triples,
        )

    return min(map(ordered, permutations(vertices)))


def many_anchors(catalogue, cases):
    selected = set()
    nprofiles = 0
    for case in cases:
        _, _, degree, rich = case
        fixed = [v for v in VERTICES if rich[v] + degree[v] >= 2]
        if len(fixed) < 3:
            continue
        patterns = sorted({signature(case, t) for t in combinations(fixed, 3)})
        selected.add(min(patterns, key=catalogue.cost))
        nprofiles += 1
    triples = set()
    for key in selected:
        for u, v, last in catalogue.matches(key):
            line = cross(catalogue.points[u], catalogue.points[v])
            triples.update(
                tuple(sorted((u + 21, v + 21, w + 21)))
                for w in indices(last)
                if not key[-1] or not dot(line, catalogue.points[w])
            )
    print(
        "profiles with at least three anchored vertices",
        nprofiles,
        "patterns",
        len(selected),
        "distinct candidate triples",
        len(triples),
    )
    return (*OLD, *catalogue.points), sorted(triples)


def single_sparse_low(catalogue, case):
    _, edges, degree, rich = case
    fixed = [v for v in VERTICES if degree[v] + rich[v] >= 2]
    u, v = fixed
    axis_vertices = {0, 1, 2}
    points = catalogue.points
    for a in indices(catalogue.domain(rich[u], degree[u])):
        mode = "S" if {u, v} <= axis_vertices else "T" if (u, v) in edges else "N"
        pool = catalogue.domain(rich[v], degree[v]) & catalogue.allowed(a, mode)
        for b in indices(pool):
            known = {u: a, v: b}
            on_axis = [i for i in known if i in axis_vertices]
            assert on_axis
            anchor = points[known[on_axis[0]]]
            axes = {cross(anchor, o) for o in OLD} - ORIGINAL
            if len(on_axis) == 2:
                axes &= {cross(points[a], points[b])}
            for axis in axes:
                if any(
                    (i in axis_vertices) != (not dot(axis, points[j]))
                    for i, j in known.items()
                ):
                    continue
                choices = []
                for w in sorted(axis_vertices - set(known)):
                    assert degree[w] + rich[w] == 1
                    lines = RICH_IDS if rich[w] else THIN_IDS
                    if not rich[w]:
                        for k, j in known.items():
                            if pair(w, k) in edges:
                                lines = lines & catalogue.thin[j]
                    locations = set()
                    for l in lines:
                        q = cross(axis, LINES[l])
                        if (
                            not q
                            or not q[2]
                            or q in OLD_SET
                            or q in (points[a], points[b])
                        ):
                            continue
                        if any(
                            not dot(LINES[m], q)
                            for m in (RICH_IDS - {l} if rich[w] else RICH_IDS)
                        ):
                            continue
                        locations.add(q)
                    choices.append(locations)
                for q in min(choices, key=len):
                    yield tuple(sorted((points[a], points[b], q)))


def low_anchors(catalogue, cases):
    triples = set()
    for case in cases:
        roles, _, degree, rich = case
        if roles != ("S",) or sum(r + d >= 2 for r, d in zip(rich, degree)) >= 3:
            continue
        found = set(single_sparse_low(catalogue, case))
        print(
            "thin pairs", case[1], "rich degrees", rich, "candidate triples", len(found)
        )
        triples.update(found)
    points = (*OLD, *sorted({p for t in triples for p in t}))
    ids = {p: i for i, p in enumerate(points)}
    print("distinct candidate triples", len(triples))
    return points, sorted(tuple(sorted(ids[p] for p in t)) for t in triples)


def main():
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("many", "one-sparse"))
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--all-original", action="store_true", help="retain all 21 original points"
    )
    args = parser.parse_args()
    catalogue = Catalogue()
    check_triple_capacity(args.all_original)
    cases = list(profiles(catalogue))
    hist = Counter(
        ("".join(roles), sum(r + d >= 2 for r, d in zip(rich, degree)))
        for roles, _, degree, rich in cases
    )
    print(
        "admissible profiles by triple types and number of anchored vertices",
        sorted(hist.items()),
    )
    points, triples = (many_anchors if args.mode == "many" else low_anchors)(
        catalogue, cases
    )
    args.directory.mkdir(exist_ok=True, parents=True)
    write(args.directory / "points", points)
    write(args.directory / "triples", triples)
    write(
        args.directory / "deletions",
        [(-1, -1)] if args.all_original else deletion_orbits(),
    )


if __name__ == "__main__":
    main()
