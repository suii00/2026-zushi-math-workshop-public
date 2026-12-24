"""Generate the fixed triples sufficient for each nineteen-retained-point scan (Python 3.10+)."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH
from collinear_nineteen15 import deletion_orbits, pivot_profile, smallest_off
from four_triples import cross, dot
from twenty_general15 import incidence
from twenty_hubs15 import catalogue
from two_hubs_twenty15 import location


def check_capacity(all_original=False):
    sizes = Counter()
    for dead in [()] if all_original else combinations(range(21), 2):
        hard, _ = pivot_profile(dead)
        sizes[hard.bit_count()] += 1
        for axis, ids in enumerate(ON):
            order = [i for i in ids if i not in dead]
            if len(order) < 2:
                continue
            score = BASE[axis] - sum(OLD_SIGNS[i][axis] for i in dead)
            for n in (1, 2):
                s = len(order) + n
                eligible = {
                    j for j in range(s) if abs(2 * j + 1 - s) > smallest_off(score, n)
                }
                for fresh in combinations(range(s), n):
                    old_slots = (j for j in range(s) if j not in fresh)
                    h = sum(
                        j in eligible and bool(hard & (1 << i))
                        for j, i in zip(old_slots, order)
                    )
                    f = len(eligible.intersection(fresh))
                    assert h <= 2 - bool(f)
                    if len(ids) == 2:
                        assert h + f <= 2
        # At the one triple-rich point, a lone addition lies between retained
        # extremes whenever there are enough points on its line to carry a pivot.
        origin = (0, 0, 1)
        for axis in RICH:
            if dot(LINES[axis], origin):
                continue
            order = [OLD[i] for i in ON[axis] if i not in dead]
            if len(order) >= 3:
                assert len(order) == 3
                assert (
                    min(map(location, order))
                    < location(origin)
                    < max(map(location, order))
                )
    assert sizes == ({15: 1} if all_original else {13: 180, 15: 30})
    return sizes


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def profile_key(edges, rich, degree, vertices):
    def ordered(order):
        incidence = tuple(
            int(tuple(sorted((order[i], order[j]))) in edges)
            for i, j in combinations(range(3), 2)
        )
        return tuple((rich[i], degree[i]) for i in order) + (incidence,)

    return min(map(ordered, permutations(vertices)))


def general_anchors(points, rich, thin, allow_incidental=False):
    size = len(points)
    full = (1 << size) - 1
    on_thin = defaultdict(int)
    for i, lines in enumerate(thin):
        for l in lines:
            on_thin[l] |= 1 << i
    neighbors = []
    for i, lines in enumerate(thin):
        mask = 0
        for l in lines:
            mask |= on_thin[l]
        neighbors.append(mask & ~(1 << i))

    @lru_cache(None)
    def domain(r, d):
        return sum(
            1 << i for i in range(size) if len(rich[i]) == r and len(thin[i]) >= d
        )

    def matches(profile):
        *types, edges = profile
        pools = [domain(*t) for t in types]
        pairs = dict(zip(combinations(range(3), 2), edges))

        def edge(i, j):
            return pairs[tuple(sorted((i, j)))]

        def cost(order):
            i, j, _ = order
            return (
                pools[i].bit_count() * pools[j].bit_count() / (30 if edge(i, j) else 1),
                pools[i].bit_count(),
            )

        i, j, k = min(permutations(range(3)), key=cost)
        for u in indices(pools[i]):
            js = (
                pools[j]
                & (neighbors[u] if edge(i, j) else full ^ neighbors[u])
                & ~(1 << u)
            )
            ks = (
                pools[k]
                & (neighbors[u] if edge(i, k) else full ^ neighbors[u])
                & ~(1 << u)
            )
            if not js or not ks:
                continue
            for v in indices(js):
                last = (
                    ks
                    & (neighbors[v] if edge(j, k) else full ^ neighbors[v])
                    & ~(1 << v)
                )
                if last:
                    yield u, v, last

    @lru_cache(None)
    def cost(profile):
        total = 0
        for _, _, last in matches(profile):
            total += last.bit_count()
            if total > 200000:
                return 200001
        return total

    pairs = tuple(combinations(range(5), 2))
    graphs = set()
    selected = set()
    profiles = 0
    for word in range(1 << len(pairs)):
        raw = [p for i, p in enumerate(pairs) if word & (1 << i)]
        key = min(
            tuple(sorted(tuple(sorted((pm[a], pm[b]))) for a, b in raw))
            for pm in permutations(range(5))
        )
        if key in graphs:
            continue
        graphs.add(key)
        edges = set(key)
        degree = tuple(sum(i in e for e in edges) for i in range(5))
        for r in product(range(4), repeat=5):
            if sum(v >= 2 for v in r) > 2 or r.count(3) > 1:
                continue
            if any(rv + dv < 1 or not domain(rv, dv) for rv, dv in zip(r, degree)):
                continue
            if 2 * (sum(r) + len(edges)) - (3 in r) < 18:
                continue
            fixed = tuple(i for i in range(5) if r[i] + degree[i] >= 2)
            assert len(fixed) >= 3
            patterns = sorted(
                {profile_key(edges, r, degree, t) for t in combinations(fixed, 3)}
            )
            selected.add(min(patterns, key=cost))
            profiles += 1
    triples = set()
    for profile in selected:
        for u, v, last in matches(profile):
            line = cross(points[u], points[v])
            triples.update(
                tuple(sorted((u, v, w)))
                for w in indices(last)
                if allow_incidental or dot(line, points[w])
            )
    print(
        "unlabeled graphs",
        len(graphs),
        "admitted degree assignments",
        profiles,
        "selected triple patterns",
        len(selected),
        "distinct anchor triples",
        len(triples),
    )
    return tuple(sorted(triples))


def write(path, records):
    with path.open("w") as f:
        for row in records:
            print(*row, file=f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("hubs", "general", "incidental", "high"))
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--all-original", action="store_true", help="retain all 21 original points"
    )
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    if args.mode == "hubs":
        points = catalogue()
        triples = combinations(range(21, len(points)), 3)
    else:
        available, rich, thin = incidence()
        if args.mode in ("general", "incidental"):
            print(
                "hard pivot counts over retained sets",
                sorted(check_capacity(args.all_original).items()),
            )
            points = (*OLD, *available)
            triples = (
                tuple(i + 21 for i in t)
                for t in general_anchors(
                    available, rich, thin, args.mode == "incidental"
                )
            )
        else:
            hubs = catalogue()
            others = [
                p
                for p, r, s in zip(available, rich, thin)
                if len(r) == 1 and len(s) >= 2
            ]
            points = (*hubs, *others)
            triples = (
                t for t in combinations(range(21, len(points)), 3) if t[-1] >= len(hubs)
            )
    write(args.directory / "points", points)
    write(args.directory / "triples", triples)
    write(
        args.directory / "deletions",
        [(-1, -1)] if args.all_original else deletion_orbits(),
    )


if __name__ == "__main__":
    main()
