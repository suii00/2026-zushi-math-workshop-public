"""Independent affine rank counts and labeled-profile checks for nineteen retained points."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random

from audit_low_usefulness import OLD
from audit_twenty_general15 import affine, direction, original_geometry
from carrier_cells15 import lines_at_events
from collinear_insert15 import imbalance
from four_triples import cross, dot, primitive
from two_carrier_insert15 import two_carriers


VERTICES = tuple(range(5))
PAIRS = tuple(combinations(VERTICES, 2))
SUBSETS = [((0, 1, 2),), ((0, 1, 2), (0, 3, 4))]


def rank_capacities(old, signs, sizes):
    order = tuple(tuple(sorted((i for i, s in enumerate(row) if not s), key=old.__getitem__))
                  for row in signs)
    census, caps = Counter(), Counter()
    for dead in combinations(range(len(old)), 2):
        surviving = tuple(tuple(i for i in members if i not in dead) for members in order)
        scores = tuple(sum(row)-sum(row[i] for i in dead) for row in signs)
        hard = set(range(len(old)))-set(dead)

        def ranks(i, additions):
            outside = 5-additions
            score = scores[i]
            cutoff = min((abs(score+2*j-outside) for j in range(outside+1)
                          if abs(score+2*j-outside) >= 2), default=24)
            total = len(surviving[i])+additions
            return total, {j for j in range(total) if abs(2*j+1-total) > cutoff}

        for i, ids in enumerate(surviving):
            _, old_ranks = ranks(i, 0)
            hard.difference_update(ids[j] for j in old_ranks)
        census[len(hard)] += 1
        for i, ids in enumerate(surviving):
            for n in (1, 2, 3):
                total, good = ranks(i, n)
                for new in combinations(range(total), n):
                    ranks_old = (j for j in range(total) if j not in new)
                    a = sum(p in hard and j in good for p, j in zip(ids, ranks_old))
                    b = len(good.intersection(new))
                    if n == 1:
                        assert a+b <= 2
                    elif n == 2:
                        assert a+b <= (2 if sizes[i] == 2 else 3)
                    else:
                        caps[sizes[i]] = max(caps[sizes[i]], a+b)
    assert census == {13: 180, 15: 30} and caps == {2: 2, 3: 4, 5: 5}
    return sorted(census.items()), sorted(caps.items())


def canonical_profile(edges, degrees, symmetries):
    return min((tuple(sorted(tuple(sorted(p[i] for i in edge)) for edge in edges)),
                tuple(degrees[p.index(i)] for i in VERTICES)) for p in symmetries)


def triple_profiles(observed):
    found = set()
    all_labels = tuple(permutations(VERTICES))
    for axes in SUBSETS:
        available = tuple(e for e in PAIRS if not any(set(e) <= set(axis) for axis in axes))
        for colors in combinations_with_replacement(("R", "S", "T"), len(axes)):
            coded = frozenset((color, frozenset(axis)) for color, axis in zip(colors, axes))
            symmetries = tuple(p for p in all_labels
                               if frozenset((c, frozenset(p[i] for i in axis)) for c, axis in coded) == coded)
            for ne in range(len(available)+1):
                for edges in combinations(available, ne):
                    thin = tuple(sum(i in edge for edge in edges)
                                 + sum(i in a and c == "T" for c, a in coded) for i in VERTICES)
                    floor = tuple(sum(i in a and c == "R" for c, a in coded) for i in VERTICES)
                    sparse = tuple(any(i in a and c == "S" for c, a in coded) for i in VERTICES)
                    for rich in product(*(range(x, 4) for x in floor)):
                        if rich.count(3) > 1:
                            continue
                        if sum(r >= 2 or (r == 1 and t >= 2) for r, t in zip(rich, thin)) > 2:
                            continue
                        if any((r+d == 0 and not s) or (r+d >= 2 and (r,d) not in observed)
                               for r, d, s in zip(rich, thin, sparse)):
                            continue
                        penalty = colors.count("R")
                        if 3 in rich:
                            j = rich.index(3)
                            penalty += not (floor[j] or sparse[j])
                        if 2*(sum(rich)+ne+colors.count("S")+colors.count("T"))-penalty < 18:
                            continue
                        graph, degs = canonical_profile(edges, rich, symmetries)
                        nanchors = sum(r+d >= 2 for r, d in zip(rich, thin))
                        found.add((colors, graph, degs, nanchors))
    return found


def check_sparse_profiles(records, rich, thin):
    # Reconstruct all seven low-anchor profiles with a selected sparse triple.
    on_rich_hub = Counter(i for rr, tt in zip(rich, thin) if rr.bit_count() >= 2 for i in tt)
    assert on_rich_hub and all(n == 1 for n in on_rich_hub.values())
    counts = Counter()
    for colors, graph, degrees, anchors in records:
        if colors != ("S",) or anchors != 2:
            continue
        d = tuple(sum(i in e for e in graph) for i in VERTICES)
        fixed = tuple(i for i, (r, t) in enumerate(zip(degrees, d)) if r+t >= 2)
        on_axis = len(set(fixed) & {0, 1, 2})
        counts[on_axis] += 1
        if not on_axis:
            assert all(degrees[i] >= 2 for i in fixed) and tuple(fixed) in graph
        else:
            assert all(degrees[i]+d[i] == 1 for i in (0, 1, 2) if i not in fixed)
    assert sum(counts.values()) == 7 and counts[0] == 1
    return sorted(counts.items())


def check_zero_recorded(observed):
    rotations = tuple(permutations(VERTICES))
    edge_index = {e: 1 << i for i, e in enumerate(PAIRS)}
    seen = set()
    graphs = profiles = 0
    for number in range(1 << len(PAIRS)):
        if number in seen:
            continue
        graph = tuple(e for e in PAIRS if number & edge_index[e])
        for p in rotations:
            seen.add(sum(edge_index[tuple(sorted((p[u], p[v])))] for u, v in graph))
        graphs += 1
        deg = tuple(sum(i in e for e in graph) for i in VERTICES)
        for r in product(range(4), repeat=5):
            if sum(x >= 2 for x in r) > 2 or r.count(3) > 1:
                continue
            if 2*(sum(r)+len(graph))-(3 in r) < 18:
                continue
            if any(x+y < 1 or (x, y) not in observed for x, y in zip(r, deg)):
                continue
            profiles += 1
            assert sum(x+y >= 2 for x, y in zip(r, deg)) >= 3
    assert graphs == 34 and profiles == 477
    return graphs, profiles


def direct_dual(old, first, second, bound):
    stationary = {cross(p, q) for p, q in combinations(old, 2)}
    critical = set(old)
    critical.update(p for axis in (first, second) for line in stationary
                    if (p := cross(axis, line)) is not None)
    critical.update(primitive((b, -a, 0)) for a, b, _ in (first, second))
    critical.add(cross(first, second))
    for line in lines_at_events(critical):
        p, q = cross(line, first), cross(line, second)
        if p is None or q is None or not p[2] or not q[2] or p == q or p in old or q in old:
            continue
        if imbalance(old+(p,q)) >= bound:
            return True
    return False


def check_two_carriers():
    rng = Random(20261209)
    cloud = tuple((x,y,1) for x in range(-3,4) for y in range(-3,4))
    axes = tuple((1,0,i) for i in range(-2,3)) + tuple((0,1,i) for i in range(-2,3))
    axes += tuple((1,1,i) for i in range(-2,3))
    counts = Counter()
    for i in range(24):
        old = tuple(rng.sample(cloud, 3 if i%3 == 0 else 4+i%2))
        first, second = rng.sample(axes, 2)
        threshold = 1 if i%3 == 0 else 1+i%2
        expected = direct_dual(old, first, second, threshold)
        got = two_carriers(old, first, second, threshold)
        assert (got is not None) == expected, (old, first, second, threshold)
        if got:
            p,q = got
            assert not dot(first,p) and not dot(second,q) and len(set(old+got)) == len(old)+2
            assert imbalance(old+got) >= threshold
        counts[expected] += 1
    return counts[False], counts[True]


def witness(old):
    removed = {(Fraction(-3), Fraction(1)), (Fraction(-961, 520), Fraction(961, 520))}
    coords = ((-4, 4), (4, 4), (0, -8), (Fraction(-961, 158), Fraction(-961, 158)), (0, 2))
    additions = tuple(tuple(map(Fraction, p)) for p in coords)
    after = tuple(sorted((set(old)-removed) | set(additions)))
    assert removed <= set(old) and len(after) == 24 and len(set(old) & set(after)) == 19
    assert len({affine(p, q) for p, q in combinations(additions, 2)}) == 10
    lines = {affine(p, q) for p, q in combinations(after, 2)}
    histogram = Counter(abs(sum(direction(line, p) for p in after)) for line in lines)
    assert min(histogram) == 1
    return len(lines), histogram[1]


def main():
    old = tuple((Fraction(x, z), Fraction(y, z)) for x, y, z in OLD)
    _, signs, sizes, _, rich, thin = original_geometry(old)
    print("independent witness lines and minimum-one lines", witness(old), flush=True)
    print("old hard sizes and three-new capacities", rank_capacities(old, signs, sizes), flush=True)
    observed = {(rr.bit_count(), t) for rr, tt in zip(rich, thin) for t in range(len(tt)+1)}
    print("zero-recorded-triple graph and profile counts", check_zero_recorded(observed), flush=True)
    records = triple_profiles(observed)
    hist = Counter(("".join(colors), anchors) for colors, _, _, anchors in records)
    assert sum(n for (colors, anchors), n in hist.items() if anchors >= 3) == 663
    assert {(c, a): n for (c, a), n in hist.items() if a < 3} == {("S", 2): 7, ("SS", 1): 2, ("SS", 2): 45}
    print("recorded-triple profiles", sorted(hist.items()))
    print("seven low-anchor profiles by anchored places on S", check_sparse_profiles(records, rich, thin))
    print("two-carrier independent global dual checks, infeasible and feasible", check_two_carriers())


if __name__ == "__main__":
    main()
