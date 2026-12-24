"""Independent affine-rational replay of the 20-old thin graphs and stars."""

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product

from audit_low_usefulness import OLD


def affine(a, b):
    x, y = a
    u, v = b
    coeff = y-v, u-x, x*v-y*u
    scale = next(c for c in coeff if c)
    return tuple(c/scale for c in coeff)


def direction(line, point):
    a, b, c = line
    x, y = point
    z = a*x+b*y+c
    return (z > 0) - (z < 0)


def intersect(first, second):
    a, b, c = first
    d, e, f = second
    den = a*e-b*d
    return ((b*f-c*e)/den, (c*d-a*f)/den) if den else None


def count(mask):
    return bin(mask).count("1")


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def original_geometry(old):
    old_set = set(old)
    lines = tuple(sorted({affine(p, q) for p, q in combinations(old, 2)}))
    signs = tuple(tuple(direction(line, p) for p in old) for line in lines)
    sizes = tuple(row.count(0) for row in signs)
    rich = {i for i, size in enumerate(sizes) if size >= 3}
    incident = {}
    for i, j in combinations(range(len(lines)), 2):
        p = intersect(lines[i], lines[j])
        if p is not None and p not in old_set:
            incident.setdefault(p, set()).update((i, j))
    points = tuple(sorted(incident))
    point_rich = tuple(sum(1 << i for i in incident[p] & rich) for p in points)
    point_thin = tuple(incident[p] - rich for p in points)
    return lines, signs, sizes, points, point_rich, point_thin


def abstract_graphs():
    edges = tuple(combinations(range(4), 2))
    for k in range(3, 7):
        for chosen in combinations(edges, k):
            neighbor = tuple(frozenset(v for v in range(4) if tuple(sorted((u, v))) in chosen)
                             for u in range(4))
            for rich in product(range(4), repeat=4):
                if sum(r >= 2 for r in rich) > 1 or sum(rich)-(3 in rich) < 8-k:
                    continue
                if any((r == 2 and len(ns) > 1) or (r == 3 and ns) for r, ns in zip(rich, neighbor)):
                    continue
                assert all(r+len(ns) >= 2 for r, ns in zip(rich, neighbor))
                yield k, neighbor, rich


def placements(points, rich, thin):
    thin_locations = {}
    for j, lines in enumerate(thin):
        for i in lines:
            thin_locations[i] = thin_locations.get(i, 0) | (1 << j)
    connected = []
    pools = Counter()
    for j, (r, ts) in enumerate(zip(rich, thin)):
        mask = 0
        for i in ts:
            mask |= thin_locations[i]
        connected.append(mask & ~(1 << j))
        for thin_degree in range(len(ts)+1):
            pools[count(r), thin_degree] |= 1 << j
    graphs, found = Counter(), {k: set() for k in range(3, 7)}
    for k, neighbors, richness in abstract_graphs():
        graphs[k] += 1
        choices = tuple(pools[r, len(ns)] for r, ns in zip(richness, neighbors))

        def place(domains, chosen, support):
            if all(j is not None for j in chosen):
                ids = tuple(sorted(chosen))
                if ids in found[k] or count(support) < 8-k:
                    return
                if any(count(rich[j]) == 3 and not any(rich[l] & rich[j] for l in ids if l != j) for j in ids):
                    return
                if len({affine(points[j], points[l]) for j, l in combinations(ids, 2)}) == 6:
                    found[k].add(ids)
                return
            todo = tuple(v for v, j in enumerate(chosen) if j is None)
            u = min(todo, key=lambda v: count(domains[v]))
            for j in bit_indices(domains[u]):
                revised = list(domains)
                for v in todo:
                    if v != u:
                        valid = connected[j] if v in neighbors[u] else ~connected[j]
                        revised[v] &= valid & ~(1 << j)
                if all(revised[v] for v in todo if v != u):
                    chosen[u] = j
                    place(revised, chosen, support | rich[j])
                    chosen[u] = None

        if all(choices):
            place(choices, [None]*4, 0)
    return graphs, found


def triple_stars(lines, sizes, points, rich, thin):
    rich_lines = {line for line, size in zip(lines, sizes) if size >= 3}
    lookup = {point: j for j, point in enumerate(points)}
    ordinary = tuple(j for j, r in enumerate(rich) if count(r) == 1 and thin[j])
    hubs = tuple(j for j, r in enumerate(rich) if (count(r) == 2 and thin[j]) or count(r) == 3)
    examined, viable = Counter(), Counter()
    for h in hubs:
        origin = count(rich[h]) == 3
        groups = defaultdict(list)
        for j in ordinary:
            axis = affine(points[h], points[j])
            if axis not in rich_lines:
                groups[axis].append(j)
        for axis, leaves in groups.items():
            for j, k in combinations(leaves, 2):
                examined[origin] += 1
                arms = (thin[j], thin[k]) if origin else (thin[h], thin[j])
                for a, b in product(*arms):
                    if a == b:
                        continue
                    centre = intersect(lines[a], lines[b])
                    if centre not in lookup or not direction(axis, centre):
                        continue
                    i = lookup[centre]
                    if count(rich[i]) != 1 or (not origin and not thin[i] & thin[k]):
                        continue
                    if count(rich[h] | rich[i] | rich[j] | rich[k]) == (6 if origin else 5):
                        viable[origin] += 1
    assert not viable
    return examined


def main():
    old = tuple((Fraction(x, z), Fraction(y, z)) for x, y, z in OLD)
    lines, signs, sizes, points, rich, thin = original_geometry(old)
    graphs, found = placements(points, rich, thin)
    assert sorted(graphs.items()) == [(3, 44), (4, 63), (5, 30), (6, 11)]
    assert [len(found[k]) for k in range(3, 7)] == [258, 90, 3, 0]
    print("labeled graph and rich-degree patterns", sorted(graphs.items()))
    print("candidate sets by number of thin edges", [(k, len(ids)) for k, ids in found.items()])
    all_places = sorted(set().union(*found.values()))
    used = sorted(set().union(*(set(ids) for ids in all_places)))
    point_sides = {j: tuple(direction(line, points[j]) for line in lines) for j in used}
    for ids in all_places:
        insertion = tuple(sum(point_sides[j][i] for j in ids) for i in range(len(lines)))
        for d in range(len(old)):
            assert any(sizes[i]-int(row[d] == 0) >= 2 and abs(sum(row)-row[d]+insertion[i]) <= 1
                       for i, row in enumerate(signs)), (ids, d)
    placements_text = "\n".join(" ".join(f"{x},{y}" for x, y in (points[j] for j in ids)) for ids in all_places)
    print("old-line eliminations", len(all_places), "placements across", len(old), "deletions")
    print("affine placement digest", sha256(placements_text.encode("ascii")).hexdigest())
    stars = triple_stars(lines, sizes, points, rich, thin)
    print("nonrich collinear leaf triples with hub, origin", stars[False], stars[True], "valid centres 0")


if __name__ == "__main__":
    main()
