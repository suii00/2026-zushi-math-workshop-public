"""Independent support-incidence audit for the fixed geometry cases."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import (BASE, DELETIONS, LINES, OLD, OLD_SIGNS, ON, RICH, cross,
                                  meet, min_balance, passes_old, side)


@cache
def rich_mask(p):
    return sum(1 << i for i in RICH if side(LINES[i], p) == 0)


def multiplicities(points):
    return sorted(Counter(cross(p, q) for p, q in combinations(points, 2)).values())


def external_pair(l, r):
    return meet(LINES[l], LINES[r])


def disjoint():
    final = set()
    for a, b in combinations(range(len(LINES)), 2):
        edge = {i: (external_pair(a, i), external_pair(b, i)) for i in RICH if i not in (a, b)}
        edge = {i: p for i, p in edge.items() if all(p) and p[0] != p[1]}
        groups = [defaultdict(list), defaultdict(list)]
        for i, ends in edge.items():
            for j in range(2):
                groups[j][ends[j]].append(i)
        repeats = [set(frozenset(c) for bucket in g.values() for c in combinations(bucket, 2))
                   for g in groups]
        for p in repeats[0]:
            for q in repeats[1]:
                forced = p | q
                for extra in combinations(edge.keys() - forced, 4-len(forced)):
                    chosen = forced.union(extra)
                    ends = [set(edge[i][j] for i in chosen) for j in range(2)]
                    if max(map(len, ends)) <= 3:
                        pts = ends[0] | ends[1]
                        assert len(pts) == 6
                        final.add(tuple(sorted(pts)))
    return final


def triangle():
    fixed, moving, four = set(), set(), set()
    base = [{p: rich_mask(p) for r in RICH if a != r and (p := external_pair(a, r))}
            for a in range(len(LINES))]
    @cache
    def neighbors(axis, mask):
        hits = set()
        for i in RICH:
            if mask & (1 << i) and (p := external_pair(axis,i)):
                hits.add(p)
        return frozenset(hits)

    for a, b, c in combinations(range(len(LINES)), 3):
        # Order by opposite vertex, so bit i corresponds to side i throughout.
        si = (a, b, c)
        v = (external_pair(b, c), external_pair(c, a), external_pair(a, b))
        if None in v or len(set(v)) != 3:
            continue
        forbidden = sum(1 << i for i in si)
        masks = tuple(rich_mask(p) & ~forbidden for p in v)
        options = [tuple((p, m & ~forbidden) for p, m in base[s].items()
                         if p not in v and m & ~forbidden) for s in si]
        if sum(bool(x) for x in options) < 2:
            continue

        # Pick the pair of placed E points on adjacent sides. For four actual
        # triples use only placements connected to both opposite vertices.
        diag = [tuple((p, m) for p,m in ps if m & vi) for ps,vi in zip(options,masks)]
        for i, j in combinations(range(3), 2):
            k = 3-i-j
            for p, p_mask in diag[i]:
                for q, q_mask in diag[j]:
                    pd = p_mask & masks[i]
                    qd = q_mask & masks[j]
                    pq = p_mask & q_mask
                    if pd and qd:
                        fourth = cross(p, q)
                        if fourth and (r := meet(fourth, LINES[si[k]])) and r not in v and r not in (p, q):
                            added = tuple(sorted((*v, p, q, r)))
                            if multiplicities(added) == [1]*3+[3]*4:
                                four.add(added)
                    if pd and qd and pq and len({pd, qd, pq}) == 3:
                        moving.add((tuple(sorted((*v,p,q))), si[k]))

        # For three actual triples and all useful, try E2 positions only on rich
        # lines that connect it to one of the already fixed endpoints or V2.
        # If no such connection is needed, the above moving case already covers
        # all its positions. This uses adjacency masks, not the diagonal case
        # branching of the original search.
        diagonal2 = neighbors(c, masks[2])
        valid2 = dict(options[2])
        for p, pm in options[0]:
            e02 = neighbors(c, pm)
            for q, qm in options[1]:
                if p == q:
                    continue
                first_links = (pm & masks[0]) | (qm & masks[1]) | (pm & qm)
                need = 3 - bin(first_links).count("1")
                e12 = neighbors(c, qm)
                if need == 3:
                    out = e02 & e12 & diagonal2
                elif need == 2:
                    out = (e02 & e12) | ((e02 | e12) & diagonal2)
                elif need == 1:
                    out = e02 | e12 | diagonal2
                else:
                    out = valid2
                for r in out:
                    if r in (p, q) or r not in valid2:
                        continue
                    links = first_links | (valid2[r] & (pm | qm | masks[2]))
                    if bin(links).count("1") >= 3:
                        added = tuple(sorted((*v,p,q,r)))
                        if multiplicities(added) == [1]*6+[3]*3:
                            fixed.add(added)
    return fixed, moving, four


def shared():
    fixed, moving = set(), set()
    origin = (0, 0, 1)
    central = tuple(i for i in RICH if side(LINES[i], origin) == 0)
    for a, b in combinations(range(len(LINES)), 2):
        p = external_pair(a, b)
        if not p:
            continue
        endpoints = {i: (external_pair(a,i), external_pair(b,i)) for i in RICH if i not in (a,b)}
        endpoints = {i: t for i,t in endpoints.items() if all(t) and p not in t}
        if not endpoints:
            continue
        arm_points = {i: frozenset(x for t in (a,b) if (x := external_pair(t,i)))
                      for i in RICH if i not in (a,b)}
        for n in (1,2,3):
            for transverse in combinations(endpoints, n):
                left = frozenset(endpoints[i][0] for i in transverse)
                right = frozenset(endpoints[i][1] for i in transverse)
                if len(left) > 2 or len(right) > 2:
                    continue
                known = left | right | {p}
                exclude = {a,b,*transverse}
                attached = {}
                for i, points in arm_points.items():
                    if i in exclude:
                        continue
                    ends = points & known
                    if len(ends) <= 1:
                        attached[i] = ends or points
                if n == 1:
                    options = [central] if all(attached.get(i) for i in central) else ()
                elif n == 2:
                    # With two crosses at most one endpoint is still missing,
                    # so the two spokes cannot both avoid the known points.
                    options = ((i,j) for i,j in combinations(attached,2)
                               if attached[i] & known or attached[j] & known)
                else:
                    options = ((i,) for i, ends in attached.items() if ends & known)
                for spokes in options:
                    if n == 3:
                        i, = spokes
                        if len(known) == 5 and sum(side(LINES[i], t) == 0 for t in known) == 1:
                            moving.add((tuple(sorted(known)), i))
                        continue
                    q = origin if n == 1 else external_pair(*spokes)
                    if q is None or not side(LINES[a], q) or not side(LINES[b], q):
                        continue
                    if any(not side(LINES[i],q) for i in transverse):
                        continue
                    # Add either the common point or one of the two old-line
                    # intersections for each chosen spoke. Defer the exact
                    # number of points on each supporting line to the end.
                    arms = [attached[i] for i in spokes]
                    for landing in product(*arms):
                        added = known | set(landing)
                        counts = tuple(sum(side(LINES[i], t) == 0 for t in added) for i in (a,b))
                        if max(counts) > 3:
                            continue
                        used = (*transverse,*spokes)
                        if counts == (3,3):
                            pts = tuple(sorted(added|{q}))
                            if multiplicities(pts) == [1]*9+[3,3] and all(
                                    sum(side(LINES[i],t) == 0 for t in pts) == 2 for i in used):
                                fixed.add(pts)
                        elif sorted(counts) == [2,3]:
                            remaining = (a,b)[counts.index(2)]
                            moving.add((tuple(sorted(added|{q})),remaining))
    print('shared: separate fixed candidate count; overapproximate free count',len(fixed),len(moving),flush=True)
    return fixed,moving


def fixed_survivors(groups):
    counts = [0] * len(groups)
    for dead in DELETIONS:
        kept = tuple(p for i, p in enumerate(OLD) if i not in dead)
        active = [(i, score - sum(OLD_SIGNS[j][i] for j in dead))
                  for i, score in enumerate(BASE)
                  if sum(j not in dead for j in ON[i]) >= 2]
        for j, shapes in enumerate(groups):
            for points in shapes:
                if passes_old(points, None, active):
                    assert min_balance(kept + points) <= 2
                    counts[j] += 1
    return tuple(counts)


if __name__ == "__main__":
    ds = disjoint()
    ss, sm = shared()
    fs, mv, four = triangle()
    print("independent disjoint, triangle fixed, triangle moving, complete quadrilaterals",
          len(ds), len(fs), len(mv), len(four), flush=True)
    assert (len(ds),len(fs),len(mv),len(four)) == (12, 2, 0, 15)
    counts = fixed_survivors((ds, fs, four, ss))
    print("independent survivors of only old lines", counts)
    assert counts == (0,1,0,0)
    assert len(ss) == 186 and not sm
