"""Four selected three-new slim lines, with at most one movable new point."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, OLD_SET, bits, meet, min_balance, population, side
from seven_general15 import samples
from sixteen_general_bound15 import CENTRAL, ORIGIN, deletion_rows, hard_with_origin
from sixteen_general_placements15 import placements
from sixteen_one_triple15 import role_options
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_rich_triples15 import rich_role_records
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM, rare_crossings, rich_through


def axis_candidates(rare,neighbors):
    normal = tuple(sorted(neighbors))
    axes = set(combinations(rare,4))
    for i in normal:
        for j in neighbors[i]:
            for k in neighbors[i] & neighbors[j]:
                points = {meet(LINES[a],LINES[b]) for a,b in ((i,j),(i,k),(j,k))}
                if len(points)==3:
                    axes.update(tuple(sorted((i,j,k,l))) for l in rare)
    for i,j in combinations(normal,2):
        if (p := meet(LINES[i],LINES[j])) and not rich_through(p):
            for k in rare:
                if not side(LINES[k],p):
                    axes.update(tuple(sorted((i,j,k,l))) for l in neighbors[i] & neighbors[j])
    edges = [(i,j) for i in normal for j in neighbors[i] if i<j]
    for chosen in combinations(edges,4):
        vertices = {i for pair in chosen for i in pair}
        if len(vertices)==4:
            axes.add(tuple(sorted(vertices)))
    for outer in normal:
        for group in combinations(neighbors[outer],3):
            cuts = {meet(LINES[i],LINES[j]) for i,j in combinations(group,2)}
            if len(cuts)==1:
                p, = cuts
                if p and not rich_through(p):
                    axes.add(tuple(sorted((*group,outer))))
    return axes


def raw_layouts():
    rare = rare_crossings()
    normal = tuple(i for i in SLIM if i not in rare)
    neighbors = {i:set() for i in normal}
    for i,j in combinations(normal,2):
        if (p := meet(LINES[i],LINES[j])) and len(rich_through(p))==1:
            neighbors[i].add(j)
            neighbors[j].add(i)
    # A finite exterior intersection of two exceptional slim lines never
    # lies on a third slim line. No nonrare quadruple is a clique.
    for i,j in combinations(rare,2):
        if p := meet(LINES[i],LINES[j]):
            assert all(side(LINES[k],p) for k in SLIM if k not in (i,j))
    layouts = {}
    for axes in sorted(axis_candidates(rare,neighbors)):
        assert sum(i in neighbors.get(j,()) for i,j in combinations(axes,2))<=5
        intersections = {meet(LINES[i],LINES[j]) for i,j in combinations(axes,2)}-{None}
        cuts = {p:tuple(i for i in axes if not side(LINES[i],p)) for p in intersections}
        usable = tuple(p for p,through in cuts.items() if len(through)<=3)
        local = []
        for n in range(len(usable)+1):
            for shared in combinations(usable,n):
                degree = Counter(i for p in shared for i in cuts[p])
                if any(need>3 for need in degree.values()):
                    continue
                unique = {i:3-degree[i] for i in axes}
                outside = 8-len(shared)-sum(unique.values())
                if outside<0:
                    continue
                double = tuple(rare[i] for i in axes if i in rare and unique[i])
                cap = (sum(len(rich_through(p)) for p in shared)+sum(unique.values())
                       +len(double)+2*outside)
                if cap<8:
                    continue
                assert 8<=cap<=9
                assert cap!=9 or all(i not in rare for i in axes)
                assigned = tuple(sorted((*shared,*double)))
                blocked = frozenset(intersections-set(shared))
                local.append((cap,outside,assigned,blocked))
        if local:
            layouts[axes] = tuple(sorted(local,key=lambda x:(x[0],x[1],x[2])))
    return layouts


def rich_frontier(roles,hard,cap,exact):
    size = population(hard)
    states = {(0,0,False,0):0}
    for _,entries in roles:
        opts = {(r,t,o,m if exact else population(m),n) for r,t,o,m,n in entries}
        nxt = {}
        for (i,t,o,m),n in states.items():
            for r,s,p,q,b in opts:
                if i+r<=cap:
                    key = i+r,t+s,o or p,m | q if exact else min(size,m+q)
                    nxt[key] = max(nxt.get(key,-1),n+b)
        states = nxt
    return states


def possible_roles(roles,slim,hard,origin,slim_count=4,limit=9):
    cap,new = limit+origin,8-origin
    size = population(hard)
    coarse = rich_frontier(roles,hard,cap,False)
    if not any(o==origin and n+2*slim_count-(size-m)>=new for (_,_,o,m),n in coarse.items()):
        return {}
    masks = []
    for _,opts in slim:
        m = 0
        for p,_ in opts:
            m |= p
        if m:
            masks.append(m)
    by_point = {i:tuple(m for m in masks if m & (1 << i))
                for i in range(len(OLD)) if hard & (1 << i)}

    @cache
    def covers(need,k):
        if not need:
            return True
        if population(need)>2*k:
            return False
        i = min((i for i in by_point if need & (1 << i)),key=lambda i:len(by_point[i]))
        return any(covers(need & ~m,k-1) for m in by_point[i])

    admissible = defaultdict(set)
    for (i,t,o,m),n in rich_frontier(roles,hard,cap,True).items():
        need = hard & ~m
        if o==origin and n+2*slim_count-population(need)>=new and covers(need,slim_count):
            admissible[i,t].add((need,max(0,new-n)))
    return admissible


@cache
def placements_with_layout(support,layout,origin,incidences):
    cap,outside,anchors,blocked = layout
    effective = incidences-origin
    if effective>cap or cap-effective>1 or (origin and outside==0):
        return ()
    if effective==cap:
        selected = {i for i,_ in support}
        if any(not rich_through(p)<=selected for p in anchors):
            return ()
    if origin:
        anchors = (*anchors,ORIGIN)
    demands = {}
    for i,r in support:
        d = r-sum(not side(LINES[i],p) for p in anchors)
        if d<0:
            return ()
        if d:
            demands[i] = d
    remaining = 8-len(anchors)
    movers = 2*remaining-sum(demands.values())
    if not 0<=movers<=cap-effective:
        return ()
    reserved = tuple(demands) if movers else (None,)
    out = []
    unavailable = blocked | set(anchors)
    for moving in reserved:
        degrees = tuple((i,n-(i==moving)) for i,n in demands.items() if n>(i==moving))
        for fixed in placements(degrees,unavailable):
            points = tuple(sorted((*anchors,*fixed)))
            if len(set(points))+movers!=8:
                continue
            if any(sum(not side(LINES[i],p) for p in points)+(i==moving)!=r for i,r in support):
                continue
            out.append((points,moving))
    return tuple(out)


def unresolved_move(old,fixed,moving,support):
    if min_balance(old+fixed)+int(moving is not None)<=2:
        return False
    if moving is None:
        return True
    for p in samples(moving,OLD+fixed):
        if p in OLD_SET or p in fixed or p==ORIGIN:
            continue
        if any(not side(LINES[i],p) for i,_ in support if i!=moving):
            continue
        if min_balance(old+fixed+(p,))>=3:
            return True
    return False


def layout_fits(layout,origin,incidences,limits):
    cap,outside,anchors,_ = layout
    effective = incidences-origin
    if effective>cap or (origin and outside==0):
        return False
    if effective==cap:
        required = Counter(i for p in anchors for i in rich_through(p))
        return all(r+int(origin and i in CENTRAL)<=limits.get(i,0) for i,r in required.items())
    return cap-effective==1


def main():
    layouts = raw_layouts()
    print("axis quadruples",len(layouts),"raw layouts by cap",
          sorted(Counter(layout[0] for options in layouts.values() for layout in options).items()),
          flush=True)
    census,assignments,templates = (Counter() for _ in range(3))
    for dead in deletion_orbits():
        hard,rows = deletion_rows(dead)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(rows,((1 << len(OLD))-1)^bits(dead))
            _,slim = role_options(rows,hard)
            if len(slim)<4:
                continue
            records = tuple(rich_role_records(rows,hard,origin))
            if origin and not any(o for _,role in records for _,_,o,_,_ in role):
                continue
            allowed = possible_roles(records,slim,hard,origin)
            if not allowed:
                continue
            census[origin,population(hard),tuple(sorted(allowed))] += 3
            assert allowed.keys() <= ({(10,1)} if origin else {(8,0),(9,0),(9,1)})
            options = dict(slim)
            old = tuple(p for j,p in enumerate(OLD) if j not in dead)
            rich,_ = role_options(rows,hard,origin)
            for (incidences,triples),required in sorted(allowed.items()):
                limits = {i:max(r for r,t,_,_ in role if triples or not t) for i,role in rich}
                active = {}
                extras = []
                for axes,templates_by_axis in layouts.items():
                    if not all(i in options for i in axes):
                        continue
                    viable = tuple(layout for layout in templates_by_axis
                                   if layout_fits(layout,origin,incidences,limits))
                    if not viable:
                        continue
                    active[axes] = viable
                    union = set()
                    for row in product(*(options[i] for i in axes)):
                        mask = 0
                        for m,_ in row:
                            mask |= m
                        new = sum(n for _,n in row)
                        if any((need & ~mask)==0 and missing<=new for need,missing in required):
                            union.add((mask,new))
                    if union:
                        extras.append((axes,union))
                if not extras:
                    continue
                for support in occupancy_vectors(rich,hard,extras,incidences,origin,
                                                 need_rich_triple=bool(triples)):
                    axes = tuple(i for i,_ in support if i in options)
                    assignments[origin,incidences,triples] += 3
                    for layout in active[axes]:
                        for fixed,moving in placements_with_layout(support,layout,origin,incidences):
                            templates[origin,incidences,int(moving is not None)] += 3
                            assert not unresolved_move(old,fixed,moving,support), (dead,support,fixed,moving)
    print("deletion counts",sorted(census.items()))
    print("support vectors",sorted(assignments.items()))
    print("placement templates",sorted(templates.items()))


if __name__=="__main__":
    main()
