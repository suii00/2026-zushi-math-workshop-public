"""Exactly five selected slim triples among eight new points."""
from collections import Counter, defaultdict
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, bits, meet, population, side
from sixteen_four_slim15 import possible_roles
from sixteen_general_bound15 import ORIGIN, deletion_rows, hard_with_origin
from sixteen_one_triple15 import role_options
from sixteen_rich_triples15 import rich_role_records
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM, rare_crossings, rich_through


def dense_axes(edges, normals, number, order):
    masks = tuple(bits(e) for e in edges)
    result = set()

    def visit(start,left,used):
        if not left:
            occupied = tuple(i for i in normals if used & (1 << i))
            if len(occupied)==order:
                result.add(occupied)
            elif order==5 and len(occupied)==4:
                result.update(tuple(sorted((*occupied,i))) for i in normals if not used & (1 << i))
            return
        for j in range(start,len(masks)-left+1):
            union = used | masks[j]
            if population(union)<=order:
                visit(j+1,left-1,union)

    visit(0,number,0)
    return result


def raw_layouts():
    rare = rare_crossings()
    normal = tuple(i for i in SLIM if i not in rare)
    pair = {}
    through = defaultdict(int)
    for i,j in combinations(SLIM,2):
        if p := meet(LINES[i],LINES[j]):
            pair[i,j] = p
            through[p] |= (1 << i) | (1 << j)
    degree = {p:len(rich_through(p)) for p in through}
    assert all(d<=1 for d in degree.values())
    assert all(population(m)<=3 for m in through.values())
    triples = tuple(sorted(p for p,m in through.items() if population(m)==3))
    assert len(triples)==48
    order = {p:i for i,p in enumerate(triples)}
    edges = [e for e,p in pair.items() if not any(i in rare for i in e) and degree[p]==1]
    with_zero = dense_axes(edges,normal,5,5)
    with_zero.update(tuple(sorted((*a,j))) for a in dense_axes(edges,normal,4,4) for j in rare)

    def anchored(axes,ns,first=None):
        mask = bits(axes)
        cuts = {pair[e] for e in combinations(axes,2) if e in pair}
        two = tuple(p for p in cuts if population(through[p] & mask)==2)
        three = tuple(p for p in cuts if population(through[p] & mask)==3)
        assert len(three)<=2
        if first is not None and min(order[p] for p in three)!=first:
            return
        rare_count = sum(i in rare for i in axes)
        for n3 in ns:
            for outside in (0,1):
                n2 = 7+outside-2*n3
                singles = 8-outside-n2-n3
                if singles<0 or n2>len(two):
                    continue
                upper = 1+n3+min(singles,rare_count)+min(n2,sum(degree[p] for p in two))
                upper += min(n3,sum(degree[p] for p in three))
                if upper<6:
                    continue
                for f3 in combinations(three,n3):
                    for f2 in combinations(two,n2):
                        anchored_points = tuple(sorted((*f3,*f2)))
                        needs = [3-sum(bool(through[p] & (1 << i)) for p in anchored_points)
                                 for i in axes]
                        if min(needs)<0:
                            continue
                        bonus = sum(k>0 and i in rare for i,k in zip(axes,needs))
                        cap = 1+n3+bonus+sum(degree[p] for p in anchored_points)
                        if cap>=6:
                            assert cap<=8
                            yield cap,outside,anchored_points

    layouts = defaultdict(list)
    for axes in sorted(with_zero):
        layouts[axes].extend(anchored(axes,(0,)))
    for j,p in enumerate(triples):
        forced = tuple(i for i in SLIM if through[p] & (1 << i))
        for either in combinations((i for i in SLIM if i not in forced),2):
            axes = tuple(sorted((*forced,*either)))
            plans = tuple(anchored(axes,(1,2),j))
            if plans:
                layouts[axes].extend(plans)
    return {axes:tuple(plans) for axes,plans in layouts.items() if plans}


def slim_margins(axes,rows,points):
    for i in axes:
        off = rows[i][1]+sum(side(LINES[i],p) for p in points)
        count = 5-len(points)+sum(not side(LINES[i],p) for p in points)
        if not any(abs(off+2*j-count)==3 for j in range(count+1)):
            return False
    return True


def main():
    layouts = raw_layouts()
    sizes = Counter((cap,outside) for plans in layouts.values() for cap,outside,*_ in plans)
    print("axis quintuples",len(layouts),"raw layouts",sorted(sizes.items()),flush=True)
    census,compatible,matched = (Counter() for _ in range(3))
    for dead in deletion_orbits():
        hard,rows = deletion_rows(dead)
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(rows,((1 << len(OLD))-1)^bits(dead))
            _,slim = role_options(rows,hard)
            if len(slim)<5:
                continue
            records = tuple(rich_role_records(rows,hard,origin))
            if origin and not any(o for _,role in records for _,_,o,_,_ in role):
                continue
            allowed = possible_roles(records,slim,hard,origin,slim_count=5,limit=8)
            if not allowed:
                continue
            assert allowed.keys() <= ({(9,1)} if origin else
                                      {(6,0),(7,0),(8,0),(7,1),(8,1),(8,2)})
            census[origin,population(hard),tuple(sorted(allowed))] += 3
            options = dict(slim)
            for (incidences,triples),required in sorted(allowed.items()):
                key = origin,incidences,triples
                for axes,plans in layouts.items():
                    if not all(i in options for i in axes):
                        continue
                    viable = tuple(plan for plan in plans
                                   if plan[0]+origin>=incidences and (not origin or plan[1])
                                   and slim_margins(axes,rows,(*plan[2],ORIGIN) if origin else plan[2]))
                    if not viable:
                        continue
                    compatible[key] += 3*len(viable)
                    for row in product(*(options[i] for i in axes)):
                        mask = 0
                        for m,_ in row:
                            mask |= m
                        new = sum(n for _,n in row)
                        if any((need & ~mask)==0 and missing<=new for need,missing in required):
                            matched[key] += 3*len(viable)
                            break
    print("deletion choices",sorted(census.items()))
    print("anchored layouts passing slim margins",sorted(compatible.items()))
    print("also meeting exact old/new target requirements",sorted(matched.items()))
    assert not matched


if __name__=="__main__":
    main()
