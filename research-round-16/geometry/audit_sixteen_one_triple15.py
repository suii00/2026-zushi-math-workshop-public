"""Check one-triple fixed templates with affine intersections and edge subsets."""
from collections import Counter
from functools import cache

from audit_low_usefulness import LINES, OLD_SET
from audit_sixteen_general15 import affine, edge_subsets, intersection, some_balanced_line
from sixteen_general_bound15 import ORIGIN
from sixteen_one_triple_placements15 import candidate_groups, fixed_templates


@cache
def alternatives(support,origin):
    if origin:
        fixed = affine(ORIGIN)
    else:
        k, = (i for i,r in support if r==3)
        hit = Counter(intersection(LINES[i],LINES[k]) for i,_ in support if i!=k)
        forbidden = {affine(p) for p in OLD_SET | {ORIGIN}}
        candidates = [p for p,n in hit.items() if p is not None and p not in forbidden and n>=2]
        assert len(candidates)<=1
        if not candidates:
            return set()
        fixed = candidates[0]
    demand = []
    for i,r in support:
        a,b,c = LINES[i]
        r -= (a*fixed[0]+b*fixed[1]+c==0)
        if r:
            demand.append((i,r))
    assert sum(r for _,r in demand)==14
    return {template | {fixed} for template in edge_subsets(tuple(demand),fixed)}


def main():
    totals = Counter()
    for _,old,origin,supports in candidate_groups():
        old = tuple(map(affine,old))
        for support in supports:
            expected = {frozenset(map(affine,points)) for points in fixed_templates(support,origin)}
            actual = alternatives(support,origin)
            assert actual==expected
            totals["support vectors"] += 1
            for points in actual:
                assert len(points)==8 and some_balanced_line(old+tuple(sorted(points)))
                totals["fixed templates with a zero-imbalance line"] += 1
    print(dict(totals))


if __name__=="__main__":
    main()
