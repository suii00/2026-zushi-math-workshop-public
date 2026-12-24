"""Saturated 16+8 placements with three slim triples and an origin-rich triple."""
from collections import Counter
from itertools import combinations, product

from audit_low_usefulness import LINES, OLD, RICH, bits, min_balance, population, side
from sixteen_general_bound15 import deletion_rows, hard_with_origin
from sixteen_one_triple15 import role_options
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_three_slim15 import possible_totals, required_layouts
from sixteen_two_slim15 import realizations


def main():
    layouts = required_layouts()
    deletions,minima = Counter(),Counter()
    supports = 0
    for dead in combinations(range(21),5):
        _,rows = deletion_rows(dead)
        hard = hard_with_origin(rows,((1 << len(OLD))-1)^bits(dead))
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if population(hard)+8>11+2*full_five+7:
            continue
        rich,_ = role_options(rows,hard,origin_present=True)
        if not any(t for _,role in rich for _,t,_,_ in role):
            continue
        _,slim = role_options(rows,hard)
        allowed = possible_totals(rich,slim,hard,origin=True)
        if not allowed:
            continue
        assert allowed=={11}
        deletions[population(hard)] += 1
        extras = []
        options = dict(slim)
        for axes in layouts:
            if all(i in options for i in axes):
                a,b,c = axes
                combined = {(m | p | q,n+r+s) for (m,n),(p,r),(q,s) in
                            product(options[a],options[b],options[c])}
                extras.append((axes,combined))
        if not extras:
            continue
        old = tuple(p for j,p in enumerate(OLD) if j not in dead)
        for support in occupancy_vectors(rich,hard,extras,11,True):
            supports += 1
            axes = tuple(i for i,r in support if r==3 and i not in RICH)
            for label,fixed in realizations(support,layouts[axes],origin=True):
                assert len(fixed)==len(set(fixed))==8
                assert all(sum(not side(LINES[i],p) for p in fixed)==r for i,r in support)
                imbalance = min_balance(old+fixed)
                minima[label,imbalance] += 1
                assert imbalance<=2,(dead,support,fixed)
    print("deletions at eleven rich incidences",sorted(deletions.items()))
    print("support vectors",supports)
    print("minimum imbalance counts",sorted(minima.items()))


if __name__=="__main__":
    main()
