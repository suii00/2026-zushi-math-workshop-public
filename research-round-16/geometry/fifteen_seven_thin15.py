"""Seven original-thin rotation witnesses with three additions each."""

from collections import Counter
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, side
from fifteen_general15 import crossing, deletions, first_old_lines
from fifteen_one_triple15 import excludes
from fifteen_thin_incidence15 import THIN_AXES, axis_sets_for_triple_sites
from sixteen_disjoint_short_four15 import pair_positions


def layouts(axes):
    on = {}
    for i,j in combinations(axes,2):
        if p := crossing(i,j):
            on.setdefault(p, set()).update((i,j))
    triple = tuple(sorted(p for p, rows in on.items() if len(rows) == 3))
    assert len(triple) in (3,4)
    blocked = frozenset(triple)
    result = set()
    for count in range(3,len(triple)+1):
        for fixed in combinations(triple,count):
            residual = {i:3-sum(i in on[p] for p in fixed) for i in axes}
            if min(residual.values())<0:
                continue
            moving = ((),) if count == 3 else tuple((i,) for i in axes if residual[i])
            for free in moving:
                demand = tuple((i,d-(i in free)) for i,d in residual.items() if d>(i in free))
                for paired in pair_positions(demand,blocked,crossing):
                    fresh = tuple(sorted((*fixed,*paired)))
                    assert len(set(fresh)) == len(fresh) == 9-len(free)
                    result.add((fresh,free))
    return len(triple), result


def old_deletions(axes, representatives):
    on_axes = {j for i in axes for j in ON[i]}
    for dead in combinations((j for j in range(len(OLD)) if j not in on_axes),6):
        if dead in representatives:
            scores = tuple(BASE[i]-sum(OLD_SIGNS[j][i] for j in dead) for i in axes)
            yield dead, scores


def main():
    representatives = frozenset(deletions())
    tests = Counter()
    unresolved = []
    for mask in axis_sets_for_triple_sites(7):
        axes = tuple(i for j,i in enumerate(THIN_AXES) if mask & (1 << j))
        triple_count, cases = layouts(axes)
        tests["axis sets", triple_count] += 1
        old = tuple(old_deletions(axes,representatives))
        for fresh, free in cases:
            f = len(free)
            tests["layout", f] += 1
            score = tuple(sum(side(LINES[i],p) for p in fresh) for i in axes)
            for dead, removed in old:
                if any(abs(abs(a+b)-3)>f for a,b in zip(score,removed)):
                    continue
                tests["selected-axis determinants", f] += 1
                if not first_old_lines(dead,fresh,f):
                    continue
                tests["all old determinants", f] += 1
                retained = tuple(p for j,p in enumerate(OLD) if j not in dead)
                if not excludes(retained, fresh, free, LINES[axes[0]], incidental=True):
                    unresolved.append((dead,axes,fresh,free))
    print("tested", sorted(tests.items()))
    print("unresolved", len(unresolved))
    for record in unresolved[:20]:
        print(record)
    assert not unresolved


if __name__ == "__main__":
    main()
