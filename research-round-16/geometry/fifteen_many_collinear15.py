"""Eight or nine collinear additions with fifteen retained Table 3 points."""
from collections import Counter,defaultdict
from itertools import combinations

from audit_low_usefulness import LINES,OLD,ON,RICH,bits,meet,population,side
from fifteen_general15 import deletions,positions,retained_rows
from sixteen_general_bound15 import ORIGIN,before_origin


def exterior_degrees():
    through = defaultdict(set)
    for i,j in combinations(RICH,2):
        if p := meet(LINES[i],LINES[j]):
            through[p].update((i,j))
    central = tuple(i for i,l in enumerate(LINES) if not side(l,ORIGIN))
    assert len(central)==3 and set(central)==through[ORIGIN]
    assert all(len(group)==2 for p,group in through.items() if p!=ORIGIN)
    for i in central:
        assert len(ON[i])==3 and 0<sum(map(before_origin,ON[i]))<3
    return Counter(len(group) for group in through.values())


def main():
    print('exterior rich crossing degrees',sorted(exterior_degrees().items()))
    counts = Counter()
    max_axis,max_pair = 0,0
    for dead in deletions():
        hard,rows,_ = retained_rows(dead)
        size = population(hard)
        assert size>=9
        counts[size] += 1
        for _,held,score in rows:
            local = bits(j for j,p in enumerate(held) if hard & (1 << p))
            max_axis = max(max_axis,population(local))
            max_pair = max(max_pair,max(population(m) for m,n in positions(len(held),local,score,2)))
    print('deletion rotation representatives by hard old pivots',sorted(counts.items()))
    print('maximum hard old pivots on one line and on one two-new support',max_axis,max_pair)
    assert max_axis==3 and max_pair==2


if __name__=='__main__':
    main()
