"""Old-pivot capacity census for seven or eight collinear new points."""
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import bits, population
from sixteen_general_bound15 import deletion_rows, least_imbalance


@cache
def covered_count(s,score,r,hard):
    delta = least_imbalance(score,r)
    m = s+r
    # A choice of the r new slots determines the order of the old points.
    return max(population(hard & bits(i for i,j in enumerate(slots)
                                     if abs(2*j+1-m)>delta))
               for slots in combinations(range(m),s))


def main():
    census = Counter()
    occupancies = (2,3,6,7,8)
    bounds = (2,2,3,3,3)
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        maxima = [0]*len(occupancies)
        for order,score in rows.values():
            relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
            for k,r in enumerate(occupancies):
                maxima[k] = max(maxima[k],covered_count(len(order),score,r,relevant))
        size = population(hard)
        assert size>=10 and all(n<=c for n,c in zip(maxima,bounds))
        census[size,tuple(maxima)] += 1
    print("deletions by number of hard pivots and exact capacities",sorted(census.items()))
    print("maximum hard old pivot capacities by new occupancy",tuple(zip(occupancies,bounds)))


if __name__=="__main__":
    main()
