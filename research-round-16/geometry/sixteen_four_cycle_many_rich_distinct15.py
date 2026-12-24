"""Cycle with two or three rich triple arms and four distinct axial hits."""
import argparse
from itertools import combinations,product

from audit_low_usefulness import LINES,RICH,meet
from sixteen_four_cycle_one_rich_distinct15 import evaluate,options
from sixteen_four_paw_distinct15 import minimum_rich_census
from sixteen_two_slim15 import SLIM,rich_through


def outer_cycles(rich,minimum):
    _,rare = options()
    for first,second in product(combinations(RICH,rich),combinations(SLIM,4-rich)):
        a,b,c,d = (*first,*second)
        max_axial = rich+1+4+sum(i in rare for i in second)
        for i,j,k,l in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
            points = tuple(meet(LINES[p],LINES[q]) for p,q in ((i,k),(i,l),(j,k),(j,l)))
            if None in points or len(set(points))!=4:
                continue
            outside = sum(len(rich_through(p)) for p in points)
            if outside+max_axial>=minimum:
                yield (a,b,c,d),points,minimum-outside-rich


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rich',type=int,choices=(2,3))
    rich = parser.parse_args().rich
    slim = 4-rich
    minimum = 2*rich+6
    checked = minimum_rich_census(False,slim,minimum)+minimum_rich_census(True,slim,minimum)
    print('deletion/origin orbits and minimum rich incidences',checked,minimum,flush=True)
    evaluate(outer_cycles(rich,minimum))


if __name__=='__main__':
    main()
