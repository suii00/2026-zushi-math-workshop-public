"""Check the remaining old supports against positions and all fixed-point lines."""
import argparse
from collections import Counter
from itertools import combinations, groupby
from pathlib import Path

from audit_low_usefulness import LINES, OLD, cross, fixed_signs, side
from seven_general15 import (can_reach_three, intersections, pivot_profile, placements,
                             possible_pivots)
from seven_one_triple15 import triple_pivots


def run(path):
    counts=Counter()
    with open(path) as f:
        records=(tuple(map(int,line.split())) for line in f)
        for number,(deleted,group) in enumerate(groupby(records,key=lambda row:row[:4])):
            if number%32==0:
                placements.cache_clear()
                intersections.cache_clear()
            hard,pair,active=pivot_profile(deleted)
            triple=triple_pivots(deleted,hard,active)
            score=dict(active)
            old=tuple(p for j,p in enumerate(OLD) if j not in deleted)
            for row in group:
                pairs,rich,short=row[4:7]
                lines=row[7:]
                need=(2,)*pairs+(3,)*(rich+short)
                assert len(lines)==len(need)
                counts["support choices"]+=1
                for fixed,free in placements(lines,need):
                    counts["placements"]+=1
                    covered=0
                    for i,line in enumerate(lines):
                        pivots=pair[line] if i<pairs else triple[line]
                        covered|=possible_pivots(old,fixed,free,line,pivots,score[line])
                    if hard&~covered:
                        continue
                    counts["pivot survivors"]+=1
                    shifts=fixed_signs(fixed)
                    if any(not can_reach_three(LINES[i],s+shifts[i],free) for i,s in active):
                        continue
                    counts["old-line survivors"]+=1
                    points=old+fixed
                    determined={cross(p,q) for p,q in combinations(points,2)}
                    if any(not can_reach_three(l,sum(side(l,p) for p in points),free)
                           for l in determined):
                        continue
                    counts["determined-line survivors"]+=1
                    print("survivor",deleted,lines,fixed,free,flush=True)
    return counts


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    print(dict(run(parser.parse_args().input)))
