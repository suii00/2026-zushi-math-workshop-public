"""Useful four-new line supported by an original pair and two or three useful triples."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH, bits, meet, side
from seven_general15 import (DELETIONS, compatible_fixed_lines, might_survive,
                             pivot_profile, placements, population, possible, possible_pivots)

AXIS = (0,1,2,3)
TRIPLE = ((0,4,5),(1,4,6),(2,5,6))


def patterns():
    # A useful triple is a side of the triangle outside the four-new line.
    # Permuting these three outside points lets us place all rich sides first.
    result = set()
    for n in (2,3):
        high = (AXIS,) + TRIPLE[:n]
        ordinary = tuple(e for e in combinations(range(7),2)
                         if all(not set(e) <= set(line) for line in high))
        for axis_rich in (0,1):
            for nrich in range(n+1):
                fixed_rich = ((AXIS,) if axis_rich else ()) + TRIPLE[:nrich]
                short = (() if axis_rich else (AXIS,)) + TRIPLE[nrich:n]
                axis_capacity = 2 + axis_rich
                for q in range(max(0,(12-axis_capacity-2*n)//2), min(7,len(ordinary))+1):
                    for pairs in combinations(ordinary,q):
                        degrees = [sum(v in row for row in fixed_rich+pairs) for v in range(7)]
                        if max(degrees)>3 or degrees.count(3)>1: continue
                        if any(max(degrees[v] for v in row)>2 or sum(degrees[v]>=2 for v in row)>1
                               for row in short): continue
                        result.add((axis_rich,n,nrich,q))
                        break
    return sorted(result)


def supports(dead):
    hard,pair,active = pivot_profile(dead)
    rows = []
    for i,indices in enumerate(ON):
        keep = [x for x in indices if x not in dead]
        score = BASE[i]-sum(OLD_SIGNS[x][i] for x in dead)
        def mask(k):
            return hard & bits(keep[j] for j in possible(len(keep),score,k))
        rows.append((pair.get(i,0),mask(3) if len(keep)>=2 else 0,mask(4),score))
    return hard,rows,active


def export(path, size, limit):
    points = {}
    xs = [[-1]*len(LINES) for _ in LINES]
    for i,j in combinations(range(len(LINES)),2):
        p = meet(LINES[i],LINES[j])
        if p is not None: xs[i][j] = xs[j][i] = points.setdefault(p,len(points))
    cases = []
    for dead in DELETIONS:
        hard,rows,_ = supports(dead)
        if population(hard)==size:
            cases.append((dead,hard,rows))
            if limit and len(cases)>=limit: break
    pats = [p for p in patterns() if 2+p[0]+2*(p[1]+p[3])>=size]
    with path.open('w') as f:
        print(len(LINES),len(points),len(pats),len(cases),file=f)
        print(*(int(i in RICH) for i in range(len(LINES))),file=f)
        for xsrow in xs: print(*xsrow,file=f)
        for p in points: print(*(side(l,p) for l in LINES),file=f)
        for p in pats: print(*p,file=f)
        for dead,hard,rows in cases:
            print(*dead,hard,file=f)
            print(*(str(x) for row in rows for x in row[:3]),file=f)


def replay(path):
    counts = Counter()
    previous = None
    for row in path.read_text().splitlines():
        fields = tuple(map(int,row.split()))
        dead = fields[:4]
        if dead!=previous:
            hard,profile,active = supports(dead)
            old = tuple(p for i,p in enumerate(OLD) if i not in dead)
            previous = dead
        q,axis = fields[4:6]
        pair,tri = fields[6:6+q],fields[6+q:]
        lines = pair+(axis,)+tri
        demands = (2,)*q+(4,)+(3,)*len(tri)
        points = tuple(sorted(meet(LINES[i],LINES[j]) for i,j in combinations((axis,)+tri,2)))
        counts['supports']+=1
        for fixed,moving in placements(lines,demands,points):
            counts['placements']+=1
            actual = 0
            for i,k in zip(lines,demands):
                mask = profile[i][{2:0,3:1,4:2}[k]]
                actual |= possible_pivots(old,fixed,moving,i,mask,profile[i][3])
            if hard & ~actual: continue
            counts['pivot survivors']+=1
            if not might_survive(old,fixed,moving,active,False): continue
            counts['fixed-line survivors']+=1
            if compatible_fixed_lines(old,fixed,moving,lines,False):
                counts['unresolved']+=1
                print('unresolved',dead,lines,fixed,moving,flush=True)
    print(dict(counts),flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path)
    parser.add_argument('--replay',type=Path)
    parser.add_argument('--hard',type=int,choices=(11,13,15,17),default=11)
    parser.add_argument('--limit',type=int,default=0)
    args = parser.parse_args()
    if args.export: export(args.export,args.hard,args.limit)
    elif args.replay: replay(args.replay)
    else:
        for p in patterns(): print(*p)
