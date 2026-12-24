"""Prepare exact intersection tables for the three-slim short-axis search."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path

from audit_low_usefulness import LINES,OLD,bits,cross,meet,side
from sixteen_disjoint_short_four15 import DATA,EQUATIONS
from sixteen_short_layouts15 import fresh_meet
from sixteen_three_slim_short_origin15 import slim_triples
from sixteen_two_slim15 import SLIM,rare_crossings,rich_through
from sixteen_two_slim_short_four15 import rich_crossings


@cache
def axis_data():
    known = set(EQUATIONS)
    contacts = defaultdict(set)
    for i in SLIM:
        for p in rich_crossings(i):
            for old in OLD:
                axis = cross(p,old)
                if axis not in known:
                    contacts[axis].add(p)
    candidates = {axis for axis,points in contacts.items() if len(points)>=2}
    for i,j in combinations(SLIM,2):
        if p := meet(LINES[i],LINES[j]):
            for old in OLD:
                axis = cross(p,old)
                if axis in contacts and p not in contacts[axis]:
                    candidates.add(axis)
    rows = [(i,EQUATIONS[i],data) for i,data in DATA.items() if i>=len(LINES)]
    for axis in sorted(candidates):
        signs = tuple(side(axis,p) for p in OLD)
        on = tuple(i for i,s in enumerate(signs) if not s)
        assert len(on)==1
        pos,neg = (bits(i for i,s in enumerate(signs) if s==t) for t in (1,-1))
        index = len(EQUATIONS)+len(rows)-(len(DATA)-len(SLIM))
        rows.append((index,axis,(on,(),False,pos,neg)))
    return tuple(rows)


def write_tables(path):
    points = {}
    degree = []

    def index(p):
        if p is None:
            return -1
        if p not in points:
            points[p] = len(points)
            degree.append(len(rich_through(p)))
        return points[p]

    pair = [[-1]*len(SLIM) for _ in SLIM]
    for a,b in combinations(range(len(SLIM)),2):
        pair[a][b] = pair[b][a] = index(meet(LINES[SLIM[a]],LINES[SLIM[b]]))
    rare = rare_crossings()
    rare_points = tuple(index(rare.get(i)) for i in SLIM)
    raw = axis_data()
    short = {i:j for j,i in enumerate(SLIM)}
    triples = tuple(tuple(short[i] for i in axes) for axes in slim_triples())
    crossings = [tuple(index(fresh_meet(LINES[i],axis)) for i in SLIM) for _,axis,_ in raw]
    doubles = [tuple(index(p) for p in data[1]) for _,_,data in raw]
    with path.open('w') as handle:
        print(len(SLIM),len(raw),len(degree),len(triples),file=handle)
        print(*degree,file=handle)
        print(*rare_points,file=handle)
        for row in pair:
            print(*row,file=handle)
        for hits,joined in zip(crossings,doubles):
            print(len(joined),*joined,*hits,file=handle)
        for row in triples:
            print(*row,file=handle)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table',type=Path)
    write_tables(parser.parse_args().table)
