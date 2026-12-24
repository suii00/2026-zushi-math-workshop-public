"""Export the 97-point catalogue or replay specified last-point carrier candidates."""
import argparse
from itertools import combinations
from pathlib import Path

from audit_low_usefulness import OLD, RICH, LINES, meet
from collinear_insert15 import insert
from four_triples import cross


def catalogue():
    hubs = sorted({p for i,j in combinations(RICH,2) if (p := meet(LINES[i],LINES[j]))})
    assert len(hubs) == 76
    return (*OLD,*hubs)


def replay(source):
    points = catalogue()
    count = 0
    for line in source.read_text().splitlines():
        d,a,b,c,u,v = map(int,line.split())
        base = tuple(p for i,p in enumerate(OLD) if i!=d) + (points[a],points[b],points[c])
        result = insert(base,cross(points[u],points[v]),1,2)
        assert result is None,(line,result)
        count += 1
    assert count == 9
    print("remaining carrier cases",count,"successful last-point insertions 0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--survivors",type=Path)
    args = parser.parse_args()
    if args.survivors:
        replay(args.survivors)
    else:
        for p in catalogue():
            print(*p)
