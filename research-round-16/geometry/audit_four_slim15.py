"""Build a rational pair-intersection table for the exhaustive four-slim audit."""
import argparse
from itertools import combinations
from pathlib import Path

from audit_low_usefulness import OLD
from audit_sharpness15 import affine, equation, evaluate
from audit_sixteen_general15 import intersection


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table",type=Path)
    args = parser.parse_args()
    old = {affine(p) for p in OLD}
    lines = {equation(p,q) for p,q in combinations(sorted(old),2)}
    rich = set(l for l in lines if sum(not evaluate(l,p) for p in old)>=3)
    slim = sorted(lines-rich)
    ext_crosses = {intersection(a,b) for a,b in combinations(sorted(rich),2)}-old-{None}
    rare = [int(any(not evaluate(l,p) for p in ext_crosses)) for l in slim]
    assert len(rich)==18 and len(slim)==135 and sum(rare)==9
    pairs = [[-1]*len(slim) for _ in slim]
    external = {}
    degree = []
    for i,j in combinations(range(len(slim)),2):
        p = intersection(slim[i],slim[j])
        if p is not None and p not in old:
            if p not in external:
                external[p] = len(external)
                degree.append(sum(not evaluate(l,p) for l in rich))
            pairs[i][j] = pairs[j][i] = external[p]
    with args.table.open("w") as f:
        print(len(slim),len(external),file=f)
        print(*rare,file=f)
        print(*degree,file=f)
        for row in pairs:
            print(*row,file=f)


if __name__=="__main__":
    main()
