"""Replay fixed templates by edge subsets and affine rational orientations."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, OLD_SET
from sixteen_general_bound15 import ORIGIN
from sixteen_general_placements15 import filtered_deletions, placements, support_choices


def intersection(line,other):
    a,b,c = line
    u,v,w = other
    den = a*v-b*u
    if den:
        return Fraction(b*w-c*v,den),Fraction(c*u-a*w,den)


@cache
def affine(p):
    return Fraction(p[0],p[2]),Fraction(p[1],p[2])


def det(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])


def sign(n):
    return (n>0)-(n<0)


def some_balanced_line(points):
    return any(not sum(sign(det(p,q,r)) for r in points)
               for p,q in combinations(points,2))


def edge_subsets(support,assigned=None):
    forbidden = {affine(p) for p in OLD_SET | {ORIGIN}}
    if assigned is not None:
        forbidden.add(assigned)
    edges = []
    for i,j in combinations(range(len(support)),2):
        p = intersection(LINES[support[i][0]],LINES[support[j][0]])
        if p is not None and p not in forbidden:
            edges.append((i,j,p))
    suffix = [None]*(len(edges)+1)
    suffix[-1] = (0,)*len(support)
    for k in reversed(range(len(edges))):
        a,b,_ = edges[k]
        suffix[k] = tuple(n+(j==a or j==b) for j,n in enumerate(suffix[k+1]))

    def choose(k,need,used):
        if not any(need):
            yield frozenset(used)
            return
        if any(n>available for n,available in zip(need,suffix[k])):
            return
        a,b,p = edges[k]
        if need[a] and need[b]:
            reduced = tuple(n-(j==a or j==b) for j,n in enumerate(need))
            yield from choose(k+1,reduced,used+(p,))
        yield from choose(k+1,need,used)

    yield from choose(0,tuple(r for _,r in support),())


def main():
    checked = Counter()
    for dead,hard,rows,counts in filtered_deletions():
        old = tuple(affine(p) for i,p in enumerate(OLD) if i not in dead)
        for support in support_choices(rows,hard,counts):
            assert sum(r for _,r in support)==16
            first = {frozenset(map(affine,pts)) for pts in placements(support)}
            other = set(edge_subsets(support))
            assert first==other
            checked["support vectors"] += 1
            for pts in other:
                assert len(pts)==8 and some_balanced_line(old+tuple(sorted(pts)))
                checked["fixed templates with a zero-imbalance line"] += 1
    print(dict(checked))


if __name__=="__main__":
    main()
