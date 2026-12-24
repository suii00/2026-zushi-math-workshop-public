"""Check every real four-point collinear extension of 20 retained Table 3 points."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH, meet, side
from collinear_insert15 import insert
from four_triples import cross
from rotating_extension import orbit


def minimum_off(score, r):
    remaining = 4-r
    return min((abs(score+2*j-remaining) for j in range(remaining+1)
                if abs(score+2*j-remaining) >= 2), default=25)


def hard_capacity(deleted):
    hard = set(range(21)) - {deleted}
    usable = []
    for i in RICH:
        order = tuple(j for j in ON[i] if j != deleted)
        if len(order) < 3:
            continue
        score = BASE[i]-OLD_SIGNS[deleted][i]
        d = minimum_off(score,0)
        for j,o in enumerate(order):
            if abs(2*j+1-len(order)) > d:
                hard.discard(o)
        usable.append((i,order,minimum_off(score,1)))
    caps = []
    for i,order,d in usable:
        # On a line containing one new point, t old points precede it.
        caps.append(max(sum(p in hard and abs(2*(j+(j>=t))-len(order)) > d
                            for j,p in enumerate(order)) for t in range(len(order)+1)))
    assert len(hard) == 14 and max(caps) == 2
    return hard, [i for i,_,_ in usable]


def main():
    hubs = {p for i,j in combinations(RICH,2) if (p := meet(LINES[i],LINES[j]))}
    degrees = Counter(sum(not side(LINES[i],p) for i in RICH) for p in hubs)
    assert degrees == {2:75,3:1}
    lines = {cross(p,q) for p,q in combinations(hubs,2)}
    print("external rich intersections by degree", dict(sorted(degrees.items())),
          "carriers through two intersections", len(lines))
    total = 0
    for d,p in enumerate(OLD):
        if p != min(orbit(p)):
            continue
        old = tuple(q for j,q in enumerate(OLD) if j != d)
        hard, rich = hard_capacity(d)
        axes = [l for l in lines if sum(not side(l,q) for q in old) < 2]
        selected = []
        for axis in axes:
            hits = Counter(q for i in rich if (q := meet(axis,LINES[i])))
            if sum(sorted(hits.values(),reverse=True)[:4]) >= 7:
                selected.append(axis)
        assert all(insert(old,axis,4,2) is None for axis in selected)
        print("deleted",d,"hard old pivots",len(hard),"axes with at most one old",len(axes),
              "axes with enough hits",len(selected),"successful insertions 0",flush=True)
        total += len(selected)
    assert total == 195


if __name__ == "__main__":
    main()
