"""Independent subset enumeration and rotated-line checks for the four-axis catalog."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

from audit_low_usefulness import LINES, OLD, bits, meet, side
from seven_general15 import pivot_profile


def subsets(lines, demand, mandatory):
    equations = tuple(LINES[i] for i in lines)

    def incidents(point):
        return tuple(i for i,l in enumerate(equations) if not side(l,point))

    need = list(demand)
    for point in mandatory:
        for i in incidents(point):
            need[i] -= 1
            if need[i] < 0:
                return
    points = {p for l,m in combinations(equations,2) if (p := meet(l,m)) is not None}
    points.difference_update(mandatory)
    choices = []
    for p in points:
        hit = incidents(p)
        if all(need[i] for i in hit):
            choices.append((p,hit))
    free = 7-len(mandatory)
    shortage = sum(need)
    degree_ceiling = sorted((len(hit) for _,hit in choices),reverse=True)
    for n in range(free+1):
        if shortage-sum(degree_ceiling[:n]) > free-n:
            continue
        for selected in combinations(choices,n):
            if shortage-sum(len(hit) for _,hit in selected) > free-n:
                continue
            used = [0]*len(lines)
            for _,hit in selected:
                for i in hit:
                    used[i] += 1
            if all(a <= b for a,b in zip(used,need)):
                yield mandatory+tuple(p for p,_ in selected), tuple(b-a for a,b in zip(used,need))


def pivot_mask(old_ids, fixed, lines, deficits):
    unknown = 7-len(fixed)-sum(deficits)
    old = tuple(OLD[i] for i in old_ids)
    equations = tuple(LINES[i] for i in lines)
    covered = set()
    for i,(a,b,c) in enumerate(equations):
        line = (a,b,c)
        fixed_on = tuple(p for p in (*old,*fixed) if side(line,p)==0)
        fixed_balance = sum(side(line,p) for p in (*old,*fixed))
        deltas = {0}
        for _ in range(unknown):
            deltas = {d+s for d in deltas for s in (-1,1)}
        for j,(u,v,w) in enumerate(equations):
            if i == j:
                continue
            if a*v != b*u:
                for _ in range(deficits[j]):
                    deltas = {d+s for d in deltas for s in (-1,1)}
            else:
                p = (-w,0,u) if u else (0,-w,v)
                frozen = side(line,p) * (1 if p[2]>0 else -1) * deficits[j]
                deltas = {d+frozen for d in deltas}
        valid = tuple(abs(fixed_balance+d) for d in deltas if abs(fixed_balance+d)>=3)
        for j in old_ids:
            x,y,z = OLD[j]
            if side(line,OLD[j]) or j in covered:
                continue
            ray = sum((v>0)-(v<0) for s,t,w in fixed_on
                      for v in (b*(s*z-x*w)-a*(t*z-y*w),))
            if any(abs(ray+2*l-deficits[i])>d for l in range(deficits[i]+1) for d in valid):
                covered.add(j)
    return bits(covered)


def main(paths):
    counts = Counter()
    rows = set()
    hard_by_deletion = {}
    for path in paths:
        for row in Path(path).read_text().splitlines():
            record = tuple(map(int,row.split()))
            assert record not in rows
            rows.add(record)
            dead, q, axis = record[:4], record[4], record[5]
            pair, triple = record[6:6+q], record[6+q:]
            lines = pair+(axis,)+triple
            high = (axis,)+triple
            mandatory = tuple(meet(LINES[i],LINES[j]) for i,j in combinations(high,2))
            assert None not in mandatory and len(set(mandatory)) == len(mandatory)
            if dead not in hard_by_deletion:
                hard_by_deletion[dead] = pivot_profile(dead)[0]
            hard = hard_by_deletion[dead]
            old_ids = tuple(i for i in range(21) if i not in dead)
            counts["records"] += 1
            for fixed,deficits in subsets(lines,(2,)*q+(4,)+(3,)*len(triple),mandatory):
                counts["placements"] += 1
                if not hard & ~pivot_mask(old_ids,fixed,lines,deficits):
                    counts["unresolved"] += 1
                    print("unresolved",record,fixed,deficits)
    print(dict(counts))
    assert counts == {"records": 8163, "placements": 12156}


if __name__ == "__main__":
    main(sys.argv[1:])
