"""Cross-check the seventeen-old hard sets in rational and integer coordinates."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

from audit_low_usefulness import OLD, ON, bits, population
from seven_general15 import DELETIONS, pivot_profile, possible

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-10/geometry"))
from replace15 import configurations, lines, rational_certificate


def main():
    points = configurations()[1]
    assert points == [(Fraction(x,z),Fraction(y,z)) for x,y,z in OLD]
    rows = []
    for ids, score in lines(points):
        (x,y),(u,v) = (points[i] for i in ids[:2])
        a,b,c = y-v,u-x,x*v-y*u
        values = [(a*s+b*t+c)/(a or b) for s,t in points]
        rows.append((ids,score,[(w>0)-(w<0) for w in values]))
    counts = Counter()
    for dead in DELETIONS:
        rational_hard,rational_caps = rational_certificate(rows,set(dead),7)
        hard,_,active = pivot_profile(dead)
        assert hard == bits(rational_hard)
        integer_caps = [int(r>=4) for r in range(2,8)]
        for i,delta in active:
            order = [j for j in ON[i] if j not in dead]
            for r in range(2,8):
                covered = bits(order[k] for k in possible(len(order),delta,r)) & hard
                integer_caps[r-2] = max(integer_caps[r-2],population(covered))
        assert tuple(integer_caps) == rational_caps
        counts[len(rational_hard)] += 1
    print("independent rational/ordinal agreement on hard sets and 2–7-new capacities", sum(counts.values()))
    print("deletions by hard pivots", sorted(counts.items()))


if __name__ == "__main__":
    main()
