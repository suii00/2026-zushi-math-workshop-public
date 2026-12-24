"""Check all incidences used in the three-new-point obstruction for the 21-point set."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-4/geometry"))
from extend15 import configurations


def collinear(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) == (b[1]-a[1])*(c[0]-a[0])


points = configurations()[1]
formal = Path(__file__).with_name("OldLines15.lean").read_text().split("def points :",1)[1].split("def onLine",1)[0]
triples = [tuple(map(int,m)) for m in re.findall(r"⟨(-?\d+),(-?\d+),(\d+)⟩",formal)]
assert [(Fraction(x,z),Fraction(y,z)) for x,y,z in triples] == points
lines = {frozenset(i for i, c in enumerate(points) if collinear(a, b, c))
         for a, b in combinations(points, 2)}
lengths = Counter(map(len, lines))
uncovered = set(range(len(points))) - set().union(*(l for l in lines if len(l) >= 5))
threes = sorted(tuple(sorted(l)) for l in lines if len(l & uncovered) == 3)
assert lengths == {2: 135, 3: 15, 5: 3}
assert sum(len(l)*(len(l)-1)//2 for l in lines) == 210
assert len(uncovered) == 9 and len(threes) == 3
assert len(set().union(*map(set, threes))) == 6
print("Old determined-line sizes:", sorted(lengths.items()))
print("Off the three 5-point lines:", sorted(uncovered))
print("Old lines through three of those nine points:", threes)
print("Their union covers six of nine; three further points cannot produce minimum imbalance 3.")
