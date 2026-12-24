"""Enumerate all low-rich-incidence role profiles for six thin witnesses."""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-16/geometry'))
import fifteen_three_triples15 as trial

# For six thin supports the origin is excluded. Only records of cost <=5
# are sought. The additive role DP prunes larger costs monotonically.
trial.RICH_CAP = (*trial.RICH_CAP[:6],5)
counts = Counter()
remaining = Counter()
for j,dead in enumerate(trial.deletions(),1):
    for origin,hard,full,rich,thin,allowed in trial.arithmetic(dead,6,6):
        assert not origin
        for used in allowed:
            counts[used] += 1
            if j > 1100:
                remaining[used] += 1
print('full deletion representatives',j,'low rich incidences and numbers of eligible representatives',sorted(counts.items()))
print('eligible representatives still outside the placement replay (indices 1101..18102):',sorted(remaining.items()))
