"""Check the pair-minus-triple occurrence bound, globally and per letter."""
from collections import defaultdict
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-8/games'))
from return_pairs import sequence,intervals,ranks,data

a=sequence(1400000); ranks_at=ranks(a)
modes=defaultdict(list)
for d,first,j in intervals(a,1000000):
    if not d:continue
    scores=defaultdict(int);clean=[]; witness=None
    for t,x,inside in data(a,ranks_at,d,j):
        scores[x]+=1-inside
        if inside==0:
            clean.append(t);witness=x
    assert clean==[j-1]
    lb=sum(max(0,v) for v in scores.values())
    assert sum(scores.values())<=lb<=len(clean)
    modes[bool(sum(scores.values())>0),bool(lb>0)].append(d)
    print(d,'arrival',j,'witness letter',witness,'global lower',sum(scores.values()),'per-letter lower',lb)
for mode,ds in sorted(modes.items()):
    print('positive globally, per letter',mode,'count',len(ds),'gaps',ds)
