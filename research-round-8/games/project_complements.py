"""Transfer exact P-triples to off-box pairs by heap permutation."""
import gzip
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2]
def project():
    out={}
    with gzip.open(ROOT/'research-round-7/games/complements-257-320.txt.gz','rt') as f:
        for line in f:
            a,b,c=map(int,line.split())
            if c<=320:continue
            for x,z in ((a,b),(b,a)):
                pair=(x,c)
                assert out.setdefault(pair,z)==z
    return out
if __name__=='__main__':
    out=project();counts=Counter(c for x,c in out)
    peak=max(counts,key=counts.get)
    print('new solved pairs with one coordinate >320',len(out),'distinct outer coordinates',len(counts),
          'max',max(counts),'most covered outer coordinate',peak,'witness count',counts[peak])
    print('pairs at maximum',[(p,v) for p,v in sorted(out.items()) if p[1]==max(counts)])
