"""A horizontal cross-section obstruction to translating the fixed upper cap."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-4/geometry"))
import upper16

N = upper16.N
mask = "".join((upper16.HERE / "upper16.hex").read_text().split())
tile = {f for f in upper16.faces() if int(mask[42*f[1]+f[0]],16) & (1<<f[2])}
columns = [[] for _ in range(N)]
for f in tile:
    tri = upper16.vertices(*f)
    for j in range(min(x for x,y in tri),max(x for x,y in tri)):
        columns[j].append(tri)

@lru_cache(None)
def marginal(t):
    """Vertical slice length at a noninteger horizontal coordinate."""
    t %= N
    assert t.denominator > 1
    total = 0
    for tri in columns[int(t)]:
        hits = [y+(v-y)*(t-x)/(u-x)
                for (x,y),(u,v) in zip(tri,tri[1:]+tri[:1]) if min(x,u)<t<max(x,u)]
        if hits: total += max(hits)-min(hits)
    return total

if __name__ == "__main__":
    upper16.verify_gluings(tile)
    samples = [F(j,4) for j in range(1,4*N,2)]
    distinct = {marginal(t) for t in samples}
    assert len(distinct)>1
    best = []
    for k in range(2*N):
        shift=F(k,2)
        if all(marginal(t-shift)+marginal(-t-shift)==marginal(t)+marginal(-t) for t in samples):
            best.append(shift)
    print("vertical slice min/max",min(distinct),max(distinct),"at 1/4 and 3/4 column probes")
    print("half-grid translation residues passing necessary slice equations",[str(q) for q in best])
    assert best == [0,32]
    for shift in best:
        triangles = set()
        for f in tile:
            raw = [(x+int(shift),y) for x,y in upper16.vertices(*f)]
            offset = N*(min(x for x,y in raw)//N)
            triangles.add(tuple(sorted((x-offset,y) for x,y in raw)))
        counts = Counter()
        for _ in range(4):
            counts.update(triangles)
            triangles = {tuple(sorted((N-y,x) for x,y in tri)) for tri in triangles}
        print("shift",shift,"covered triangles",len(counts),"positive coverage multiplicities",sorted(Counter(counts.values()).items()))
        assert len(counts)==7056 and set(counts.values())=={1}
