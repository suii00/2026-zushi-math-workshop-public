"""Cross-check the witnesses by a labeled, unsorted DP retaining four option sets."""
import json
from itertools import product
from pathlib import Path
from make_clique import certificate


def check():
    cert,canonical=certificate(23)
    n=cert['bound']+1
    seen=[set() for _ in range(4)]
    winning={}
    for x in product(range(n),repeat=4):
        lines=[x[:j]+x[j+1:] for j in range(4)]
        terminal=sum(v>0 for v in x)<=1
        lose=terminal or all(t not in col for t,col in zip(lines,seen))
        if lose:
            for t,col in zip(lines,seen):col.add(t)
        winning[x]=not lose
        assert lose==canonical[tuple(sorted(x))]
    prefixes=cert['prefixes'];pair_seen=set()
    for i,j,s in cert['witnesses']:
        assert 0<=j<i<len(prefixes) and (i,j) not in pair_seen
        pair_seen.add((i,j))
        def complete(k):
            width,low=prefixes[k]
            x=tuple(t+q*(2**width) for t,q in zip(low,s))
            assert len(x)==4 and 0<x[0]<=x[1]<=x[2]<=x[3]<n
            assert width+max(s).bit_length()==x[3].bit_length()
            return x
        assert winning[complete(i)]!=winning[complete(j)]
    assert len(pair_seen)==len(prefixes)*(len(prefixes)-1)//2
    print(f'Independently checked every outcome in {n**4} labeled positions and {len(pair_seen)} unordered pairs.')
    import hashlib
    print('Witness JSON SHA-256:',hashlib.sha256((json.dumps(cert,separators=(',',':'))+'\n').encode()).hexdigest())

if __name__=='__main__':check()
