"""Compare ordinary P-completions and cap-dependent winning moves on sorted triples."""
from itertools import combinations_with_replacement
from pathlib import Path
from collections import Counter
import sys
root=Path(__file__).resolve().parents[2];sys.path.insert(0,str(root/'research-round-7/games'))
from complements_extension import table

def run(m,more):
    inf=2*m+1;t={};count=Counter(); first=None; row=[]
    for c in range(m+1):
        for b in range(c+1):
            for a in range(b+1):
                x=(a,b,c); threshold=inf;static=False
                for i,n in enumerate(x):
                    if i and n==x[i-1]:continue
                    for take in range(1,n+1):
                        nxt=list(x);nxt[i]-=take; nxt=tuple(sorted(nxt))
                        w=t[nxt]
                        if w==inf:static=True
                        if w>2*take:threshold=min(threshold,take)
                t[x]=threshold
                assert (threshold==inf)==(more[a,b]==c)
                if threshold==inf:count['P']+=1
                elif static:count['has direct P move']+=1
                else:
                    count['requires finite cap']+=1
                    if first is None:first=x,threshold
                    if (a,b)==(3,4):row.append((c,threshold))
    print('max heap',m,'total',len(t),'outcomes',dict(count),'first requiring cap',first)
    print('pair(3,4) lacking direct P reply',row)
if __name__=='__main__':run(int(sys.argv[2]),table(sys.argv[1]))
