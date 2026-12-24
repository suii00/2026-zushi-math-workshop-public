from pathlib import Path
import sys
root=Path(__file__).resolve().parents[2];sys.path.insert(0,str(root/'research-round-7/games'))
from diagonal import tables,closure
from math import lcm

def profiles(b,limit,cut):
    allrows=tables(b,limit); side=limit+1
    maxwidth=0; periods={}
    for key,a in allrows.items():
        rays=[[a[(m+(d if flip else 0))*side+m+(0 if flip else d)] for m in range(limit+1-d)]
              for d in range(10) for flip in range(1 if d==0 else 2)]
        p=next((p for p in range(1,(limit-cut-9)//2+1)
                if all(r[cut:-p]==r[cut+p:] for r in rays)),0)
        periods[p]=periods.get(p,0)+1
        for u in range(side):
            for v in range(side):
                d=abs(u-v);i=u*side+v
                if d>maxwidth and a[i]!=a[i-(side if u>v else 1)]:maxwidth=d
    if 0 in periods:
        print('bmax',b,'unresolved tail periods',periods);return
    p=lcm(*periods)
    onset=max([0]+[m+1 for a in allrows.values() for d in range(maxwidth+1)
                     for flip in range(1 if d==0 else 2) for m in range(limit-d-p+1)
                     if a[(m+(d if flip else 0))*side+m+(0 if flip else d)]!=
                     a[(m+p+(d if flip else 0))*side+m+p+(0 if flip else d)]])
    print('bmax',b,'box',limit,'tail start',cut,'slice periods',periods,'lcm',p,'onset',onset,'width',maxwidth)
    if p+onset+maxwidth+1<limit:closure(b,allrows,limit,onset,p,maxwidth)
if __name__=='__main__':profiles(*map(int,sys.argv[1:]))
