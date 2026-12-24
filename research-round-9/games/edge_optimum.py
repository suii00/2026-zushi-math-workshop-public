"""Exact maximum number of inherited edges at each saved round-eight splice."""
from pathlib import Path
import sys
from collections import Counter
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/games'))
from extend_circle import circles,insert,sieve,verify,edges
prime=sieve(1002**2)
for circle in list(circles())[:2]:
    summary=Counter();first={}
    for row in (ROOT/f'research-round-8/games/chain-{len(circle)}.txt').read_text().splitlines():
        n,x,y,i,j=map(int,row.split())
        assert n==len(circle)
        adjacent=bool(prime[x*y-1])
        single=adjacent and any((prime[a*x-1] and prime[b*y-1]) or (prime[a*y-1] and prime[b*x-1])
                                for a,b in edges(circle))
        reason='one cut' if single else ('two cuts: no attachment' if adjacent else 'two cuts: composite product')
        summary[reason]+=1;first.setdefault(reason,n)
        circle=insert(circle,x,y,i,j);verify(circle)
    print('end',len(circle),'counts',dict(summary),'first',first)
