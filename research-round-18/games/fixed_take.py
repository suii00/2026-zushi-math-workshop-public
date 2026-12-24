"""Check the exceptional fixed-take density against direct unrestricted game thresholds."""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-17/03-global-fibonacci'))
from verify_tiling import construct, prefix
from math import inf

fib=[0,1]
while fib[-1]<60000: fib.append(fib[-1]+fib[-2])

def indices(x):
    out=[]
    for j in reversed(range(2,len(fib))):
        if x>=fib[j]: out.append(j); x-=fib[j]
    return out[::-1]

length=30001
rows=prefix(length)
markers=[(x,indices(x)) for x in range(1,length+9)]
markers=[(x,js) for x,js in markers if js[0]>=14]
# The coefficients of phi**(-n) in the basis (1, phi).
def inverse_power(n):
    a,b=1,0
    for _ in range(n):
        a,b=b-a,a
    return a,b


tiles,_=construct()
worst=0
discrepancies=[]
for d in range(1,128):
    first=next(j for j in range(2,len(fib)) if fib[j]>2*d)
    for key in rows:
        weights=[sum(x is None or x>2*d for x in tiles[tag][key]) for tag in ('S','O','E')]
        s,o,e=weights
        observed=tuple((s+o)*a+e*b for a,b in zip(inverse_power(14),inverse_power(15)))
        formula=inverse_power(first-2) if key!=(3,4) else (0,0)
        if key==(4,6):
            for j in range(2,len(fib)):
                change=int(j%2==1 and fib[j]==2*d)-int(j%2==0 and fib[j]==2*d+1)
                if change:
                    formula=tuple(a+change*b for a,b in zip(formula,inverse_power(j+2)))
        if observed!=formula:
            worst=max(worst,d)
            discrepancies.append((d,key,weights,observed,formula))
assert worst==10
print('exact tile densities compared for',127*len(rows),'row/take pairs; last disagreement',worst)
for record in discrepancies:
    if record[0]==worst:print('d, row, S/O/E counts, actual and predicted coefficients',record)
for d in [128,129,187,188,189,304,305,306,492,493,494,798,1292,3382,5473]:
    counts={}; overrides=Counter()
    for key,row in rows.items():
        actual={u for u in range(length) if row[u]>2*d}
        expected=set()
        if key!=(3,4):
            c=row.index(inf); expected.add(c)
            def shift(js):
                if not js: return c
                if key==(4,6): return 9+(js[0]%2)
                return {(1,6):16,(3,6):18,(6,6):-8}.get(key,c)
            for x,js in markers:
                loc=x+shift(js)
                if not 0<=loc<length: continue
                j=js[0]
                if len(js)==1:
                    win=loc-c>2*d
                else:
                    win=fib[j]>2*d
                    if key==(4,6) and js[1]%2!=j%2:
                        if j%2 and fib[j]==2*d: win=True; overrides['added']+=1
                        if not j%2 and fib[j]==2*d+1: win=False; overrides['removed']+=1
                if win: expected.add(loc)
        assert expected==actual,(d,key,sorted(expected^actual)[:2])
        counts[key]=len(actual)
    print('d',d,'matched 28 rows, exceptional row',counts[4,6],'one pile',counts[0,0],
          'two-digit exceptional counts',overrides['added'],overrides['removed'])
