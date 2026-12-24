"""At a record gap's first occurrence, count equal endpoints by internal matches."""
import sys
from pathlib import Path
from collections import Counter,defaultdict
from array import array
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/games'))
from mex_records import intervals,sequence

def ranks(a):
    count=defaultdict(int); out=array('I')
    for x in a:out.append(count[x]);count[x]+=1
    return out

def data(a,r,gap,arrival):
    # (t-gap,t) are input positions. The induced output is at t+1.
    for t in range(gap,arrival):
        x=a[t]
        if x==a[t-gap]:yield t,x,r[t]-r[t-gap]-1

def main():
    a=sequence(1400000);r=ranks(a)
    for d,lo,j in intervals(a,1000000):
        if d not in (53,127):continue
        z=Counter(); symbols=Counter(); ending=None
        for t,x,inside in data(a,r,d,j):
            z[inside]+=1;symbols[x]+=1
            if not inside:
                assert ending is None
                ending=(t,x,r[t])
        assert ending[0]==j-1 and a[j]==d
        print('gap',d,'mex interval',lo,j,'pairs',sum(z.values()),'blocked',sum(z.values())-1,
              'witness position,symbol,prior occurrences',ending,'blocked multiplicities',sorted(z.items()))
if __name__=='__main__':main()
