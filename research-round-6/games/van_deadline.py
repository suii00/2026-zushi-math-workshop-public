"""Check every prefix in the proposed range and audit the shortest failing one."""
from bisect import bisect_left
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-4/games"))
from van_eck_forcing import sequence


def main():
    a=sequence(400000)
    first={}
    for i,x in enumerate(a):
        first.setdefault(x,i)
    missing=0
    bad=[]
    for n in range(1,100001):
        while first.get(missing,len(a))<n:
            missing+=1
        j=first.get(missing,len(a))
        if n>=100 and j>=2*n:
            bad.append((n,missing,j))
    print("prefixes",100000-100+1,"failed",len(bad))
    if bad:
        n,d,j=bad[0]
        assert d not in a[:2*n] and all(x in a[:n] for x in range(d))
        assert a[j]==d and d not in a[:j]
        print("first failure N, gap, appearance (zero-based)",n,d,j)
        histogram={}
        positions={}
        for t,x in enumerate(a[:j]):
            previous=positions.setdefault(x,[])
            if t>=d and a[t-d]==x:
                internal=len(previous)-bisect_left(previous,t-d+1)
                histogram[internal]=histogram.get(internal,0)+1
            previous.append(t)
        print("equal endpoints before first appearance, by internal multiplicity",sorted(histogram.items()))
    print("largest index/prefix ratio",max((first[x]/n,n,x,first[x]) for n,x,_ in bad) if bad else None)


if __name__ == "__main__":
    main()
