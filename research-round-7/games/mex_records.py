"""List the complete intervals on which each Van Eck prefix mex stays fixed."""
import argparse
from itertools import accumulate
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-4/games'))
from van_eck_forcing import sequence

def intervals(a,limit):
    first={}
    for i,v in enumerate(a):first.setdefault(v,i)
    last=-1
    for gap in range(len(a)):
        j=first.get(gap)
        if j is None:
            if last<limit: raise ValueError('increase sequence horizon')
            break
        if j>last:
            yield gap,last+1,j
            last=j
            if last>=limit:break

def main():
    p=argparse.ArgumentParser();p.add_argument('limit',type=int);args=p.parse_args()
    a=sequence(3*args.limit+1)
    records=list(intervals(a,args.limit))
    fail=[]
    for gap,lo,j in records:
        start=max(100,lo);end=min(args.limit,j//2)
        if start<=end:fail.append((gap,start,end,j))
    print('max_N',args.limit,'record intervals',len(records),'last',records[-1])
    print('fail intervals',*fail,sep='\n')
    print('fail prefix count',sum(end-start+1 for _,start,end,_ in fail))
if __name__=='__main__':main()
