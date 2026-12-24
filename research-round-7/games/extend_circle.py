"""Insert two new vertices by cutting two compatible directed edges."""
from itertools import combinations
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-4/games'))
from prime_repairs import edges,prime_by_division,sieve

def circles():
    for row in (ROOT/'research-round-6/games/prime.log').read_text().splitlines():
        items=row.split()
        yield [int(v) for v in items[items.index('circle')+1:]]

def options(c,prime):
    n=len(c)
    for x,y in [(n+1,n+2),(n+2,n+1)]:
        hits=[i for i,(a,b) in enumerate(edges(c)) if prime[a*x-1] and prime[b*y-1]]
        yield x,y,hits

def insert(c,x,y,i,j):
    assert i<j
    return c[:i+1]+[x]+c[i+1:j+1][::-1]+[y]+c[j+1:]

def verify(c):
    assert sorted(c)==list(range(1,len(c)+1))
    assert all(prime_by_division(a*b-1) for a,b in edges(c))

def main():
    prime=sieve(153**2)
    failures=[];total=0
    for c in circles():
        opts=list(options(c,prime)); count=sum(len(h)*(len(h)-1)//2 for _,_,h in opts);total+=count
        for x,y,hits in opts:
            for i,j in combinations(hits,2):verify(insert(c,x,y,i,j))
        if not count: failures.append(len(c))
        print(len(c),*[len(h) for _,_,h in opts],count)
    print('no two-edge extension',failures,'verified extensions',total)
if __name__=='__main__':main()
