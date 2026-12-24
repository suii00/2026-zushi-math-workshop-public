"""Verify the Knödel lower schedule and arithmetic in the central-call obstruction."""
import argparse
from fractions import Fraction

from balanced_gossip import upper
from gossip_bounds import check_schedule


def knodel(n):
    assert n>=2 and n%2==0
    half=n//2
    k=n.bit_length()-1
    calls=[]
    for j in range(k):
        calls.extend((a,half+(a+(1<<j)-1)%half) for a in range(half))
    assert len(calls)==n*k//2
    return calls


def check_lower(n):
    calls=knodel(n)
    reached=check_schedule(range(n),calls)
    k=n.bit_length()-1
    assert reached==n*(1<<k)
    print(n,len(calls),reached,n*n-reached)


def near_optimal_trees(p):
    """Enumerate internal-node counts by depth at 2^p+1 leaves and scaled loss ≤1."""
    count=1<<p
    best=p*count+1
    found=[]
    def future(slots,needed,weight):
        value=0
        while needed and slots:
            use=min(needed,slots)
            value+=use*weight
            needed-=use
            slots=2*use
            weight/=2
        return value
    def visit(levels,slots,needed,weight,value):
        if not needed:
            if best-value<=1:
                found.append((tuple(levels),best-value))
            return
        for used in range(min(slots,needed),0,-1):
            new=value+used*weight
            if new+future(2*used,needed-used,weight/2)>=best-1:
                visit(levels+[used],2*used,needed-used,weight/2,new)
    visit([],1,count,Fraction(count),0)
    regular=tuple(1<<i for i in range(p))+(1,)
    exceptional=regular[:-2]+((1<<(p-1))-1,2)
    assert set(found)=={(regular,0),(exceptional,1)}
    return len(found)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--profiles',action='store_true',help='also replay the independent scalar enumeration at n=18')
    args=parser.parse_args()
    print('n Knödel-edges reached missing')
    for n in (12,16,18,22,26,30,34,66):
        check_lower(n)
    print('n floor-U missing-budget max-long-per-endpoint central-lower')
    for n in (18,22,26,30,34,66):
        k=n.bit_length()-1
        edges=int(upper(n))
        slack=(upper(n)-edges)*(2 << k)
        bound=2*(n-(1 << k))
        central=1 << ((k+2)//2)
        print(n,edges,slack,bound,central)
    assert upper(18)==37+Fraction(1,8)
    assert all(near_optimal_trees(p)==2 for p in range(3,10))
    print('full binary tree profiles with scaled loss ≤1: exactly two for each p=3..9')
    if args.profiles:
        from size_flow import profiles
        shapes,_=profiles(18,37,all_profiles=True)
        hist=[tuple((s,c) for s,c in enumerate(a,1) if c) for a in shapes]
        assert set(hist)=={((18,18),),((17,4),(18,14)),((16,2),(18,16))}
        print('independent scalar profiles',sorted(hist))


if __name__=='__main__': main()
