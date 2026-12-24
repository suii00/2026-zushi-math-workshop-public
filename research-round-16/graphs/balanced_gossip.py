"""Construct sharp good edge labellings at dyadic multiples, and nearby lower bounds."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache

from gossip_bounds import check_schedule, greedy_counts


def upper(n):
    k = n.bit_length()-1
    return Fraction(n*(k-1),2) + Fraction(n*n,2 << k)


def balanced_schedule(groups, width):
    assert groups >= 1 and width >= groups and width & (width-1) == 0
    calls = []
    for group in range(groups):
        for bit in range(width.bit_length()-1):
            for i in range(width):
                j = i ^ (1 << bit)
                if i < j: calls.append((width*group+i,width*group+j))
    reserve = [list(range(width*g,width*(g+1))) for g in range(groups)]

    def build(labels,demand):
        if len(labels)==1:
            supply = reserve[labels[0]]
            assert 0<demand<=len(supply)
            team = supply[-demand:]
            del supply[-demand:]
            return team
        assert demand>0 and demand%2==0
        split = len(labels)//2
        a = build(labels[:split],demand//2)
        b = build(labels[split:],demand//2)
        calls.extend(zip(a,b))
        return a+b

    for shift in range(groups):
        labels = tuple((i+shift)%groups for i in range(groups))
        assert len(build(labels,width))==width
    assert not any(reserve)
    return calls


def depths(n, calls):
    # Propagate source depths. This catches path collisions and verifies the
    # two possible depths for each source-receiver pair in both directions.
    state = [{v:0} for v in range(n)]
    for a,b in calls:
        assert a!=b and state[a].keys().isdisjoint(state[b])
        union = {v:d+1 for group in (state[a],state[b]) for v,d in group.items()}
        state[a]=state[b]=union
    k=n.bit_length()-1
    expected=Counter({k:(2<<k)-n,k+1:2*n-(2<<k)})
    expected=+expected
    for row in state:
        assert Counter(row.values())==expected
    for v in range(n):
        assert Counter(row[v] for row in state)==expected


def decomposition(n):
    width = 1 << (n.bit_length()//2)
    # width is a power of two with width^2 >= n/2. Use the smaller one
    # when n/2 is an exact square power of two.
    if width>1 and 2*(width//2)**2>=n: width//=2
    a=(n//(2*width))*width
    return a,n-a


@lru_cache(None)
def lower(n):
    k=n.bit_length()-1
    if n==1 or n*n%(2<<k)==0:
        value=upper(n)
        assert value.denominator==1
        return int(value)
    a,b=decomposition(n)
    if a==0: return sum(bin(i).count('1') for i in range(n))
    assert a<=b<n and upper(a).denominator==1
    return int(upper(a))+lower(b)+a


def main():
    instances=0
    for m in range(1,19):
        w=1<<(m-1).bit_length()
        n=m*w
        calls=balanced_schedule(m,w)
        assert len(calls)==upper(n)
        assert check_schedule(range(n),calls)==n*n
        depths(n,calls)
        if n>1: assert sum(greedy_counts(n,len(calls)+1))>n*n
        if m in (3,5,7,9,11,13,15,17):
            print(f'groups={m} width={w} n={n} edges={len(calls)} unique ordered paths={n*n}')
        instances+=1
    print('schedules checked with increasing-path DFS, both conditional depth distributions, and MMP',instances)
    # Independent, exact recurrence for the maximum fair-coin depths at small n.
    best=[Fraction(0),Fraction(0)]
    for n in range(2,129):
        best.append(1+max((best[i]+best[n-i])/2 for i in range(1,n)))
        assert n*best[n]/2==upper(n)
    worst=(0,0)
    for n in range(1,20001):
        d=upper(n)-lower(n)
        assert d>=0 and d*d<=144*n
        odd=n//(n&-n)
        assert (upper(n).denominator==1)==((n&-n)>=odd)
        if d>worst[0]: worst=(d,n)
    print('exact recurrence through n=128; integrality and 12 sqrt(n) estimates through n=20000')
    print('maximum observed additive gap of the constructed lower bound',*worst)


if __name__=='__main__': main()
