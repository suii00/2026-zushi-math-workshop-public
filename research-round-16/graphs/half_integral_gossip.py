"""Sharp rounded upper bound when the dyadic edge upper bound is a half-integer."""
from collections import defaultdict
from fractions import Fraction

from balanced_gossip import upper
from gossip_bounds import check_schedule


def cube(people):
    size=len(people)
    assert size and not size&(size-1)
    for bit in range(size.bit_length()-1):
        for p in range(size):
            q=p^(1<<bit)
            if p<q: yield people[p],people[q]


def schedule(m):
    assert m>=3 and m%2==1
    width=1<<(m.bit_length()-1)
    h=m-width
    groups=[list(range(j*width,(j+1)*width)) for j in range(m)]
    calls=[edge for group in groups for edge in cube(group)]
    # Shifted size-h matchings on C_m. In selected matchings move the
    # last odd-indexed edge one step clockwise.
    teams=[[] for _ in range(m)]
    request=defaultdict(list)
    for j in range(m):
        edges=[(j+2*i)%m for i in range(h)]
        if edges[-1]%2: edges[-1]+=1
        covered=set()
        for e in edges:
            assert not covered.intersection((e,(e+1)%m))
            covered.update((e,(e+1)%m))
            request[e].append(j)
        for v in set(range(m))-covered: teams[j].append(groups[v].pop())
    for e in range(m):
        receivers=request[e]
        assert len(receivers)==(h if not e else h+1-2*(e%2))
        while len(receivers)>=2:
            a,b=groups[e].pop(),groups[(e+1)%m].pop()
            calls.append((a,b))
            teams[receivers.pop()].append(a)
            teams[receivers.pop()].append(b)
        if receivers:
            assert e==0 and len(receivers)==1
            teams[receivers[0]].append(groups[0].pop())
    assert all(not g for g in groups)
    assert all(len(team)==width for team in teams)
    for team in teams: calls.extend(cube(team))
    return m*width,calls,width*width


def main():
    for m in range(3,32,2):
        n,calls,missing=schedule(m)
        assert upper(n)-len(calls)==Fraction(1,2)
        assert check_schedule(range(n),calls)==n*n-missing
        print(f'm={m} n={n} edges={len(calls)} missing ordered pairs={missing}')
    for n in range(2,5001):
        odd=n//(n&-n)
        assert (upper(n).denominator==2)==(odd>1 and n&-n==1<<(odd.bit_length()-1))
    print('15 exact schedules and half-integral characterization through n=5000')


if __name__=='__main__': main()
