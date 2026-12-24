"""Count obstructions between endpoints spaced by a previously missing gap."""
from array import array
from collections import Counter
from bisect import bisect_left


def sequence(n):
    last=array('i', [-1])*n
    a=array('I',[0])
    for i in range(n-1):
        x=a[i]; j=last[x]; last[x]=i
        a.append(i-j if j>=0 else 0)
    return a


def profile(a,cut):
    present=set(a[:cut]); d=next(k for k in range(cut+1) if k not in present)
    arrival=a.index(d)
    positions={}; blocked=Counter(); collisions=0
    for j,x in enumerate(a[:arrival]):
        history=positions.setdefault(x,[])
        if j>=d and a[j-d]==x:
            collisions+=1
            inside=len(history)-bisect_left(history,j-d+1)
            blocked[inside]+=1
            if not inside:
                assert j==arrival-1
                assert all(a[t]!=x for t in range(j-d+1,j))
        history.append(j)
    assert blocked[0]==1
    # A repeated substring of length d containing a singleton letter would force d.
    # Find how much of the return word repeated at the two endpoints around this witness.
    j=arrival-1; i=j-d
    before=0
    while i-before>0 and a[i-before-1]==a[j-before-1]: before+=1
    after=0
    while after+1<d and j+after+1<len(a) and a[i+after+1]==a[j+after+1]: after+=1
    print(cut,d,arrival,x,i,j,collisions,blocked[1],sum(v for t,v in blocked.items() if t>=2),before,after)
    return (d,arrival)


def main():
    a=sequence(1_000_000)
    # Directly regenerating each term from its earlier prefix tests the indexing independently.
    for j in range(9999):
        x=a[j]; prior=next((i for i in range(j-1,-1,-1) if a[i]==x),None)
        assert a[j+1]==(0 if prior is None else j-prior)
    print('prefix_length missing_d first_index witness_x i j equal_pairs one_inside two_or_more_inside match_left match_right')
    for k in (100,1000,5000,10000,25000,50000,100000):profile(a,k)


if __name__=='__main__':main()
