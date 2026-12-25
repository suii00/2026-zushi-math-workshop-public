"""Independent finite checks of the inequalities and child-profile counts."""
import sys
from check_rigid_heads import moment, weighted


# Work in Z[phi]. Check the sign of a phi + b by squaring with signs.
class Phi:
    def __init__(self,a=0,b=0):
        self.a,self.b = a,b

    def __add__(self,other):
        if isinstance(other,int): other=Phi(0,other)
        return Phi(self.a+other.a, self.b+other.b)
    __radd__=__add__

    def __neg__(self):
        return Phi(-self.a,-self.b)

    def __sub__(self,other):
        return self + (-other)

    def __mul__(self,other):
        if isinstance(other,int): other=Phi(0,other)
        return Phi(self.a*(other.a+other.b)+self.b*other.a,
                   self.b*other.b+self.a*other.a)
    __rmul__=__mul__

    def __le__(self,other):
        d=self-other
        a,b=d.a,d.a+2*d.b
        if a==0: return b<=0
        if a<0: return b<=0 or b*b<=5*a*a
        return b<0 and 5*a*a<=b*b

    def __eq__(self,other):
        d=self-other
        return d.a==d.b==0

    def __pow__(self,j):
        p=Phi(0,1)
        for _ in range(j): p=p*self
        return p

    def price(self):
        return self.a*233+self.b*144


def bounds():
    p=Phi(1,0)
    V=[0,0,p,p+1,2*p]
    for b in range(15,25):
        for S in range(5):
            cost=p**(b-14+max(0,S-1))
            assert cost+V[S] <= p**(b+S-14)
        assert 5*(5+3*(p-1)) <= 5*p**(b+5-14)-5*p**(b-11)
    assert (p+1) <= p**2
    assert 7*(5+3*(p-1)) <= 5*p**6
    assert 24*(7+4*(p-1)) <= 2*(1+p**10)
    assert p**6+84 <= p**10
    assert p**6+7*13 <= p**11
    assert p**6+20*13 <= p**12
    for n,limit in [(18,3),(19,6),(20,9),(21,10)]:
        for z in range(2):
            price=p*(limit+1-z)-(p if z else 1)
            assert price <= p**(n-14)
    unsafe = []
    for n in range(18,25):
        for r in range((n-1)//2+1):
            if Phi(0,r) <= 1+p**(n-15) and not (p*(r+1)-1 <= p**(n-14)):
                unsafe.append((n,r))
    assert unsafe == [(18,4),(18,5),(19,7)]
    assert not (4*p <= 1+p**3)  # E in children of an accepted 18-vertex tree.
    print('unsafe R-only entries:',unsafe)
    # Distinct possible totals in the finite acceptance range.
    prices=[]
    for a in range(121):
        for b in range(121):
            W=Phi(a,b)
            if W <= p**9+p: prices.append(W)
    prices.sort(key=lambda x:x.price())
    assert all(a<=b and not b<=a for a,b in zip(prices,prices[1:]))
    print('feasible price pairs checked:',len(prices))
    return {w.price() for w in prices}


def partition_counts():
    parts=[1]+[0]*23
    for k in range(1,15):
        for n in range(k,24):
            parts[n]+=parts[n-k]
    assert sum(parts[17:])==4664
    print('partitions:',parts[17:])
    small=sum(weighted(k,1,0) for k in range(1,15))
    assert small==504060
    print('small targets:',small)
    for k,expected in [(15,1091986),(16,1640762),(17,5318144)]:
        total=weighted(k,1,0)
        if k>=16: total-=weighted(k-1,1,0)+moment(k-1,1,0)
        assert total==expected
        print(k,'targets:',total)


def histograms(allowed):
    seen=set()
    targets=[0]*15
    absent=[0]*15
    for line in sys.stdin:
        n,*cost,t,a=map(int,line.split())
        assert 1<=n<=14 and len(cost)==6 and 0<=a<=t
        assert all((u in allowed and u<=(51 if n<=11 else 13)*144)
                   or (n>=12 and u==100000) for u in cost)
        assert all(cost[i+1]<=cost[i] for i in (0,2,4))
        assert all(cost[i+2]<=cost[i] for i in range(4))
        key=(n,*cost)
        assert key not in seen
        seen.add(key)
        targets[n]+=t
        absent[n]+=a
    for n in range(1,15):
        assert targets[n]==weighted(n,1,0) and absent[n]==moment(n,1,0)
    print('price profiles:',len(seen))


if __name__=='__main__':
    allowed=bounds()
    partition_counts()
    histograms(allowed)
