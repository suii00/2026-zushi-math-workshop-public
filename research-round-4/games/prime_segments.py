"""Repair a circle while preserving every prime edge of the initial construction."""
from pathlib import Path
import random
from prime_repairs import construct_circle, edges, prime_by_division, sieve


def components(c, prime):
    cuts = [i for i,(a,b) in enumerate(edges(c)) if not prime[a*b-1]]
    if not cuts:
        return [c]
    double = c+c
    return [double[u+1:v+1] for u,v in zip(cuts,cuts[1:]+[cuts[0]+len(c)])]


def repair_components(parts, prime, seed):
    # Every exchange takes place between whole oriented paths.
    rng = random.Random(seed)
    order = list(range(1,len(parts)+1)); n=len(order)
    def endpoints(x):
        p = parts[abs(x)-1]; return (p[0],p[-1]) if x>0 else (p[-1],p[0])
    def gain(i,j):
        lo,hi=sorted((i,j)); a=endpoints(order[lo])[1]; b=endpoints(order[(lo+1)%n])[0]
        d=endpoints(order[hi])[1]; e=endpoints(order[(hi+1)%n])[0]
        # Adjacent cuts are legal: they reverse the common path in place.
        return prime[a*d-1]+prime[b*e-1]-prime[a*b-1]-prime[d*e-1]
    def apply(i,j):
        lo,hi=sorted((i,j));order[lo+1:hi+1]=[-x for x in reversed(order[lo+1:hi+1])]
    for step in range(30*n+300):
        bad=[i for i in range(n) if not prime[endpoints(order[i])[1]*endpoints(order[(i+1)%n])[0]-1]]
        if not bad:return order,step
        rng.shuffle(bad); partners=list(range(n));rng.shuffle(partners)
        neutral=None
        for i in bad:
            for j in partners:
                if i==j:continue
                g=gain(i,j)
                if g>0:
                    apply(i,j);break
                if g==0 and (neutral is None or rng.random()<0.03):neutral=(i,j)
            else:continue
            break
        else:
            if neutral and step%19:apply(*neutral)
            elif n>1:apply(*rng.sample(range(n),2))
    return None,None


def expand(parts,order):
    return [v for x in order for v in (parts[x-1] if x>0 else reversed(parts[-x-1]))]


def undirected(a,b):return min(a,b),max(a,b)


def verify(start,c):
    assert sorted(c)==sorted(start)
    good={undirected(a,b) for a,b in edges(start) if prime_by_division(a*b-1)}
    new={undirected(a,b) for a,b in edges(c)}
    assert good<=new and all(prime_by_division(a*b-1) for a,b in new)
    return len(good)


def main():
    sizes=[*range(60,101),200,421,733,1001,1003,1201]; prime=sieve(max(sizes)**2)
    print('n components original_prime_edges seed exchanges')
    for n in sizes:
        start=construct_circle(n,[3,5,7] if n>=420 else [3,5]);parts=components(start,prime)
        for seed in range(6):
            order,step=repair_components(parts,prime,seed)
            if order:
                c=expand(parts,order); kept=verify(start,c)
                print(n,len(parts),kept,seed,step,flush=True)
                if n==max(sizes):Path(__file__).with_name('circle-1201-preserved.txt').write_text(' '.join(map(str,c))+'\n')
                break
        else:print(n,len(parts),'unresolved',flush=True)

if __name__=='__main__':main()
