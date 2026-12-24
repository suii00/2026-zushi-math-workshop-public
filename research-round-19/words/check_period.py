"""Exhaust local periodicity and count literal squares in examples of the theorem's two cases."""
from itertools import product
from random import Random

def has_period(w,d):
    return w[d:]==w[:-d]

cases=0
for m in range(5,16):
    for bits in product('01',repeat=m):
        w=''.join(bits)
        for q in range(1,4):
            for k in range(3*q+1,m-q+1):
                if len({w[i:i+k] for i in range(m-k+1)})<=q:
                    assert any(has_period(w[q:-q],d) for d in range(1,q+1))
                    cases+=1
print("binary low-complexity windows checked",cases)

rng=Random(1907)
for p in (2,3,4,5):
    options=[''.join(b) for b in product('01',repeat=p) if b.count('1')==p//2]
    for style in ("periodic","variable"):
        # Long enough to exceed the sufficient threshold after trimming.
        m=8*p+13
        tiles=([options[i%len(options)] for i in range(m)] if style=="periodic"
               else [rng.choice(options) for _ in range(m)])
        w=''.join(tiles)[p-1:-1]
        ones=[0]
        for c in w:ones.append(ones[-1]+(c=="1"))
        squares={w[i:i+2*h] for h in range(1,len(w)//2+1) for i in range(len(w)-2*h+1)
                 if ones[i]+ones[i+2*h]==2*ones[i+h]}
        assert len(squares)>=len(w)/2-2*p*p-2*p
        assert len(squares)>=len(w)//4
        print("block length",p,style,"word length",len(w),"distinct squares",len(squares))
