"""Literal enumeration for the parity-cut bound and the ternary avoidance barrier."""
from collections import Counter
from itertools import product

def balanced_on(w, alphabet):
    for h in range(1,len(w)+1):
        for c in alphabet:
            counts=[w[i:i+h].count(c) for i in range(len(w)-h+1)]
            if max(counts)-min(counts)>1:return False
    return True

def square(w):
    n=len(w)//2
    return sorted(w[:n])==sorted(w[n:])

def binary():
    layer=[""]; total=0; tight=0; outside=None
    for n in range(1,24):
        layer=[w+c for w in layer for c in "01" if balanced_on(w+c,"1")]
        for w in layer:
            parities=[w[:i].count("1")%2 for i in range(0,n+1,2)]
            mark=Counter(parities).most_common(1)[0][0]
            points=[2*j for j,bit in enumerate(parities) if bit==mark]
            picked=[w[points[0]:j] for j in points[1:]]
            assert len(set(map(len,picked)))==len(picked)>=n//4 and all(map(square,picked))
            actual={w[i:i+2*h] for i in range(n) for h in range(1,(n-i)//2+1) if square(w[i:i+2*h])}
            tight+=len(actual)==n//4
            if outside is None:
                from itertools import groupby
                runs=[(a,len(list(g))) for a,g in groupby(w)]
                for c in "01":
                    values=[r for a,r in runs if a==c]
                    if any(min(values[i],values[k])>values[j] for i in range(len(values)) for j in range(i+1,len(values)) for k in range(j+1,len(values))):
                        outside=w
        total+=len(layer)
    print("binary balanced words checked",total,"tight actual counts",tight,"outside unimodal example",outside)

def ternary():
    layer=[""]; n=0
    while layer:
        n+=1; following=[]
        for w in layer:
            for c in "abc":
                u=w+c
                if (all(not square(u[-2*h:]) for h in range(2,len(u)//2+1))
                    and balanced_on(u,"ab")):following.append(u)
        if not following:
            print("ternary balanced in a,b, half-length >= 2 avoided: max length",n-1,
                  "terminal layer",len(layer),"witness",min(layer))
        layer=following

if __name__=="__main__":
    binary();ternary()
