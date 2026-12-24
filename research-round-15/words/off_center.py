"""Build all proposed ordinary squares and compare the set with the actual word."""
from itertools import product

count=0
for m in range(4,16):
    for j in range(1,m+1):
        q=max(j-1,m-j)
        if 2*q < m+4-2*(q%2):
            continue
        for a,b,s,t in product(range(1,4),repeat=4):
            p=a+b
            runs=[s]
            for i in range(1,m+1):
                runs.extend((b+int(i==j),a if i<m else t))
            w="".join(str(i%2)*x for i,x in enumerate(runs))
            cut=("1"*b+"0"*a)*q if q==j-1 else ("0"*a+"1"*b)*q
            assert cut in w
            mixed={cut[k:k+2*h] for h in range(p,len(cut)//2+1,p)
                   for k in range(min(p,len(cut)-2*h+1))}
            z=max(a,s,t)
            family=mixed|{"0"*(2*k) for k in range(1,z//2+1)}|{"1"*(2*k) for k in range(1,(b+1)//2+1)}
            assert len(mixed)==((q-1)//2)*p+int(q%2==0)
            assert all(v in w and v[:len(v)//2]==v[len(v)//2:] for v in family)
            assert len(family)>=len(w)//4+1
            count+=1
print("checked literal distinct ordinary square families",count,"words")
