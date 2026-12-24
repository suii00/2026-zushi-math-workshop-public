# 独立検算: 04 (S={1,3,5}, パス付き), 07 (abab, ababab, n=4), 02 (二山 Gale)
from functools import lru_cache
def mex(s):
    m=0
    while m in s: m+=1
    return m
S=(1,3,5)
@lru_cache(None)
def g(x): return mex({g(x-s) for s in S if s<=x})
@lru_cache(None)
def h(x):
    if x==0: return 0   # 終局ではパス不可
    return mex({h(x-s) for s in S if s<=x}|{g(x)})
print("04: h(1..6)=",[h(x) for x in range(1,7)]," formula(36) at 6 =",mex({h(6-s) for s in S}))
def absq(w):
    out=set()
    for i in range(len(w)):
        for L in range(1,(len(w)-i)//2+1):
            u,v=w[i:i+L],w[i+L:i+2*L]
            if sorted(u)==sorted(v): out.add(u+v)
    return out
for w in ["abab","ababab","aaba","abaa","aaab","bbbab","bbabb"]: print("07:",w,sorted(absq(w)),len(w)//4,(len(w)+2)//4)
import itertools
# 長さnで最小値 floor(n/4) を達成し非自明なアーベル平方を持つ語（n<=14）
for n in range(1,15):
    ex=[]
    for t in itertools.product("ab",repeat=n):
        w="".join(t); s=absq(w)
        if len(s)==n//4 and any(len(set(x))>1 for x in s): ex.append(w)
    print(" n=%d nontrivial minimisers: %d %s"%(n,len(ex),ex[:4]))
@lru_cache(None)
def G(a,b):
    if a==0 or b==0: return 0
    return mex({G(x,b) for x in range(a)}|{G(a,y) for y in range(b)})
print("02: two-heap formula holds up to 40:",all(G(a,b)==1+((a-1)^(b-1)) for a in range(1,41) for b in range(1,41)))
