# 独立検算（構造）: 全単純閉路・局所極小・マッチングMを含む本数、倍化構成 H_1 (20頂点42辺) の good 性
import itertools,math
E={(0,5):13,(0,6):4,(0,9):5,(1,5):2,(1,7):9,(1,9):6,(2,6):7,(2,7):1,(2,8):12,(3,6):14,(3,8):11,(3,9):3,(4,7):8,(4,8):0,(4,9):15,(5,8):10}
def lab(E,a,b): return E[(a,b)] if (a,b) in E else E[(b,a)]
def cycles(E,n):
    adj={v:set() for v in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    out=[]
    def dfs(s,path,seen):
        v=path[-1]
        for w in adj[v]:
            if w==s and len(path)>2 and path[1]<path[-1]: out.append(path[:])
            elif w>s and w not in seen: dfs(s,path+[w],seen|{w})
    for s in range(n): dfs(s,[s],{s})
    return out
cs=cycles(E,10)
M={(4,8),(2,7),(1,5),(3,9),(0,6)}
hist={}
ok=True
for c in cs:
    L=[lab(E,c[i],c[(i+1)%len(c)]) for i in range(len(c))]
    mins=sum(1 for i in range(len(L)) if L[i]<L[i-1] and L[i]<L[(i+1)%len(L)])
    ok&=mins>=2
    k=sum(1 for i in range(len(c)) if tuple(sorted((c[i],c[(i+1)%len(c)]))) in M)
    hist[k]=hist.get(k,0)+1
print("cycles:",len(cs),"all have >=2 local minima:",ok,"by #M-edges:",dict(sorted(hist.items())))
def good(E,n):
    adj={v:[] for v in range(n)}
    for (a,b),l in E.items(): adj[a].append((b,l)); adj[b].append((a,l))
    cnt={}
    def dfs(s,v,last,seen):
        for w,l in adj[v]:
            if l>last and w not in seen:
                cnt[(s,w)]=cnt.get((s,w),0)+1; dfs(s,w,l,seen|{w})
    for s in range(n): dfs(s,s,-1,{s})
    return max(cnt.values())==1, sum(cnt.values())
def double(E,n):
    m=max(E.values())+1
    F=dict(E); F.update({(a+n,b+n):l for (a,b),l in E.items()})
    F.update({(v,v+n):m+v for v in range(n)})
    return F,2*n
b=lambda n: sum(bin(i).count('1') for i in range(n))
F,n=E,10
for k in range(0,3):
    g,cntp=good(F,n)
    print("k=%d n=%d edges=%d b(n)=%d bound=%.2f good=%s"%(k,n,len(F),b(n),n*math.log2(n)/2,g))
    F,n=double(F,n)
