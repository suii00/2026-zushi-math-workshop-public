# 独立検算: 10頂点16辺グラフの good edge-labeling（定義どおり：各順序対に増加単純道は高々1本）
import itertools
E={(0,5):13,(0,6):4,(0,9):5,(1,5):2,(1,7):9,(1,9):6,(2,6):7,(2,7):1,(2,8):12,(3,6):14,(3,8):11,(3,9):3,(4,7):8,(4,8):0,(4,9):15,(5,8):10}
adj={v:[] for v in range(10)}
for (a,b),l in E.items(): adj[a].append((b,l)); adj[b].append((a,l))
assert len(E)==16 and len(set(E.values()))==16
cnt={}
def dfs(s,v,last,seen):
    for w,l in adj[v]:
        if l>last and w not in seen:
            cnt[(s,w)]=cnt.get((s,w),0)+1
            dfs(s,w,l,seen|{w})
for s in range(10): dfs(s,s,-1,{s})
bad={k:c for k,c in cnt.items() if c>1}
print("increasing paths:",sum(cnt.values()),"pairs with >1:",bad)
# girth / triangles / K_{2,3}
tri=[t for t in itertools.combinations(range(10),3) if all(tuple(sorted(p)) in E for p in itertools.combinations(t,2))]
print("triangles:",tri,"degrees:",sorted(len(adj[v]) for v in adj))
b=sum(bin(i).count('1') for i in range(10)); import math
print("b(10)=",b,"MMP upper bound n log2 n /2 =",10*math.log2(10)/2)
print("GOOD" if not bad else "NOT GOOD")
