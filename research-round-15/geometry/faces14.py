"""Check the Euler face count and the actual cuts on glued truncated icosahedra."""
from collections import Counter
from itertools import combinations

def edge(u,v): return tuple(sorted((u,v)))

def soccer():
    ring=5
    a=lambda i:i%ring
    b=lambda i:5+i%ring
    triangles=[]
    for i in range(ring):
        triangles.extend([(10,a(i),a(i+1)),(11,b(i),b(i+1)),
                          (a(i),a(i+1),b(i)),(a(i),b(i-1),b(i))])
    es={edge(u,v) for tri in triangles for u,v in combinations(tri,2)}
    vertex={d:i for i,d in enumerate(sorted({(a,b) for u,v in es for a,b in ((u,v),(v,u))}))}
    adj=set()
    pentagons=[{vertex[d] for d in vertex if d[0]==v} for v in range(12)]
    for u,v in es: adj.add(edge(vertex[u,v],vertex[v,u]))
    hexagons=[]
    for x,y,z in triangles:
        for a,b,c in ((x,y,z),(y,z,x),(z,x,y)):
            adj.add(edge(vertex[a,b],vertex[a,c]))
        hexagons.append([vertex[x,y],vertex[y,x],vertex[y,z],vertex[z,y],vertex[z,x],vertex[x,z]])
    return adj,pentagons,hexagons

def test(pattern):
    es,pents,hexes=soccer()
    seam=hexes[0]
    identified={seam[i] for i in pattern}
    change=lambda u:u if u in identified else u+60
    es=es|{edge(change(u),change(v)) for u,v in es}
    ps=pents+[{change(u) for u in face} for face in pents]
    deg=Counter(v for e in es for v in e)
    adj={v:set() for v in deg}
    for u,v in es:
        adj[u].add(v);adj[v].add(u)
    for u,v in combinations(deg,2):
        assert len(adj[u]&adj[v])<=int(edge(u,v) not in es)
    safe=0
    for face in ps:
        if not all(deg[v]==3 for v in face): continue
        cut=[(u,v) for u,v in es if (u in face)!=(v in face)]
        assert len(cut)==5 and len(set(x for e in cut for x in e))==10
        safe+=1
    freq=Counter(deg.values())
    independent=all(deg[u]<4 or deg[v]<4 for u,v in es)
    bound=12+sum(max(0,d-6)*n for d,n in freq.items())-2*freq[2]-2*freq[4]-freq[5]
    assert safe>=bound
    print("identified hexagon positions",pattern,"degree counts",sorted(freq.items()),
          "independent degree>=4",independent,"coarse Euler lower bound",bound,"witness pentagons",safe)

if __name__=="__main__":
    for pattern in ((0,), (0,3), (0,1), (0,1,2)):
        test(pattern)
