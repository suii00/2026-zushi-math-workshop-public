"""Build two different matching-immune pentagonal disks and check their three-terminal join."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-1/13-16"))
from labels14 import edge, girth, good


def face(i):
    return [i, (i+1)%5, 5+(i+1)%5, 10, 5+i]


WHEEL = [edge(i,(i+1)%5) for i in range(5)]
WHEEL += [edge(i,5+i) for i in range(5)] + [edge(5+i,10) for i in range(5)]


def possible_colors():
    colors = []
    for mask in range(1<<11):
        crossing = [e for e in WHEEL if bool(mask & (1<<e[0])) != bool(mask & (1<<e[1]))]
        if len(set(x for e in crossing for x in e)) == 2*len(crossing):
            color = [(mask>>i)&1 for i in range(11)]
            assert len(set(color[:5])) == 1
            assert len({color[i] for i in face(0)}) > 1 or len(set(color)) == 1
            colors.append(color)
    assert len(colors)==14


def patch(extra):
    # The inserted wheel has inner pentagon face(0) as its outer boundary.
    # Its rim edge (0,1) maps to the chosen edge on the old pentagon.
    edges = set(WHEEL)
    n = 11
    choices = [(0,5),(4,5)] + ([(2,2)] if extra else [])
    copies = []
    for i,first in choices:
        base = face(i)
        j = base.index(first)
        base = base[j:]+base[:j]
        attach = dict(zip(face(0),base))
        for v in range(11):
            if v not in attach:
                attach[v] = n
                n += 1
        edges.update(edge(attach[u],attach[v]) for u,v in WHEEL)
        copies.append(attach)
    # The initial rim is monochromatic, as are 5--0 and 5--10.
    assert [edge(c[0], c[1]) for c in copies[:2]] == [edge(5,0),edge(5,10)]
    # If hub and rim agree, each old intermediate vertex has two like-colored neighbors.
    return edges,n


def joined():
    a,n = patch(False)
    b,m = patch(True)
    lift = {i:i if i<3 else i+n-3 for i in range(m)}
    edges = sorted(a | {edge(lift[i],lift[j]) for i,j in b})
    adj = [[] for _ in range(n+m-3)]
    for k,(i,j) in enumerate(edges):
        adj[i].append((j,k)); adj[j].append((i,k))
    assert girth(adj)==5
    return edges,adj


if __name__ == "__main__":
    possible_colors()
    edges,adj=joined()
    if '--graph' in sys.argv:
        print(len(adj), len(edges), *(i for e in edges for i in e))
    else:
        print("matching cut colorings on a wheel:",14,"including two constant")
        print("immune disk vertex counts:",patch(False)[1],patch(True)[1])
        print("join: vertices",len(adj),"edges",len(edges),"girth",girth(adj))
        order = list(map(int,(Path(__file__).with_name("rank14.txt")).read_text().split()))
        assert sorted(order)==list(range(len(edges)))
        rank = [0]*len(edges)
        for i,e in enumerate(order): rank[e]=i
        assert good(adj,rank)
        print("all simple increasing paths verified from every vertex; unrestricted distinct ranks.")
