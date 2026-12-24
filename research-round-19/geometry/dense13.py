"""Construct a core Hamilton path by bipartite closure, then replay every jump."""
from itertools import product
from random import Random


def edge(u,v):
    return (min(u,v),max(u,v))


def core_path(r,t,edges):
    q = list(range(r,r+min(t,r+1)))
    p = list(range(r)) + ([-1] if t>r else [])
    complete = set(product(p,q))
    kept = {e for e in complete if e[0] == -1 or e in edges}
    cycle = [x for pair in zip(p,q) for x in pair]
    for a,b in sorted(complete-kept):
        complete.remove((a,b))
        i = cycle.index(a)
        if cycle[(i+1)%len(cycle)] == b:
            step = -1
        elif cycle[(i-1)%len(cycle)] == b:
            step = 1
        else:
            continue
        path = [cycle[(i+step*j)%len(cycle)] for j in range(len(cycle))]
        assert path[0] == a and path[-1] == b
        cut = next(j for j in range(0,len(path),2) if (a,path[j+1]) in complete and (path[j],b) in complete)
        cycle = path[:cut+1] + list(reversed(path[cut+1:]))
    assert all(edge(a,b) in kept for a,b in zip(cycle,cycle[1:]+cycle[:1]))
    if -1 in cycle:
        i = cycle.index(-1)
        cycle = cycle[i+1:] + cycle[:i]
    return cycle


def replay(r,t,removed):
    p, q = tuple(range(r)), tuple(range(r,r+t))
    edges = set(product(p,q))-removed
    path = core_path(r,t,edges)
    trail = [edge(a,b) for a,b in zip(path,path[1:])]
    first = min(e for e in edges if path[0] in e and e != trail[0])
    last = min(e for e in edges if path[-1] in e and e not in (first,trail[-1]))
    occupied = (set(p)|set(q)|edges)-{first}

    def adjacent(a,b):
        return isinstance(a,tuple) and b in a or isinstance(b,tuple) and a in b

    def jump(a,b,c):
        assert a!=c and adjacent(a,b) and adjacent(b,c)
        assert a in occupied and b in occupied and c not in occupied
        occupied.difference_update((a,b))
        occupied.add(c)

    hole = first
    for v, donor in zip(path,trail+[last]):
        jump(donor,v,hole)
        hole = donor
    remaining = [v for v in q if v not in path]
    for j in range(0,len(remaining),2):
        x = remaining[j]
        if j+1 < len(remaining):
            z = remaining[j+1]
            a = next(i for i in p if (i,x) in edges and (i,z) in edges)
            b = next(i for i in p if i!=a and (i,z) in edges)
            jump(x,(a,x),a)
            jump((a,z),a,(a,x))
            jump((b,z),z,(a,z))
        else:
            a = next(i for i in p if (i,x) in edges)
            donor = next((a,v) for v in path if (a,v) in occupied)
            jump(x,(a,x),a)
            jump(donor,a,(a,x))
    assert occupied <= edges and len(occupied) == len(edges)-(t-r+2)//2


def main():
    family = [(i,5+(i+d)%5) for i in range(5) for d in (0,1)]
    for mask in range(1<<len(family)):
        replay(5,5,{e for j,e in enumerate(family) if mask & (1<<j)})
    random = Random(1319)
    checked = 0
    for h in range(1,6):
        for r in range(max(4,2*h+1),max(4,2*h+1)+3):
            for t in range(r,r+8):
                candidates = list(product(range(r),range(r,r+t)))
                for attempt in range(10):
                    random.shuffle(candidates)
                    degrees = [0]*(r+t)
                    removed = set()
                    for a,b in candidates:
                        if max(degrees[a],degrees[b]) < h:
                            removed.add((a,b))
                            degrees[a] += 1
                            degrees[b] += 1
                    replay(r,t,removed)
                    checked += 1
    print('all 1024 subsets of a 10-cycle removed from K_{5,5}; move-by-move checks passed')
    print(checked,'additional seeded dense bipartite cases, h=1..5, core path and all jumps passed')


if __name__ == '__main__':
    main()
