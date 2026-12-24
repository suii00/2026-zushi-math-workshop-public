"""Check the three modulo-3 obstructions and test the unobstructed pair."""
from functools import cache
from math import isqrt
from itertools import combinations

def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))

def edges(n, which):
    neighbors = [set() for _ in range(n+1)]
    for i, j in combinations(range(1, n+1), 2):
        ab = i*j
        values = (ab-1, 2*ab-1, 2*ab+1)
        if all(prime(values[k]) for k in which):
            neighbors[i].add(j)
            neighbors[j].add(i)
    return neighbors

def cycle(graph):
    n = len(graph)-1
    @cache
    def solve(last, todo):
        if not todo:
            return () if 1 in graph[last] else None
        for i in sorted(graph[last]):
            if todo & (1 << i):
                path = solve(i, todo ^ (1 << i))
                if path is not None:
                    return (i,) + path
        return None
    path = solve(1, (1 << (n+1))-4)
    if path is not None:
        path = (1,) + path
        assert sorted(path) == list(range(1,n+1))
        assert all(b in graph[a] for a,b in zip(path,path[1:]+path[:1]))
    return path

for which,exception in [((0,1),{(1,4)}),((1,2),{(1,2)}),((0,1,2),set())]:
    graph = edges(150,which)
    actual = {(i,j) for i in range(1,151) for j in graph[i] if i<j and (i*j)%3}
    assert actual == exception
    print(which,"exceptions at n=150", sorted(actual))
for n in range(3,21):
    path = cycle(edges(n,(0,2)))
    print("n",n,"joint ab-1 and 2ab+1",path)
