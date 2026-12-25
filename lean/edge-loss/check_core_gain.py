"""Verify the matching test at two simultaneous equalities in CoreGain.md."""
from itertools import combinations, permutations
from functools import lru_cache


def graph(n, es):
    adj = [set() for i in range(n)]
    for x, y in es:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def connected(adj):
    s = {0}
    for _ in adj:
        s |= set().union(*(adj[i] for i in s))
    return len(s) == len(adj)


def F(adj):
    jumps = []
    for i, n in enumerate(adj):
        for a in n:
            for b in n - {a}:
                src = (1 << i) | (1 << a)
                jumps.append((src | (1 << b), src))
    @lru_cache(None)
    def best(p):
        return max((best(p ^ m) for m,k in jumps if p & m == k),
                   default=p.bit_count())
    return max(best(((1 << len(adj))-1) ^ (1 << i)) for i in range(len(adj)))


def test():
    n = 6
    possible = list(combinations(range(n), 2))
    maps = [left+right for left in permutations((0,1))
            for right in permutations(range(2,n))]
    seen = set()
    classes = tight = matches = 0
    for mask in range(1 << len(possible)):
        es = frozenset(e for j,e in enumerate(possible) if mask >> j & 1)
        if es in seen:
            continue
        seen.update(frozenset(tuple(sorted((p[i],p[j]))) for i,j in es) for p in maps)
        adj = graph(n, es)
        if not connected(adj):
            continue
        classes += 1
        if any(not any(e in es for e in combinations(t,2)) for t in combinations(range(n),3)):
            continue
        avoid = [t for t in combinations(range(2,n),2) if t not in es]
        if not avoid:
            continue
        tight += 1
        match = any(a in adj[0] and b in adj[1]
                    for i in avoid for a,b in permutations(set(range(2,n))-set(i)))
        matches += match
        # t2=6,t1=7,d=8 and two arms with vertices (9,10),(11,12).
        edges = set(es) | {(0,6),(1,6),(6,7),(7,8),(8,9),(9,10),(8,11),(11,12)}
        value = F(graph(13,edges))
        assert (value == 6) == match, (es,value,match)
    print("connected", classes, "tight", tight, "matching", matches, "failures", tight-matches)


if __name__ == "__main__":
    test()
