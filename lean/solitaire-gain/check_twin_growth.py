"""TwinGrowth.md. Five classes of outside vertices and a nonempty middle."""
from collections import Counter
from itertools import combinations, permutations
import sys

# 0,1,2,3,4,5,x,y, middle; then the five maximal neighbourhoods.
FIXED = {(0,1),(0,2),(0,6),(1,7),(6,7)}
GROUPS = [(2,3,8),(1,2,3),(0,1),(1,4),(4,5)]


def uniform(diagonals):
    edges = FIXED | diagonals | {(a,i+9) for i,row in enumerate(GROUPS) for a in row}
    def adjacent(i,j):
        return tuple(sorted([i,j])) in edges
    # A repeated class in positions 1 and 3 means distinct vertices.
    jumps = [(i,j,l) for i in range(14) for j in range(14) for l in range(14)
             if (i != l or i >= 8) and adjacent(i,j) and adjacent(j,l)]
    todo = [(1,1,1,1,1,1,g,1-g,1,0,0,0,0,0) for g in range(2)]
    seen = set(todo)
    for s in todo:
        assert sum(s) >= 2 and sum(s)-s[8] <= 7
        for a,b,c in jumps:
            if not s[a] or not s[b] or (c < 8 and s[c]):
                continue
            u = list(s)
            u[a] -= 1
            u[b] -= 1
            u[c] += 1
            if c == 8:
                u[8] = 1
            for flag in ((0,1) if 8 in (a,b) and c != 8 else (u[8],)):
                u[8] = flag
                t = tuple(u)
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    return sorted(Counter(sum(s[9:]) for s in todo).items())


def setup(k):
    # The numbered S has 0,1,2, then the middle, then 3,4,5 of the text.
    f = {(0,1),(0,2),(0,k),(1,k+1),(k,k+1)}
    rows = [range(2,k-2),(1,2,k-3),(0,1),(1,k-2),(k-2,k-1)]
    maximal = [sum(1 << i for i in g) for g in rows]
    types = {d for d in range(1,1 << k) if any(d & ~u == 0 for u in maximal)}
    assert len(types) == (1 << (k-4))+9
    return f,maximal,types


def closure(k, edges, maximal, extra=0):
    # Exact play on fixed points and five arbitrarily large classes.
    # An optional exceptional vertex is fixed at index k+2.
    m = k+2+int(bool(extra))
    if extra:
        edges = edges | {(i,k+2) for i in range(k) if extra >> i & 1}
    def link(i,j):
        return tuple(sorted([i,j])) in edges
    jumps = [(1 << i,1 << j,1 << l) for i,j,l in permutations(range(m),3)
             if link(i,j) and link(j,l)]
    pairs = [(1 << i,1 << j) for i,j in permutations(range(m),2)
             if j < k and link(i,j)]
    todo = [(((1 << k)-1) | (1 << i),()) for i in range(k,k+2)]
    seen = set(todo)

    def add(z,v):
        t = (z,tuple(sorted(v)))
        if t not in seen:
            seen.add(t)
            todo.append(t)

    for z,v in todo:
        if z.bit_count()+len(v) == 1:
            return False,len(seen)
        for x,y,w in jumps:
            if z & x and z & y and not z & w:
                add(z ^ x ^ y ^ w,v)
        for x,y in pairs:
            if z & x and z & y:
                for d in maximal:
                    if y & d:
                        add(z ^ x ^ y,v+(d,))
        for i,t in enumerate(v):
            u = v[:i]+v[i+1:]
            for x,y in pairs:
                if y & t and y & z and not z & x:
                    add(z ^ x ^ y,u)
            for j in range(k):
                b = 1 << j
                if not z & t & b:
                    continue
                for d in maximal:
                    if b & d:
                        add(z ^ b,u+(d,))
                for h in range(k):
                    if t >> h & 1 and not z >> h & 1:
                        add(z ^ b ^ (1 << h),u)
    return True,len(seen)


def unique(k):
    f,maximal,types = setup(k)
    diagonals = {(0,k+1),(1,k)}
    assert closure(k,f | diagonals,maximal) == (True,364 if k == 7 else 634)
    edges = set(combinations(range(k+2),2))-f-diagonals
    for e in edges:
        assert not closure(k,f | {e},maximal)[0]
    missing = [d for d in range(1,1 << k) if d not in types
               and all(d ^ (1 << j) in types for j in range(k) if d >> j & 1)]
    for d in missing:
        assert not closure(k,f,maximal,d)[0]
    print("excluded",k,len(edges),len(missing))


def read(stream):
    forms = Counter()
    done = set()
    for line in stream:
        words = line.split()
        if words[0] == 'summary':
            k = int(words[1])
            assert k not in done
            assert int(words[-1]) == forms[k]
            done.add(k)
        if words[0] != 'form':
            continue
        k = int(words[1])
        adj = list(map(int,words[2:k+4]))
        edges = {(i,j) for i,j in combinations(range(k+2),2) if adj[i] >> j & 1}
        types = set(map(int,words[k+5:]))
        if (1,2) in edges:
            p = [1,0,*range(2,k),k+1,k]
            edges = {tuple(sorted([p[i],p[j]])) for i,j in edges}
            types = {sum(1 << p[i] for i in range(k) if d >> i & 1) for d in types}
        if k == 6:
            assert edges == FIXED and types == {1,2,4,8,12,16,18,32,48}
        else:
            f,_,target = setup(k)
            assert edges == f and types == target
        forms[k] += 1
    assert done == {6,7,8} and forms == {6:2,7:2,8:8}
    print("forms",sorted(forms.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for diagonals in (set(),{(0,7),(1,6)}):
        print("uniform",uniform(diagonals))
    for k in (7,8):
        unique(k)
    read(sys.stdin)
